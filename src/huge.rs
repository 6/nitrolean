//! 2 MiB pages for the large tables of a checker's arena.
//!
//! A worker's arena keeps its values, records, environments and hash
//! tables between declarations, and reads them at random: on 4 KiB pages
//! that costs address translation (on Mathlib, an arena of 2^16 values
//! made some 3 G more second-level TLB hits than one of 2^15). Only the
//! whole 2 MiB pages inside what a table has already written are asked
//! for (`MADV_HUGEPAGE`) and collapsed at once (`MADV_COLLAPSE`), so no
//! memory is touched that was not already: the peak stays where it was.
//! Elsewhere, and where the kernel declines, nothing changes.

/// The size of a huge page.
const HUGE: usize = 2 << 20;

/// What was last asked for one table: the range of whole huge pages.
#[derive(Default)]
pub struct Advised {
    lo: usize,
    hi: usize,
}

impl Advised {
    /// Ask for huge pages for the whole ones in `bytes` written at `at`,
    /// unless that range was asked for already.
    #[inline]
    pub fn advise(&mut self, at: *const u8, bytes: usize) {
        let start = at as usize;
        let lo = start.next_multiple_of(HUGE);
        let hi = (start + bytes) / HUGE * HUGE;
        if hi <= lo || (lo == self.lo && hi <= self.hi) {
            return;
        }
        // A new allocation starts afresh; a grown one from where it was.
        let from = if lo == self.lo { self.hi.max(lo) } else { lo };
        collapse(from, hi);
        self.lo = lo;
        self.hi = hi;
    }

    /// Ask for the bytes of `v` up to its length.
    #[inline]
    pub fn advise_slice<T>(&mut self, v: &[T]) {
        self.advise(v.as_ptr().cast(), size_of_val(v));
    }
}

#[cfg(target_os = "linux")]
#[cold]
#[allow(unsafe_code)]
fn collapse(lo: usize, hi: usize) {
    /// `MADV_COLLAPSE` (Linux 6.1), which the libc crate names only for
    /// glibc targets.
    const MADV_COLLAPSE: libc::c_int = 25;
    let p = lo as *mut libc::c_void;
    // SAFETY: `lo..hi` lies inside one live allocation of the caller's,
    // in whole pages; these calls change how it is backed, not what it
    // holds, and a failure leaves it as it was.
    unsafe {
        libc::madvise(p, hi - lo, libc::MADV_HUGEPAGE);
        libc::madvise(p, hi - lo, MADV_COLLAPSE);
    }
}

#[cfg(not(target_os = "linux"))]
fn collapse(_lo: usize, _hi: usize) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn asks_only_for_whole_pages_once() {
        let v = vec![1u8; 5 * HUGE];
        let mut a = Advised::default();
        a.advise_slice(&v[..HUGE / 2]);
        assert_eq!((a.lo, a.hi), (0, 0));
        a.advise_slice(&v);
        let (lo, hi) = (a.lo, a.hi);
        assert!(lo % HUGE == 0 && hi % HUGE == 0 && hi - lo >= 3 * HUGE);
        a.advise_slice(&v[..3 * HUGE]);
        assert_eq!((a.lo, a.hi), (lo, hi));
        assert!(v.iter().all(|&b| b == 1));
    }
}
