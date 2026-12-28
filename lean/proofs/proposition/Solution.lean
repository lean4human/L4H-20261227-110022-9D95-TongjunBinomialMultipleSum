import Target
import BinomialSums
import Ordered
import Pairs

open TongjunIdentity

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hv := binomial_vanishes (by omega : 1 ≤ n)
  have h := quartic_identity (binomialV n) ((n : ℤ) - 1) hv
    (binomial_palindrome (by omega : 1 ≤ n))
  rw [determinants_ordered n _ hv, pairs_ordered n _ hv] at h
  have hg2 : gapSum n (binomialV n) 2 = Nat.choose (2 * n - 2) (n - 3) :=
    binomial_gap hn
  have hg0 : gapSum n (binomialV n) 0 = Nat.choose (2 * n - 2) (n - 1) := by
    simpa [gapSum, sq] using binomial_square hn
  have ht0 : tailSum n (binomialV n) 0 = tongjunDouble n 0 :=
    binomial_ordered n
  have ht2 : tailSum n (binomialV n) 2 = tongjunDouble n 2 :=
    binomial_separated n
  unfold detFirst detSecond detThird at h
  rw [binomial_first, binomial_second, binomial_third, hg2, hg0, ht0, ht2] at h
  calc
    _ = 2 * ((n : ℚ)^2 * tongjunFirst n) + (n : ℚ)^2 * tongjunSecond n +
        2 * ((n : ℚ)^2 * tongjunThird n) := h.symm
    _ = _ := by ring
