import Binomial
import Shift

open Finset

namespace TongjunIdentity

theorem binomial_vanishes {n : ℕ} (hn : 1 ≤ n) :
    vanishesOutside (binomialV n) ((n : ℤ)-1) :=
  binomial_support hn

theorem binomial_leftDet {n l j : ℕ} (hjl : j < l) (hl : l < n) :
    leftDet (binomialV n) l j =
    (n : ℚ) * (↑(l-j : ℕ) : ℚ) * tongjunBinom n l * tongjunBinom n j /
      ((↑(n-l : ℕ) : ℚ) * (↑(n-j : ℕ) : ℚ)) :=
  binomial_left hjl hl

theorem binomial_rightDet {n m k : ℕ} (hkm : k < m) (hm : m < n) :
    rightDet (binomialV n) m k =
    (n : ℚ) * (↑(m-k : ℕ) : ℚ) * tongjunBinom n m * tongjunBinom n k /
      ((↑(m+1 : ℕ) : ℚ) * (↑(k+1 : ℕ) : ℚ)) :=
  binomial_right hkm hm

theorem binomial_first (n : ℕ) :
    (∑ l ∈ range n, ∑ k ∈ range l, ∑ j ∈ range k,
      leftDet (binomialV n) l j * rightDet (binomialV n) l k) =
    (n : ℚ)^2 * tongjunFirst n := by
  unfold tongjunFirst
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hl hk hj
  rw [binomial_leftDet (hj.trans hk) hl,binomial_rightDet hk hl]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem binomial_second (n : ℕ) :
    (∑ l ∈ range n, ∑ k ∈ range l, ∑ j ∈ range k,
      leftDet (binomialV n) k j * rightDet (binomialV n) l k) =
    (n : ℚ)^2 * tongjunSecond n := by
  unfold tongjunSecond
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hl hk hj
  rw [binomial_leftDet hj (hk.trans hl),binomial_rightDet hk hl]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem binomial_third (n : ℕ) :
    (∑ m ∈ range n, ∑ l ∈ range m, ∑ k ∈ range l, ∑ j ∈ range k,
      leftDet (binomialV n) l j * rightDet (binomialV n) m k) =
    (n : ℚ)^2 * tongjunThird n := by
  unfold tongjunThird
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun m hm => sum_congr rfl fun l hl => sum_congr rfl fun k hk =>
    sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hm hl hk hj
  rw [binomial_leftDet (hj.trans hk) (hl.trans hm),binomial_rightDet (hk.trans hl) hm]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

end TongjunIdentity
