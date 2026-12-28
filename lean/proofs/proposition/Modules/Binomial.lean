import Target
import Mathlib

open Finset

namespace TongjunIdentity

def binomialV (n : ℕ) (i : ℤ) : ℚ :=
  if 0 ≤ i then tongjunBinom n i.toNat else 0

theorem binomial_nat (n i : ℕ) : binomialV n i = tongjunBinom n i := by
  simp [binomialV]

theorem binomial_support {n : ℕ} (hn : 1 ≤ n) :
    ∀ i : ℤ, i ∉ Finset.Icc 0 ((n : ℤ) - 1) → binomialV n i = 0 := by
  intro i hi
  simp only [mem_Icc] at hi
  unfold binomialV
  split
  · unfold tongjunBinom
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

theorem binomial_palindrome {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    binomialV n ((n : ℤ) - 1 - i) = binomialV n i := by
  by_cases h : 0 ≤ i ∧ i ≤ (n : ℤ) - 1
  · rw [binomialV, ite_eq_left (by omega), binomialV, ite_eq_left h.1]
    unfold tongjunBinom
    rw [show ((n : ℤ) - 1 - i).toNat = n - 1 - i.toNat by omega,
      Nat.choose_symm (by omega)]
  rw [binomial_support hn _ (by rw [mem_Icc]; omega),
    binomial_support hn _ (by rw [mem_Icc]; omega)]

theorem binomial_previous {n i : ℕ} (hi : i < n) :
    binomialV n ((i : ℤ)-1) = i * tongjunBinom n i / (n-i : ℕ) := by
  cases i with
  | zero => simp [binomialV]
  | succ i =>
    rw [show ((i.succ : ℤ)-1) = i by omega,binomial_nat]
    apply (eq_div_iff (by exact_mod_cast (show n - i.succ ≠ 0 by omega))).mpr
    unfold tongjunBinom
    rw [mul_comm (i.succ : ℚ),show n - i.succ = n-1-i by omega]
    exact_mod_cast (Nat.choose_succ_right_eq (n-1) i).symm

theorem binomial_next {n i : ℕ} (hi : i < n) :
    binomialV n ((i : ℤ)+1) =
      tongjunBinom n i * ((n : ℚ)-1-i) / (i+1 : ℕ) := by
  rw [show (i : ℤ)+1 = (↑(i+1 : ℕ) : ℤ) by omega,binomial_nat]
  apply (eq_div_iff (by positivity : ((i+1 : ℕ) : ℚ) ≠ 0)).mpr
  rw [show (n : ℚ)-1-i = (↑(n-1-i : ℕ) : ℚ) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
  unfold tongjunBinom
  exact_mod_cast Nat.choose_succ_right_eq (n-1) i

theorem binomial_left {n l j : ℕ} (hjl : j < l) (hl : l < n) :
    binomialV n ((l : ℤ)-1) * binomialV n j - binomialV n l * binomialV n ((j : ℤ)-1) =
    (n : ℚ) * (↑(l-j : ℕ) : ℚ) * tongjunBinom n l * tongjunBinom n j /
      ((↑(n-l : ℕ) : ℚ) * (↑(n-j : ℕ) : ℚ)) := by
  rw [binomial_previous hl,binomial_previous (hjl.trans hl),binomial_nat,binomial_nat,
    Nat.cast_sub hjl.le,Nat.cast_sub hl.le,Nat.cast_sub (hjl.trans hl).le]
  have hl' : (n : ℚ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have hj' : (n : ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hjl.trans hl).ne')
  field_simp
  ring

theorem binomial_right {n m k : ℕ} (hkm : k < m) (hm : m < n) :
    binomialV n m * binomialV n ((k : ℤ)+1) - binomialV n ((m : ℤ)+1) * binomialV n k =
    (n : ℚ) * (↑(m-k : ℕ) : ℚ) * tongjunBinom n m * tongjunBinom n k /
      ((↑(m+1 : ℕ) : ℚ) * (↑(k+1 : ℕ) : ℚ)) := by
  rw [binomial_next hm,binomial_next (hkm.trans hm),binomial_nat,binomial_nat,
    Nat.cast_sub hkm.le,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem binomial_convolution {n r : ℕ} (hr : r < n) :
    (∑ a ∈ range n, binomialV n a * binomialV n ((a : ℤ)+r)) =
      (Nat.choose (2*n-2) (n-1-r) : ℚ) := by
  rw [show 2*n-2 = n-1+(n-1) by omega,Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
  let f := fun a : ℕ => binomialV n a * binomialV n ((a : ℤ)+r)
  have hsub : range (n-1-r).succ ⊆ range n := range_mono (by omega)
  have hz (a : ℕ) (_ : a ∈ range n) (h : a ∉ range (n-1-r).succ) : f a = 0 := by
    simp only [mem_range] at h
    dsimp only [f]
    rw [binomial_support (by omega : 1 ≤ n) ((a : ℤ)+r) (by rw [mem_Icc]; omega),mul_zero]
  rw [← sum_subset hsub hz]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  dsimp only [f]
  rw [show (a : ℤ)+r = (↑(a+r : ℕ) : ℤ) by omega,binomial_nat,binomial_nat,
    show n-1-r-a = n-1-(a+r) by omega,Nat.cast_mul,Nat.choose_symm (by omega)]
  rfl

theorem binomial_gap {n : ℕ} (hn : 4 ≤ n) :
    (∑ a ∈ range n, binomialV n a * binomialV n ((a : ℤ)+2)) =
      (Nat.choose (2*n-2) (n-3) : ℚ) := by
  simpa only [Nat.cast_ofNat, Nat.sub_sub] using binomial_convolution (by omega : 2 < n)

theorem binomial_square {n : ℕ} (hn : 4 ≤ n) :
    (∑ a ∈ range n, binomialV n a ^ 2) = (Nat.choose (2*n-2) (n-1) : ℚ) := by
  simpa only [sq,Nat.cast_zero,add_zero,Nat.sub_zero] using
    binomial_convolution (by omega : 0 < n)

theorem binomial_pairs (n r : ℕ) :
    (∑ d ∈ range n, ∑ c ∈ range (d-r), binomialV n c * binomialV n d) =
      tongjunDouble n r := by
  let f := fun j : ℕ => ∑ c ∈ range (n-r-1-j), tongjunBinom n j * tongjunBinom n c
  have ht : tongjunDouble n r = ∑ j ∈ range n, f j := by
    apply sum_subset (range_mono (by omega : n-r ≤ n))
    intro j _ hj
    simp only [mem_range] at hj
    simp [show n-r-1-j = 0 by omega]
  rw [ht,← sum_range_reflect f]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  dsimp only [f]
  rw [show n-r-1-(n-1-d) = d-r by omega]
  refine sum_congr rfl fun c _ => ?_
  rw [binomial_nat,binomial_nat,mul_comm]
  unfold tongjunBinom
  rw [Nat.choose_symm (by omega : d ≤ n-1)]

theorem binomial_ordered (n : ℕ) :
    (∑ d ∈ range n, ∑ c ∈ range d, binomialV n c * binomialV n d) =
      tongjunDouble n 0 := binomial_pairs n 0

theorem binomial_separated (n : ℕ) :
    (∑ d ∈ range n, ∑ c ∈ range (d-2), binomialV n c * binomialV n d) =
      tongjunDouble n 2 := binomial_pairs n 2

end TongjunIdentity
