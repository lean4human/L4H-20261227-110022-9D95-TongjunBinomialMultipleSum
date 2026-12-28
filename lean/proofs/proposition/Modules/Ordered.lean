import Ranges

namespace TongjunIdentity

private theorem short_sum (f : ℕ → ℚ) {a n : ℕ} (ha : a ≤ n)
    (hz : ∀ i < n, a ≤ i → f i = 0) :
    (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range a, f i := by
  symm
  refine Finset.sum_subset (Finset.range_mono ha) ?_
  simpa only [Finset.mem_range, not_lt] using hz

def natWeight (m l k j : ℕ) : ℚ :=
  orderWeight ((k : ℤ) - j) ((l : ℤ) - k) ((m : ℤ) - l)

private theorem weight_formula (m l k j : ℕ) :
    natWeight m l k j =
      if j < k ∧ k ≤ l ∧ l ≤ m then (if k = l then 1 else 2) else 0 := by
  have ht : (l : ℤ) - k = 0 ↔ k = l := by omega
  by_cases hvalid : j < k ∧ k ≤ l ∧ l ≤ m <;> by_cases heq : k = l <;>
    simp [natWeight, orderWeight, ht, hvalid, heq]

private theorem ordered_inner (D : ℕ → ℕ → ℕ → ℕ → ℚ)
    {n m l : ℕ} (hln : l < n) (hlm : l ≤ m) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, natWeight m l k j * D m l k j) =
       2 * (∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k, D m l k j) +
         ∑ j ∈ Finset.range l, D m l l j := by
  have hk (k : ℕ) (hkn : k < n) (hkl : k ≤ l) :
      (∑ j ∈ Finset.range n, natWeight m l k j * D m l k j) =
        (if k = l then 1 else 2) * ∑ j ∈ Finset.range k, D m l k j := calc
    _ = ∑ j ∈ Finset.range k, natWeight m l k j * D m l k j := by
      apply short_sum _ hkn.le
      intro j _ hj
      simp [weight_formula, not_lt.mpr hj]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp [weight_formula, Finset.mem_range.mp hj, hkl, hlm]
  calc
    _ = ∑ k ∈ Finset.range (l + 1), ∑ j ∈ Finset.range n, natWeight m l k j * D m l k j := by
      apply short_sum _ hln
      intro k _ hbig
      simp [weight_formula, show ¬ k ≤ l by omega]
    _ = _ := by
      rw [Finset.sum_range_succ, hk l hln le_rfl, ite_eq_left rfl, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hkr
      have hkl := Finset.mem_range.mp hkr
      rw [hk k (hkl.trans hln) hkl.le]
      simp [ne_of_lt hkl]

private theorem ordered_outer (D : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hdiag : ∀ m j, D m m m j = 0) {n m : ℕ} (hmn : m < n) :
    (∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        natWeight m l k j * D m l k j) =
      2 * (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, D m m k j) +
      (∑ l ∈ Finset.range m, ∑ j ∈ Finset.range l, D m l l j) +
      2 * (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k, D m l k j) := by
  calc
    _ = ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        natWeight m l k j * D m l k j := by
      apply short_sum _ hmn
      intro l _ hbig
      simp [weight_formula, show ¬ l ≤ m by omega]
    _ = _ := by
      rw [Finset.sum_range_succ, ordered_inner D hmn le_rfl]
      simp only [hdiag, Finset.sum_const_zero, add_zero]
      have hl :
          (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            natWeight m l k j * D m l k j) =
          ∑ l ∈ Finset.range m, (2 * (∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k, D m l k j) +
            ∑ j ∈ Finset.range l, D m l l j) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hlm := Finset.mem_range.mp hl
        exact ordered_inner D (hlm.trans hmn) hlm.le
      rw [hl, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

def detFirst (n : ℕ) (v : ℤ → ℚ) : ℚ :=
  ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    leftDet v l j * rightDet v l k

def detSecond (n : ℕ) (v : ℤ → ℚ) : ℚ :=
  ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range l,
    leftDet v l j * rightDet v m l

def detThird (n : ℕ) (v : ℤ → ℚ) : ℚ :=
  ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    leftDet v l j * rightDet v m k

theorem determinants_ordered (n : ℕ) (v : ℤ → ℚ)
    (hv : vanishesOutside v ((n : ℤ) - 1)) :
    quarticSum v (fun x => detCoeff x) = 2 * detFirst n v + detSecond n v + 2 * detThird n v := by
  rw [determinant_range n v hv]
  let D (m l k j : ℕ) := leftDet v l j * rightDet v m k
  have hd (m j : ℕ) : D m m m j = 0 := by simp [D, rightDet, mul_comm]
  calc
    _ = ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        natWeight m l k j * D m l k j := by simp only [natWeight, D, mul_assoc]
    _ = ∑ m ∈ Finset.range n,
        (2 * (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, D m m k j) +
        (∑ l ∈ Finset.range m, ∑ j ∈ Finset.range l, D m l l j) +
        2 * (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k, D m l k j)) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact ordered_outer D hd (Finset.mem_range.mp hm)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, detFirst, detSecond, detThird, D]


end TongjunIdentity
