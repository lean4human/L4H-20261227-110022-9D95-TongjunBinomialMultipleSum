import Ranges

namespace TongjunIdentity

private def gapTerm (v : ℤ → ℚ) (g j k : ℕ) : ℚ :=
  if k = j + g then v j * v k else 0

private def tailTerm (v : ℤ → ℚ) (t l m : ℕ) : ℚ :=
  if l + t ≤ m then v l * v m else 0

private theorem pair_expand (v : ℤ → ℚ) (m l k j : ℕ) :
    v j * v k * v l * v m * (productWeight ((k : ℤ) - j) ((m : ℤ) - l) : ℚ) =
      gapTerm v 2 j k * tailTerm v 1 l m - gapTerm v 0 j k * tailTerm v 3 l m := by
  have hk2 : (k : ℤ) - j = 2 ↔ k = j + 2 := by omega
  have hk0 : (k : ℤ) - j = 0 ↔ k = j + 0 := by omega
  have hm3 : 3 ≤ (m : ℤ) - l ↔ l + 3 ≤ m := by omega
  by_cases h2 : k = j + 2 <;> by_cases h0 : k = j + 0 <;>
    by_cases h1 : l < m <;> by_cases h3 : l + 3 ≤ m <;>
    simp [productWeight, gapTerm, tailTerm, hk2, hk0, hm3, h2, h0, h1, h3] <;> ring

private theorem factor_pairs (n : ℕ) (G H : ℕ → ℕ → ℚ) :
    (∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
      G j k * H l m) =
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, G j k) *
        ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, H l m := by
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range n) (f := G)]
  simp_rw [← Finset.mul_sum]

def gapSum (n : ℕ) (v : ℤ → ℚ) (g : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, v j * v ((j : ℤ) + g)

def tailSum (n : ℕ) (v : ℤ → ℚ) (r : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range (m - r), v l * v m

private theorem sum_gap (n g : ℕ) (v : ℤ → ℚ) (hv : vanishesOutside v ((n : ℤ) - 1)) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, gapTerm v g j k) = gapSum n v g := by
  unfold gapSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [gapTerm, Finset.sum_ite_eq', Finset.mem_range, Nat.cast_add]
  by_cases hj : j + g < n
  · simp [hj]
  · have hzero : v ((j : ℤ) + g) = 0 := hv _ (by simp [interval]; omega)
    simp [hj, hzero]

private theorem sum_tail (n r : ℕ) (v : ℤ → ℚ) :
    (∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, tailTerm v (r + 1) l m) = tailSum n v r := by
  unfold tailSum
  apply Finset.sum_congr rfl
  intro m hm
  have hmn := Finset.mem_range.mp hm
  have hsmall : m - r ≤ n := by omega
  calc
    _ = ∑ l ∈ Finset.range (m - r), tailTerm v (r + 1) l m := by
      symm
      refine Finset.sum_subset (Finset.range_mono hsmall) ?_
      intro l _ hl
      have hl' : m - r ≤ l := not_lt.mp (fun h => hl (Finset.mem_range.mpr h))
      simp [tailTerm, show ¬ l + (r + 1) ≤ m by omega]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      simp [tailTerm, show l + (r + 1) ≤ m by omega]

theorem pairs_ordered (n : ℕ) (v : ℤ → ℚ)
    (hv : vanishesOutside v ((n : ℤ) - 1)) :
    quarticSum v (fun x => pairCoeff x) = gapSum n v 2 * tailSum n v 0 - gapSum n v 0 * tailSum n v 2 := by
  rw [product_range n v hv]
  simp_rw [pair_expand, Finset.sum_sub_distrib, factor_pairs, sum_gap n _ v hv,
    sum_tail n 0 v, sum_tail n 2 v]


end TongjunIdentity
