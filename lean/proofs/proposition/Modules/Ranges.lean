import Shift

namespace TongjunIdentity

private def intervalEquiv (n : ℕ) : Fin n ≃ ↥(interval ((n : ℤ) - 1)) where
  toFun j := ⟨j.val, Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩⟩
  invFun i := ⟨i.val.toNat, by
    have hi := Finset.mem_Icc.mp i.property
    omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv i := Subtype.ext (Int.toNat_of_nonneg (Finset.mem_Icc.mp i.property).1)

private def reverseTuple (n : ℕ) :
    (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → ↥(interval ((n : ℤ) - 1))) where
  toFun t := ![intervalEquiv n t.2.2.2, intervalEquiv n t.2.2.1,
    intervalEquiv n t.2.1, intervalEquiv n t.1]
  invFun x := ((intervalEquiv n).symm (x 3), (intervalEquiv n).symm (x 2),
    (intervalEquiv n).symm (x 1), (intervalEquiv n).symm (x 0))
  left_inv x := by rcases x with ⟨m, l, k, j⟩; simp
  right_inv x := by ext i; fin_cases i <;> simp

theorem range_four (n : ℕ) (F : Quad → ℚ)
    (h : ∀ x, (∃ i, x i ∉ interval ((n : ℤ) - 1)) → F x = 0) :
    (∑ᶠ x : Quad, F x) =
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        F ![(j : ℤ), (k : ℤ), (l : ℤ), (m : ℤ)] := by
  classical
  rw [finsum_eq_finsetSum_of_support_subset F
    (s := Finset.univ.map (inside ((n : ℤ) - 1))), Finset.sum_map]
  · calc
      _ = ∑ x : Fin n × Fin n × Fin n × Fin n, F (inside _ (reverseTuple n x)) :=
        (Fintype.sum_equiv (reverseTuple n) _ _ (fun _ => rfl)).symm
      _ = _ := by
        simp only [Fintype.sum_prod_type, reverseTuple, Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [dite_eq_left (Finset.mem_range.mp hm)]
        apply Finset.sum_congr rfl
        intro l hl
        simp only [dite_eq_left (Finset.mem_range.mp hl)]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [dite_eq_left (Finset.mem_range.mp hk)]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [dite_eq_left (Finset.mem_range.mp hj)]
        congr 1
        funext i
        fin_cases i <;> rfl
  · intro x hx
    have hi (i : Fin 4) : x i ∈ interval ((n : ℤ) - 1) := by
      by_contra hi
      exact hx (h x ⟨i, hi⟩)
    exact Finset.mem_map.mpr ⟨fun i => ⟨x i, hi i⟩, Finset.mem_univ _, rfl⟩

private theorem det_vanishes (n : ℕ) (v : ℤ → ℚ)
    (hv : vanishesOutside v ((n : ℤ) - 1)) (x : Quad)
    (hx : ∃ i, x i ∉ interval ((n : ℤ) - 1)) :
    (orderCoeff x : ℚ) * leftDet v (x 2) (x 0) * rightDet v (x 3) (x 1) = 0 := by
  by_cases h : x 0 < x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3
  · have hbounds : x 0 < 0 ∨ (n : ℤ) - 1 < x 3 := by
      obtain ⟨i, hi⟩ := hx
      simp only [interval, Finset.mem_Icc, not_and_or, not_le] at hi
      fin_cases i <;> simp at hi <;> omega
    rcases hbounds with hlow | hhigh
    · have h0 : v (x 0) = 0 := hv _ (by simp [interval]; omega)
      have h1 : v (x 0 - 1) = 0 := hv _ (by simp [interval]; omega)
      simp [leftDet, h0, h1]
    · have h0 : v (x 3) = 0 := hv _ (by simp [interval]; omega)
      have h1 : v (x 3 + 1) = 0 := hv _ (by simp [interval]; omega)
      simp [rightDet, h0, h1]
  · simp [orderCoeff, orderWeight, h]

theorem determinant_range (n : ℕ) (v : ℤ → ℚ)
    (hv : vanishesOutside v ((n : ℤ) - 1)) :
    quarticSum v (fun x => detCoeff x) =
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (orderWeight ((k : ℤ) - j) ((l : ℤ) - k) ((m : ℤ) - l) : ℚ) *
          leftDet v l j * rightDet v m k := by
  rw [← expanded_determinants v _ hv, range_four n _ (det_vanishes n v hv)]
  simp [orderCoeff]

theorem product_range (n : ℕ) (v : ℤ → ℚ)
    (hv : vanishesOutside v ((n : ℤ) - 1)) :
    quarticSum v (fun x => pairCoeff x) =
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        v j * v k * v l * v m * (productWeight ((k : ℤ) - j) ((m : ℤ) - l) : ℚ) := by
  unfold quarticSum
  rw [range_four n]
  · simp [pairCoeff, Fin.prod_univ_four]
  · rintro x ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hv _ hi), zero_mul]


end TongjunIdentity
