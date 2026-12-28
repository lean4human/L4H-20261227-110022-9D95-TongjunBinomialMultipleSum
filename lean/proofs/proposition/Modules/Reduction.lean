import Coefficient

namespace TongjunIdentity

private def permuteOrder (e : Equiv.Perm (Fin 4)) : OrderIndex ≃ OrderIndex :=
  Equiv.prodCongr e (Equiv.prodCongr e (Equiv.prodCongr e e))

private theorem total_permute (v : Fin 4 → ℤ) (e : Equiv.Perm (Fin 4)) :
    permutationTotal (v ∘ e) = permutationTotal v := by
  unfold permutationTotal
  refine Fintype.sum_equiv (permuteOrder e) _ _ ?_
  rintro ⟨i, j, k, l⟩
  simp [permuteOrder, distinctOrders, signedWeight]

private theorem clip_neg (x : ℤ) : clip (-x) = -clip x := by
  unfold clip
  omega

private theorem total_congr (v w : Fin 4 → ℤ)
    (h : ∀ i j, clip (v j - v i) = clip (w j - w i)) :
    permutationTotal v = permutationTotal w := by
  unfold permutationTotal
  apply Finset.sum_congr rfl
  rintro ⟨i, j, k, l⟩ _
  simp only [signedWeight]
  rw [← determinant_clip (v j - v i) (v k - v j) (v l - v k),
    ← determinant_clip (w j - w i) (w k - w j) (w l - w k),
    ← determinant_clip (-(v j - v i)) (-(v k - v j)) (-(v l - v k)),
    ← determinant_clip (-(w j - w i)) (-(w k - w j)) (-(w l - w k)),
    ← product_clip (v j - v i) (v l - v k),
    ← product_clip (w j - w i) (w l - w k)]
  simp only [clip_neg, h]

private theorem sorted_clip (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i j : Fin 4) :
    clip (gaps (min 3 a) (min 3 b) (min 3 c) j -
      gaps (min 3 a) (min 3 b) (min 3 c) i) =
    clip (gaps a b c j - gaps a b c i) := by
  fin_cases i <;> fin_cases j <;> simp [gaps, clip] <;> omega

theorem total_zero (v : Fin 4 → ℤ) : permutationTotal v = 0 := by
  let w := v ∘ Tuple.sort v
  have hm : Monotone w := Tuple.monotone_sort v
  let a := w 1 - w 0
  let b := w 2 - w 1
  let c := w 3 - w 2
  have ha : 0 ≤ a := sub_nonneg.mpr (hm (by decide : (0 : Fin 4) ≤ 1))
  have hb : 0 ≤ b := sub_nonneg.mpr (hm (by decide : (1 : Fin 4) ≤ 2))
  have hc : 0 ≤ c := sub_nonneg.mpr (hm (by decide : (2 : Fin 4) ≤ 3))
  have hgap (i : Fin 4) : gaps a b c i = w i - w 0 := by
    fin_cases i <;> simp [gaps, a, b, c]
  let fa : Fin 4 := ⟨(min 3 a).toNat, by omega⟩
  let fb : Fin 4 := ⟨(min 3 b).toNat, by omega⟩
  let fc : Fin 4 := ⟨(min 3 c).toNat, by omega⟩
  have hfa : (fa.val : ℤ) = min 3 a := Int.toNat_of_nonneg (by omega)
  have hfb : (fb.val : ℤ) = min 3 b := Int.toNat_of_nonneg (by omega)
  have hfc : (fc.val : ℤ) = min 3 c := Int.toNat_of_nonneg (by omega)
  calc
    permutationTotal v = permutationTotal w := (total_permute v _).symm
    _ = permutationTotal (gaps a b c) := by
      apply total_congr
      intro i j
      rw [hgap, hgap, sub_sub_sub_cancel_right]
    _ = permutationTotal (gaps (min 3 a) (min 3 b) (min 3 c)) :=
      total_congr _ _ (fun i j => (sorted_clip a b c ha hb hc i j).symm)
    _ = 0 := by
      rw [← hfa, ← hfb, ← hfc]
      exact finite_rows fa fb fc


end TongjunIdentity
