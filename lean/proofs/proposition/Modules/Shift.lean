import Weighted

namespace TongjunIdentity

abbrev Quad := Fin 4 → ℤ

def interval (N : ℤ) := Finset.Icc (0 : ℤ) N

def vanishesOutside (v : ℤ → ℚ) (N : ℤ) : Prop :=
  ∀ i, i ∉ interval N → v i = 0

noncomputable def quarticSum (v : ℤ → ℚ) (c : Quad → ℚ) : ℚ :=
  ∑ᶠ x : Quad, (∏ i, v (x i)) * c x

def inside (N : ℤ) : (Fin 4 → ↥(interval N)) ↪ Quad where
  toFun x i := (x i : ℤ)
  inj' := by
    intro a b h
    exact funext fun i => Subtype.ext (congrFun h i)

private theorem support_subset (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N)
    (c : Quad → ℚ) :
    Function.support (fun x : Quad => (∏ i, v (x i)) * c x) ⊆
      (Finset.univ.map (inside N) : Set Quad) := by
  classical
  intro x hx
  have h (i : Fin 4) : x i ∈ interval N := by
    by_contra hi
    have hp : (∏ j, v (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hv (x i) hi)
    exact hx (by change (∏ j, v (x j)) * c x = 0; rw [hp, zero_mul])
  exact Finset.mem_map.mpr ⟨fun i => ⟨x i, h i⟩, Finset.mem_univ _, rfl⟩

private theorem quartic_support (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N)
    (c : Quad → ℚ) :
    (fun x : Quad => (∏ i, v (x i)) * c x).HasFiniteSupport :=
  (Finset.univ.map (inside N)).finite_toSet.subset (support_subset v N hv c)

theorem quartic_restrict (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N)
    (c : Quad → ℚ) :
    quarticSum v c = ∑ x : Fin 4 → ↥(interval N), (∏ i, v (x i)) * c (inside N x) := by
  unfold quarticSum
  rw [finsum_eq_finsetSum_of_support_subset _ (support_subset v N hv c), Finset.sum_map]
  rfl

def reflectInterval (N : ℤ) : ↥(interval N) ≃ ↥(interval N) where
  toFun i := ⟨N - i.val, by
    have hi := Finset.mem_Icc.mp i.property
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun i := ⟨N - i.val, by
    have hi := Finset.mem_Icc.mp i.property
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv i := Subtype.ext (by simp)
  right_inv i := Subtype.ext (by simp)

theorem quartic_identity (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N)
    (hrev : ∀ i, v (N - i) = v i) :
    quarticSum v (fun x => detCoeff x) = quarticSum v (fun x => pairCoeff x) := by
  rw [quartic_restrict v N hv, quartic_restrict v N hv]
  exact weighted_identity Subtype.val (fun i => v i) (reflectInterval N) N
    (fun _ => rfl) (fun i => hrev i)

def orderCoeff (x : Quad) : ℤ :=
  orderWeight (x 1 - x 0) (x 2 - x 1) (x 3 - x 2)

def leftDet (v : ℤ → ℚ) (l j : ℤ) := v (l - 1) * v j - v l * v (j - 1)

def rightDet (v : ℤ → ℚ) (m k : ℤ) := v m * v (k + 1) - v (m + 1) * v k

def shifts : Fin 4 → Quad :=
  ![![0, 1, -1, 0], ![0, 0, -1, 1], ![-1, 1, 0, 0], ![-1, 0, 0, 1]]

private theorem translate (v : ℤ → ℚ) (s : Quad) :
    (∑ᶠ x : Quad, (∏ i, v (x i + s i)) * (orderCoeff x : ℚ)) =
      quarticSum v (fun x => orderCoeff (x - s)) := by
  unfold quarticSum
  let f : Quad → ℚ := fun x => (∏ i, v (x i)) * (orderCoeff (x - s) : ℚ)
  have h := finsum_comp_equiv (Equiv.addRight s) (f := f)
  change (∑ᶠ x : Quad, f (x + s)) = ∑ᶠ x, f x at h
  simpa only [Pi.add_apply, add_sub_cancel_right, f] using h

private theorem translated_support (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N)
    (s : Quad) :
    (fun x : Quad => (∏ i, v (x i + s i)) * (orderCoeff x : ℚ)).HasFiniteSupport := by
  have h := quartic_support v N hv (fun x => (orderCoeff (x - s) : ℚ))
  have h' := h.comp_of_injective (Equiv.addRight s).injective
  change (fun x : Quad => (∏ i, v ((x + s) i)) *
    (orderCoeff (x + s - s) : ℚ)).HasFiniteSupport at h'
  simpa only [Pi.add_apply, add_sub_cancel_right] using h'

private theorem det_coeff_expand (x : Quad) :
    detCoeff x = orderCoeff (x - shifts 0) - orderCoeff (x - shifts 1) -
        orderCoeff (x - shifts 2) + orderCoeff (x - shifts 3) := by
  have h0 : orderCoeff (x - shifts 0) =
      orderWeight (x 1 - x 0 + (-1)) (x 2 - x 1 + 2) (x 3 - x 2 + (-1)) := by
    unfold orderCoeff
    congr 1 <;> simp [shifts] <;> ring
  have h1 : orderCoeff (x - shifts 1) =
      orderWeight (x 1 - x 0 + 0) (x 2 - x 1 + 1) (x 3 - x 2 + (-2)) := by
    unfold orderCoeff
    congr 1 <;> simp [shifts] <;> ring
  have h2 : orderCoeff (x - shifts 2) =
      orderWeight (x 1 - x 0 + (-2)) (x 2 - x 1 + 1) (x 3 - x 2 + 0) := by
    unfold orderCoeff
    congr 1 <;> simp [shifts] <;> ring
  have h3 : orderCoeff (x - shifts 3) =
      orderWeight (x 1 - x 0 + (-1)) (x 2 - x 1 + 0) (x 3 - x 2 + (-1)) := by
    unfold orderCoeff
    congr 1 <;> simp [shifts] <;> ring
  rw [h0, h1, h2, h3]
  rfl

private theorem det_expand (v : ℤ → ℚ) (x : Quad) :
    (orderCoeff x : ℚ) * leftDet v (x 2) (x 0) * rightDet v (x 3) (x 1) =
      (∏ i, v (x i + shifts 0 i)) * (orderCoeff x : ℚ) -
      (∏ i, v (x i + shifts 1 i)) * (orderCoeff x : ℚ) -
      (∏ i, v (x i + shifts 2 i)) * (orderCoeff x : ℚ) +
      (∏ i, v (x i + shifts 3 i)) * (orderCoeff x : ℚ) := by
  simp [Fin.prod_univ_four, shifts, leftDet, rightDet, sub_eq_add_neg]
  ring

theorem expanded_determinants (v : ℤ → ℚ) (N : ℤ) (hv : vanishesOutside v N) :
    (∑ᶠ x : Quad, (orderCoeff x : ℚ) * leftDet v (x 2) (x 0) * rightDet v (x 3) (x 1)) =
    quarticSum v (fun x => detCoeff x) := by
  let f (i : Fin 4) : Quad → ℚ := fun x => (∏ j, v (x j + shifts i j)) * (orderCoeff x : ℚ)
  let g (i : Fin 4) : Quad → ℚ := fun x => (∏ j, v (x j)) * (orderCoeff (x - shifts i) : ℚ)
  have hf (i : Fin 4) : (f i).HasFiniteSupport := translated_support v N hv (shifts i)
  have hg (i : Fin 4) : (g i).HasFiniteSupport := quartic_support v N hv _
  have hmap (i : Fin 4) : finsum (f i) = finsum (g i) := translate v (shifts i)
  have lhs : (∑ᶠ x : Quad, (orderCoeff x : ℚ) * leftDet v (x 2) (x 0) * rightDet v (x 3) (x 1)) =
      finsum (f 0 - f 1 - f 2 + f 3) := by
    congr 1
    funext x
    exact det_expand v x
  have rhs : quarticSum v (fun x => detCoeff x) = finsum (g 0 - g 1 - g 2 + g 3) := by
    unfold quarticSum
    congr 1
    funext x
    simp [det_coeff_expand, g, mul_sub, mul_add]
  have group (u : Fin 4 → Quad → ℚ) (hu : ∀ i, (u i).HasFiniteSupport) :
      finsum (u 0 - u 1 - u 2 + u 3) = finsum (u 0) - finsum (u 1) - finsum (u 2) + finsum (u 3) := by
    have h₂ : finsum (u 0 - u 1) = finsum (u 0) - finsum (u 1) :=
      finsum_sub_distrib (hu 0) (hu 1)
    have h₃ : finsum (u 0 - u 1 - u 2) = finsum (u 0 - u 1) - finsum (u 2) :=
      finsum_sub_distrib ((hu 0).sub (hu 1)) (hu 2)
    calc
      _ = finsum (u 0 - u 1 - u 2) + finsum (u 3) :=
        finsum_add_distrib (((hu 0).sub (hu 1)).sub (hu 2)) (hu 3)
      _ = _ := by rw [h₃, h₂]
  rw [lhs, rhs, group f hf, group g hg]
  simp only [hmap]


end TongjunIdentity
