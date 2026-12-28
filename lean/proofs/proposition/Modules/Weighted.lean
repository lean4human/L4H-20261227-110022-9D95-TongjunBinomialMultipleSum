import Reduction

namespace TongjunIdentity

def detCoeff (x : Fin 4 → ℤ) : ℤ :=
  determinantWeight (x 1 - x 0) (x 2 - x 1) (x 3 - x 2)

def pairCoeff (x : Fin 4 → ℤ) : ℤ :=
  productWeight (x 1 - x 0) (x 3 - x 2)

def netCoeff (x : Fin 4 → ℤ) : ℤ :=
  detCoeff x + detCoeff (fun i => -x i) - 2 * pairCoeff x

private def labels : OrderIndex → Fin 4 → Fin 4
  | (i, j, k, l) => ![i, j, k, l]

private theorem labels_injective (p : OrderIndex) (h : distinctOrders p) :
    Function.Injective (labels p) := by
  rcases p with ⟨i, j, k, l⟩
  change i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l at h
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := h
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [labels, eq_comm]

private theorem signed_as_net (x : Fin 4 → ℤ) (p : OrderIndex) :
    signedWeight x p = netCoeff (x ∘ labels p) := by
  rcases p with ⟨i, j, k, l⟩
  simp [signedWeight, netCoeff, detCoeff, pairCoeff, labels, sub_eq_add_neg, add_comm]

private noncomputable def signedSum {ι : Type*} [Fintype ι] (u : ι → ℤ) (f : ι → ℚ)
    (c : (Fin 4 → ℤ) → ℤ) : ℚ :=
  ∑ q : Fin 4 → ι, (∏ i, f (q i)) * (c (u ∘ q) : ℚ)

private theorem signedSum_order {ι : Type*} [Fintype ι] (u : ι → ℤ) (f : ι → ℚ)
    (p : OrderIndex) (hp : distinctOrders p) :
    signedSum u f (fun x => signedWeight x p) = signedSum u f netCoeff := by
  let e := Equiv.ofBijective (labels p)
    (Finite.injective_iff_bijective.mp (labels_injective p hp))
  unfold signedSum
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ ?_
  intro q
  change (∏ i, f (q i)) * (signedWeight (u ∘ q) p : ℚ) = _
  rw [signed_as_net]
  change (∏ i, f (q i)) * (netCoeff (u ∘ q ∘ labels p) : ℚ) =
    (∏ i, f (q (e i))) * (netCoeff (u ∘ q ∘ e) : ℚ)
  have hprod : (∏ i, f (q i)) = ∏ i, f (q (e i)) :=
    (Fintype.prod_equiv e (fun i => f (q (e i))) (fun i => f (q i)) (fun _ => rfl)).symm
  rw [hprod]
  rfl

private theorem net_sum_zero {ι : Type*} [Fintype ι] (u : ι → ℤ) (f : ι → ℚ) :
    signedSum u f netCoeff = 0 := by
  classical
  have h : (∑ p : OrderIndex, if distinctOrders p then signedSum u f netCoeff else 0) = 0 := calc
    _ = ∑ p : OrderIndex, ∑ q : Fin 4 → ι,
        (∏ i, f (q i)) * ((if distinctOrders p then signedWeight (u ∘ q) p else 0 : ℤ) : ℚ) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : distinctOrders p
      · simpa [hp, signedSum] using (signedSum_order u f p hp).symm
      · simp [hp]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro q _
      rw [← Finset.mul_sum, ← Int.cast_sum]
      change (∏ i, f (q i)) * (permutationTotal (u ∘ q) : ℚ) = 0
      simp [total_zero]
  have hm : (∑ p : OrderIndex, if distinctOrders p then (1 : ℕ) else 0) = 24 := by
    simp only [Fintype.sum_prod_type]
    decide
  have hm' : (∑ p : OrderIndex, if distinctOrders p then (1 : ℚ) else 0) = 24 := by
    exact_mod_cast hm
  have hmul : (∑ p : OrderIndex, if distinctOrders p then signedSum u f netCoeff else 0) =
      (∑ p : OrderIndex, if distinctOrders p then (1 : ℚ) else 0) * signedSum u f netCoeff := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp
  rw [hmul, hm'] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem reflect_det {ι : Type*} [Fintype ι] (u : ι → ℤ) (f : ι → ℚ)
    (e : ι ≃ ι) (N : ℤ) (hu : ∀ i, u (e i) = N - u i) (hf : ∀ i, f (e i) = f i) :
    signedSum u f (fun x => detCoeff (fun i => -x i)) = signedSum u f detCoeff := by
  unfold signedSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) e) _ _ ?_
  intro q
  change (∏ i, f (q i)) * (detCoeff (fun i => -u (q i)) : ℚ) =
    (∏ i, f (e (q i))) * (detCoeff (fun i => u (e (q i))) : ℚ)
  simp only [hf, detCoeff, hu]
  congr 3 <;> ring

theorem weighted_identity {ι : Type*} [Fintype ι] (u : ι → ℤ) (f : ι → ℚ)
    (e : ι ≃ ι) (N : ℤ) (hu : ∀ i, u (e i) = N - u i) (hf : ∀ i, f (e i) = f i) :
    (∑ q : Fin 4 → ι, (∏ i, f (q i)) * (detCoeff (u ∘ q) : ℚ)) =
    ∑ q : Fin 4 → ι, (∏ i, f (q i)) * (pairCoeff (u ∘ q) : ℚ) := by
  change signedSum u f detCoeff = signedSum u f pairCoeff
  have h := net_sum_zero u f
  have hsplit : signedSum u f netCoeff =
      signedSum u f detCoeff + signedSum u f (fun x => detCoeff (fun i => -x i)) -
      2 * signedSum u f pairCoeff := by
    unfold signedSum
    simp only [netCoeff, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_sub,
      mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsplit, reflect_det u f e N hu hf] at h
  linarith


end TongjunIdentity
