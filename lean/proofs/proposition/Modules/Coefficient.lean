import Mathlib

namespace TongjunIdentity

def orderWeight (a b c : ℤ) : ℤ :=
  if 0 < a ∧ 0 ≤ b ∧ 0 ≤ c then if b = 0 then 1 else 2 else 0

def determinantWeight (a b c : ℤ) : ℤ :=
  orderWeight (a + (-1)) (b + 2) (c + (-1)) -
  orderWeight (a + 0) (b + 1) (c + (-2)) -
  orderWeight (a + (-2)) (b + 1) (c + 0) +
  orderWeight (a + (-1)) (b + 0) (c + (-1))

def productWeight (a c : ℤ) : ℤ :=
  (if a = 2 ∧ 0 < c then 1 else 0) - (if a = 0 ∧ 3 ≤ c then 1 else 0)

def clip (x : ℤ) : ℤ := max (-3) (min 3 x)

theorem order_clip (a b c x y z : ℤ) (hx : -2 ≤ x ∧ x ≤ 2)
    (hy : -2 ≤ y ∧ y ≤ 2) (hz : -2 ≤ z ∧ z ≤ 2) :
    orderWeight (clip a + x) (clip b + y) (clip c + z) = orderWeight (a + x) (b + y) (c + z) := by
  have first : 0 < clip a + x ↔ 0 < a + x := by unfold clip; omega
  have middle : 0 ≤ clip b + y ↔ 0 ≤ b + y := by unfold clip; omega
  have last : 0 ≤ clip c + z ↔ 0 ≤ c + z := by unfold clip; omega
  have tie : clip b + y = 0 ↔ b + y = 0 := by unfold clip; omega
  simp only [orderWeight, first, middle, last, tie]

theorem determinant_clip (a b c : ℤ) :
    determinantWeight (clip a) (clip b) (clip c) = determinantWeight a b c := by
  unfold determinantWeight
  rw [order_clip a b c (-1) 2 (-1) (by decide) (by decide) (by decide),
    order_clip a b c 0 1 (-2) (by decide) (by decide) (by decide),
    order_clip a b c (-2) 1 0 (by decide) (by decide) (by decide),
    order_clip a b c (-1) 0 (-1) (by decide) (by decide) (by decide)]

theorem product_clip (a c : ℤ) : productWeight (clip a) (clip c) = productWeight a c := by
  have two : clip a = 2 ↔ a = 2 := by unfold clip; omega
  have zero : clip a = 0 ↔ a = 0 := by unfold clip; omega
  have pos : 0 < clip c ↔ 0 < c := by unfold clip; omega
  have three : 3 ≤ clip c ↔ 3 ≤ c := by unfold clip; omega
  simp only [productWeight, two, zero, pos, three]

abbrev OrderIndex := Fin 4 × Fin 4 × Fin 4 × Fin 4

def distinctOrders (p : OrderIndex) : Prop :=
  let (i, j, k, l) := p
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

instance (p : OrderIndex) : Decidable (distinctOrders p) := by
  unfold distinctOrders
  rcases p with ⟨i,j,k,l⟩
  infer_instance

def signedWeight (v : Fin 4 → ℤ) (p : OrderIndex) : ℤ :=
  let (i, j, k, l) := p
  let a := v j - v i
  let b := v k - v j
  let c := v l - v k
  determinantWeight a b c + determinantWeight (-a) (-b) (-c) - 2 * productWeight a c

def permutationTotal (v : Fin 4 → ℤ) : ℤ :=
  ∑ p : OrderIndex, if distinctOrders p then signedWeight v p else 0

def gaps (a b c : ℤ) : Fin 4 → ℤ := ![0, a, a + b, a + b + c]

theorem finite_rows (a b c : Fin 4) : permutationTotal (gaps a.val b.val c.val) = 0 := by
  simp only [permutationTotal, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide


end TongjunIdentity
