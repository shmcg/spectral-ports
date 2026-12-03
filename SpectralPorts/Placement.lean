import Mathlib.Analysis.SpecialFunctions.Log.Base
import SpectralPorts.SpectralPoint
import SpectralPorts.Wire

namespace SpectralPorts

/-- Wire prices induce distances between the factor labels, now viewed as sites. -/
noncomputable def wireDistance {K : Type} [Field K] {S : Type*} [Fintype S]
    (F : IndexedSpectralPoint K S) (u v : S) : ℝ := by
  classical
  exact if u = v then 0 else Real.logb 2 (F.value (Tensor.wire u v))

section WireGeometry

variable {K : Type} [Field K] {S : Type*} [Fintype S]
variable (F : IndexedSpectralPoint K S)

theorem one_le_wire_price (u v : S) : 1 ≤ F.value (Tensor.wire u v) := by
  rw [← F.one_eq]
  exact F.mono _ _ (Tensor.scalar_one_restricts_wire u v)

@[simp] theorem wireDistance_self (u : S) : wireDistance F u u = 0 := by
  classical
  simp [wireDistance]

theorem wireDistance_nonneg (u v : S) : 0 ≤ wireDistance F u v := by
  classical
  by_cases h : u = v
  · simp [h]
  · rw [wireDistance, if_neg h]
    exact Real.logb_nonneg (by norm_num) (one_le_wire_price F u v)

theorem wireDistance_comm (u v : S) : wireDistance F u v = wireDistance F v u := by
  classical
  by_cases h : u = v
  · simp [h]
  · rw [wireDistance, if_neg h, wireDistance, if_neg (Ne.symm h), Tensor.wire_comm u v]

theorem wireDistance_triangle (u v w : S) :
    wireDistance F u w ≤ wireDistance F u v + wireDistance F v w := by
  classical
  by_cases huv : u = v
  · subst v
    simp
  by_cases hvw : v = w
  · subst w
    simp
  by_cases huw : u = w
  · simpa [huw] using add_nonneg (wireDistance_nonneg F u v) (wireDistance_nonneg F v w)
  simp only [wireDistance, if_neg huv, if_neg hvw, if_neg huw]
  have positive (a b : S) : 0 < F.value (Tensor.wire a b) :=
    lt_of_lt_of_le zero_lt_one (one_le_wire_price F a b)
  have price := F.mono _ _ (Tensor.wire_restricts_product (K := K) u v w)
  rw [F.mul_eq] at price
  rw [← Real.logb_mul (positive u v).ne' (positive v w).ne']
  exact Real.logb_le_logb_of_le (by norm_num) (positive u w) price

end WireGeometry

/-- Several vertices may occupy the same site. -/
structure Placement (K : Type) [Field K] (V : Type*) where
  sites : Type
  [finiteSites : Fintype sites]
  point : IndexedSpectralPoint K sites
  site : V → sites

attribute [instance] Placement.finiteSites

/-- Pull back wire distances along the vertex placement. -/
noncomputable def Placement.distance {K : Type} [Field K] {V : Type*}
    (p : Placement K V) (u v : V) : ℝ :=
  wireDistance p.point (p.site u) (p.site v)

/-- Strassen metrics include the pseudometrics induced by repeated sites. -/
def IsStrassenMetric (K : Type) [Field K] {V : Type*} (d : V → V → ℝ) : Prop :=
  ∃ p : Placement K V, d = p.distance

end SpectralPorts
