import Mathlib.Analysis.SpecialFunctions.Log.Base
import SpectralPorts.Tensor

namespace SpectralPorts

variable (K : Type) [Field K] (S : Type*) [Fintype S]

/-- A normalized, restriction-monotone evaluation on all local dimensions. -/
structure SpectralPoint where
  value : Tensor K S → ℝ
  nonneg : ∀ A, 0 ≤ value A
  zero_eq : value (Tensor.scalar 0) = 0
  one_eq : value (Tensor.scalar 1) = 1
  mono : ∀ A B, Tensor.Restricts A B → value A ≤ value B
  add_eq : ∀ A B, value (Tensor.directSum A B) = value A + value B
  mul_eq : ∀ A B, value (Tensor.product A B) = value A * value B

variable {K S}

/-- Unit-price normalization. A repeated endpoint has distance zero. -/
noncomputable def wireDistance (F : SpectralPoint K S) (u v : S) : ℝ := by
  classical
  exact if u = v then 0 else Real.logb 2 (F.value (Tensor.wire u v))

/-- Several vertices may occupy the same site. -/
structure Placement (K : Type) [Field K] (n : ℕ) where
  sites : Type
  [finiteSites : Fintype sites]
  point : SpectralPoint K sites
  site : Fin n → sites

attribute [instance] Placement.finiteSites

end SpectralPorts
