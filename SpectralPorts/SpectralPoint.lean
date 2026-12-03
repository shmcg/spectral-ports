import Mathlib.Data.Real.Basic
import SpectralPorts.Operations

namespace SpectralPorts

/-- The spectral-point axioms for tensors with a common set of factor labels. -/
structure IndexedSpectralPoint (K : Type) [Field K] (S : Type*) [Fintype S] where
  value : Tensor K S → ℝ
  nonneg : ∀ A, 0 ≤ value A
  zero_eq : value (Tensor.scalar 0) = 0
  one_eq : value (Tensor.scalar 1) = 1
  mono : ∀ A B, Tensor.Restricts A B → value A ≤ value B
  add_eq : ∀ A B, value (Tensor.directSum A B) = value A + value B
  mul_eq : ∀ A B, value (Tensor.product A B) = value A * value B

/-- A spectral point prices order-`r` tensors of all shapes. -/
abbrev SpectralPoint (K : Type) [Field K] (r : ℕ) := IndexedSpectralPoint K (Fin r)

end SpectralPorts
