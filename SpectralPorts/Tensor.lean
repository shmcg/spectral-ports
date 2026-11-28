import Mathlib

namespace SpectralPorts

/-- Coordinates in a chosen basis at each of s labeled sites. -/
structure Tensor (K : Type) (s : ℕ) where
  dim : Fin s → ℕ
  coeff : ((i : Fin s) → Fin (dim i)) → K

namespace Tensor

variable {K : Type} [Field K] {s : ℕ}

/-- The target A is obtained from the source B by one matrix per site. -/
def Restricts (A B : Tensor K s) : Prop :=
  ∃ M : (i : Fin s) → Fin (A.dim i) → Fin (B.dim i) → K,
    ∀ x, A.coeff x = ∑ y, B.coeff y * ∏ i, M i (x i) (y i)

/-- Group the two local factors at each site. -/
noncomputable def product (A B : Tensor K s) : Tensor K s := by sorry

/-- Put A and B in disjoint local blocks, with mixed coefficients zero. -/
noncomputable def directSum (A B : Tensor K s) : Tensor K s := by sorry

def scalar (a : K) : Tensor K s := ⟨fun _ => 1, fun _ => a⟩

/-- Endpoints have dimension two. Every unused leg has dimension one. -/
def wire (u v : Fin s) : Tensor K s where
  dim i := if i = u ∨ i = v then 2 else 1
  coeff x := if (x u).val = (x v).val then 1 else 0

end Tensor
end SpectralPorts
