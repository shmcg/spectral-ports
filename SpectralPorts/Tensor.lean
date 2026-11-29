import SpectralPorts.Sites

namespace SpectralPorts

/-- A shape together with a vector in the indexed tensor product of its site spaces. -/
structure Tensor (K : Type) [Field K] (s : ℕ) where
  dim : Fin s → ℕ
  val : SiteTensor K dim

namespace Tensor

variable {K : Type} [Field K] {s : ℕ}

noncomputable def coeff (A : Tensor K s) : IndexTuple A.dim → K :=
  SiteTensor.coordinateEquiv K A.dim A.val

noncomputable def ofCoeffs (m : Fin s → ℕ) (f : IndexTuple m → K) : Tensor K s :=
  ⟨m, (SiteTensor.coordinateEquiv K m).symm f⟩

@[simp] theorem coeff_ofCoeffs (m : Fin s → ℕ) (f : IndexTuple m → K) :
    (ofCoeffs m f).coeff = f :=
  (SiteTensor.coordinateEquiv K m).apply_symm_apply f

/-- The target A is obtained from the source B by one matrix per site. -/
def Restricts (A B : Tensor K s) : Prop :=
  ∃ M : (i : Fin s) → Fin (A.dim i) → Fin (B.dim i) → K,
    ∀ x, A.coeff x = ∑ y, B.coeff y * ∏ i, M i (x i) (y i)

/-- Group the two local factors at each site. -/
noncomputable def product (A B : Tensor K s) : Tensor K s :=
  ofCoeffs (fun i => A.dim i * B.dim i) fun x =>
    A.coeff (fun i => (finProdFinEquiv.symm (x i)).1) *
    B.coeff (fun i => (finProdFinEquiv.symm (x i)).2)

/-- Put A and B in disjoint local blocks, with mixed coefficients zero. -/
noncomputable def directSum (A B : Tensor K s) : Tensor K s := by
  classical
  apply ofCoeffs (fun i => A.dim i + B.dim i)
  intro x
  exact (if h : ∀ i, (x i).val < A.dim i then
      A.coeff (fun i => ⟨(x i).val, h i⟩) else 0) +
    (if h : ∀ i, A.dim i ≤ (x i).val then
      B.coeff (fun i => ⟨(x i).val - A.dim i, by
        have hx : (x i).val < A.dim i + B.dim i := (x i).isLt
        have := h i
        omega⟩) else 0)

noncomputable def scalar (a : K) : Tensor K s := ofCoeffs (fun _ => 1) (fun _ => a)

/-- Endpoints have dimension two. Every unused leg has dimension one. -/
noncomputable def wire (u v : Fin s) : Tensor K s :=
  ofCoeffs (fun i => if i = u ∨ i = v then 2 else 1) fun x =>
    if (x u).val = (x v).val then 1 else 0

end Tensor
end SpectralPorts
