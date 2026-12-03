import SpectralPorts.Sites

namespace SpectralPorts

/-- A shape and its table of coefficients, indexed by factor labels. -/
structure Tensor (K : Type) [Field K] (S : Type*) where
  dim : S → ℕ
  coeff : IndexTuple dim → K

/-- An order-`r` tensor has factors numbered from zero to `r - 1`. -/
abbrev OrderTensor (K : Type) [Field K] (r : ℕ) := Tensor K (Fin r)

namespace Tensor

variable {K : Type} [Field K] {S : Type*}

def ofCoeffs (m : S → ℕ) (f : IndexTuple m → K) : Tensor K S :=
  ⟨m, f⟩

@[simp] theorem coeff_ofCoeffs (m : S → ℕ) (f : IndexTuple m → K) :
    (ofCoeffs m f).coeff = f := rfl

variable [Fintype S]

/-- The vector represented by the coefficient table in the tensor product basis. -/
noncomputable def val (A : Tensor K S) : SiteTensor K A.dim :=
  (SiteTensor.coordinateEquiv K A.dim).symm A.coeff

@[simp] theorem coordinates_val (A : Tensor K S) :
    SiteTensor.coordinateEquiv K A.dim A.val = A.coeff :=
  (SiteTensor.coordinateEquiv K A.dim).apply_symm_apply A.coeff

/-- The target A is obtained from the source B by one matrix per site. -/
def Restricts (A B : Tensor K S) : Prop := by
  classical
  exact ∃ M : (i : S) → Fin (A.dim i) → Fin (B.dim i) → K,
    ∀ x, A.coeff x = ∑ y, B.coeff y * ∏ i, M i (x i) (y i)

/-- Group the two local factors at each site. -/
noncomputable def product (A B : Tensor K S) : Tensor K S :=
  ofCoeffs (fun i => A.dim i * B.dim i) fun x =>
    A.coeff (fun i => (finProdFinEquiv.symm (x i)).1) *
    B.coeff (fun i => (finProdFinEquiv.symm (x i)).2)

/-- Put A and B in disjoint local blocks, with mixed coefficients zero. -/
noncomputable def directSum (A B : Tensor K S) : Tensor K S := by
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

noncomputable def scalar (a : K) : Tensor K S := ofCoeffs (fun _ => 1) (fun _ => a)

end Tensor
end SpectralPorts
