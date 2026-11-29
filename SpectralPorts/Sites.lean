import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

namespace SpectralPorts

abbrev IndexTuple {s : ℕ} (m : Fin s → ℕ) := (i : Fin s) → Fin (m i)

abbrev SiteTensor (K : Type) [Field K] {s : ℕ} (m : Fin s → ℕ) :=
  PiTensorProduct K (fun i => Fin (m i) → K)

namespace SiteTensor

variable (K : Type) [Field K] {s : ℕ} (m : Fin s → ℕ)

/-- Extend coordinatewise multiplication of local vectors by multilinearity. -/
noncomputable def coordinates : SiteTensor K m →ₗ[K] (IndexTuple m → K) :=
  PiTensorProduct.lift (MultilinearMap.pi fun x =>
    (MultilinearMap.mkPiAlgebra K (Fin s) K).compLinearMap
      (fun i => LinearMap.proj (R := K) (φ := fun _ : Fin (m i) => K) (x i)))

@[simp] theorem coordinates_tprod (v : (i : Fin s) → Fin (m i) → K) (x : IndexTuple m) :
    coordinates K m (PiTensorProduct.tprod K v) x = ∏ i, v i (x i) := by
  rw [coordinates, PiTensorProduct.lift.tprod]
  rfl

noncomputable def basisTensor (x : IndexTuple m) : SiteTensor K m :=
  PiTensorProduct.tprod K (fun i => Pi.basisFun K _ (x i))

theorem coordinates_basisTensor (x : IndexTuple m) :
    coordinates K m (basisTensor K m x) = Pi.basisFun K _ x := by
  classical
  funext y
  rw [basisTensor, coordinates_tprod]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp [Pi.single_eq_of_ne (Ne.symm hi)]

/-- Reconstruct a tensor by linear extension from the single-entry coordinate functions. -/
noncomputable def fromCoordinates : (IndexTuple m → K) →ₗ[K] SiteTensor K m :=
  (Pi.basisFun K (IndexTuple m)).constr K (basisTensor K m)

@[simp] theorem fromCoordinates_basis (x : IndexTuple m) :
    fromCoordinates K m (Pi.basisFun K _ x) = basisTensor K m x :=
  Basis.constr_basis _ _ _ _

/-- The coefficient equivalence for the actual indexed tensor product. -/
noncomputable def coordinateEquiv : SiteTensor K m ≃ₗ[K] (IndexTuple m → K) := by
  apply LinearEquiv.ofLinear (coordinates K m) (fromCoordinates K m)
  · apply (Pi.basisFun K (IndexTuple m)).ext
    intro x
    change coordinates K m (fromCoordinates K m (Pi.basisFun K _ x)) = _
    rw [fromCoordinates_basis, coordinates_basisTensor]
    rfl
  · apply PiTensorProduct.ext
    apply Basis.ext_multilinear_fin (fun i => Pi.basisFun K (Fin (m i)))
    intro x
    change fromCoordinates K m (coordinates K m (basisTensor K m x)) = basisTensor K m x
    rw [coordinates_basisTensor, fromCoordinates_basis]

@[simp] theorem coordinateEquiv_tprod (v : (i : Fin s) → Fin (m i) → K) (x : IndexTuple m) :
    coordinateEquiv K m (PiTensorProduct.tprod K v) x = ∏ i, v i (x i) :=
  coordinates_tprod K m v x

/-- The pure tensors of local standard basis vectors form a basis. -/
noncomputable def siteBasis : Basis (IndexTuple m) K (SiteTensor K m) :=
  (Pi.basisFun K _).map (coordinateEquiv K m).symm

theorem siteBasis_apply (x : IndexTuple m) : siteBasis K m x = basisTensor K m x :=
  fromCoordinates_basis K m x

end SiteTensor
end SpectralPorts
