import SpectralPorts.Tensor

namespace SpectralPorts

/-- Each internal edge has two ends, and each free index has one slot.
The equivalence assigns these ends and free indices to the local tensor slots. -/
structure TensorNetwork (K : Type) [Field K] (V E F : Type*) where
  Slot : V → Type
  slotEquiv : (Σ v, Slot v) ≃ (E × Bool) ⊕ F
  edgeDim : E → ℕ
  freeDim : F → ℕ
  localCoeffs : (v : V) →
    ((s : Slot v) → Fin ((slotEquiv ⟨v, s⟩).elim (fun e => edgeDim e.1) freeDim)) → K

namespace TensorNetwork

variable {K : Type} [Field K] {V E F : Type*}

/-- The value at a slot comes from its internal edge or its free index. -/
def slotIndex (N : TensorNetwork K V E F)
    (x : IndexTuple N.edgeDim) (y : IndexTuple N.freeDim) (v : V) (s : N.Slot v) :
    Fin ((N.slotEquiv ⟨v, s⟩).elim (fun e => N.edgeDim e.1) N.freeDim) :=
  match N.slotEquiv ⟨v, s⟩ with
  | .inl e => x e.1
  | .inr f => y f

/-- Sum over internal edge indices and keep the free indices as output factors. -/
noncomputable def contract [Fintype V] [Fintype E] [Fintype F]
    (N : TensorNetwork K V E F) : Tensor K F := by
  classical
  exact Tensor.ofCoeffs N.freeDim fun y =>
    ∑ x : IndexTuple N.edgeDim, ∏ v, N.localCoeffs v (N.slotIndex x y v)

end TensorNetwork
end SpectralPorts
