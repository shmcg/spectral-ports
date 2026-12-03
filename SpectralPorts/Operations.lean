import SpectralPorts.Tensor

namespace SpectralPorts.Tensor

variable {K : Type} [Field K] {S : Type*}

/-- Pair the two coordinates independently at every site. -/
def pairIndex (A B : Tensor K S) :
    IndexTuple A.dim × IndexTuple B.dim ≃ IndexTuple (product A B).dim where
  toFun p i := finProdFinEquiv (p.1 i, p.2 i)
  invFun x := (fun i => (finProdFinEquiv.symm (x i)).1,
               fun i => (finProdFinEquiv.symm (x i)).2)
  left_inv p := by simp
  right_inv x := by funext i; exact finProdFinEquiv.apply_symm_apply (x i)

@[simp] theorem coeff_product (A B : Tensor K S) (x : IndexTuple A.dim) (y : IndexTuple B.dim) :
    (product A B).coeff (pairIndex A B (x,y)) = A.coeff x * B.coeff y := by
  simp only [product, coeff_ofCoeffs, pairIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

variable [Fintype S]

@[simp] theorem coeff_directSum_left [Nonempty S] (A B : Tensor K S) (x : IndexTuple A.dim) :
    (directSum A B).coeff (fun i => Fin.castAdd (B.dim i) (x i)) = A.coeff x := by
  classical
  simp [directSum, Fin.castAdd, (x _).isLt, Nat.not_le_of_lt]

@[simp] theorem coeff_directSum_right [Nonempty S] (A B : Tensor K S) (y : IndexTuple B.dim) :
    (directSum A B).coeff (fun i => Fin.natAdd (A.dim i) (y i)) = B.coeff y := by
  classical
  simp [directSum, Fin.natAdd]

theorem coeff_directSum_mixed (A B : Tensor K S) (z : IndexTuple (directSum A B).dim)
    {i j : S} (hi : (z i).val < A.dim i) (hj : A.dim j ≤ (z j).val) :
    (directSum A B).coeff z = 0 := by
  classical
  have h₁ : ¬ ∀ k, (z k).val < A.dim k := fun h => (Nat.not_lt_of_ge hj) (h j)
  have h₂ : ¬ ∀ k, A.dim k ≤ (z k).val := fun h => (Nat.not_le_of_lt hi) (h i)
  simp [directSum, h₁, h₂]

/-- With no sites, both direct-sum blocks contribute to the unique entry. -/
theorem coeff_directSum_empty [IsEmpty S] (A B : Tensor K S)
    (z : IndexTuple (directSum A B).dim) :
    (directSum A B).coeff z = A.coeff (fun i => isEmptyElim i) +
      B.coeff (fun i => isEmptyElim i) := by
  classical
  simp [directSum]
  congr 2 <;> funext i <;> exact isEmptyElim i

theorem Restricts.refl (A : Tensor K S) : Restricts A A := by
  classical
  refine ⟨fun _ i j => if j = i then 1 else 0, fun x => ?_⟩
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

theorem Restricts.trans {A B C : Tensor K S} (h : Restricts A B) (k : Restricts B C) :
    Restricts A C := by
  classical
  obtain ⟨M,hM⟩ := h
  obtain ⟨N,hN⟩ := k
  refine ⟨fun i x z => ∑ y, M i x y * N i y z, fun x => ?_⟩
  rw [hM]
  simp_rw [hN, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]
  ring

theorem Restricts.product {A A' B B' : Tensor K S}
    (ha : Restricts A A') (hb : Restricts B B') :
    Restricts (Tensor.product A B) (Tensor.product A' B') := by
  classical
  obtain ⟨M,hM⟩ := ha
  obtain ⟨N,hN⟩ := hb
  refine ⟨fun i x y => M i (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
    N i (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2, fun x => ?_⟩
  obtain ⟨⟨p,q⟩,rfl⟩ := (pairIndex A B).surjective x
  rw [coeff_product, hM, hN, ← (pairIndex A' B').sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [coeff_product, Finset.prod_mul_distrib]
  simp [pairIndex]
  ring

/-- Contract one factor of each table by summing over their common index. -/
def contract {P Q : Type*} (d : ℕ)
    (A : P → Fin d → K) (B : Fin d → Q → K) (p : P) (q : Q) : K :=
  ∑ t, A p t * B t q

end SpectralPorts.Tensor
