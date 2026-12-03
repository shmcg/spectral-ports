import SpectralPorts.Operations

namespace SpectralPorts.Tensor

open scoped Classical

variable {K : Type} [Field K] {S : Type*}

/-- The two-factor binary wire is the identity coefficient table on two bits. -/
def binaryWire (K : Type) [Field K] : OrderTensor K 2 :=
  ofCoeffs (fun _ => 2) fun x => if x 0 = x 1 then 1 else 0

/-- Endpoints have dimension two. Every unused leg has dimension one. -/
noncomputable def wire (u v : S) : Tensor K S := by
  classical
  exact ofCoeffs (fun i => if i = u ∨ i = v then 2 else 1) fun x =>
    if (x u).val = (x v).val then 1 else 0

theorem wire_comm (u v : S) : wire (K := K) u v = wire v u := by
  classical
  let m (a b : S) (i : S) : ℕ := if i = a ∨ i = b then 2 else 1
  let table (dim : S → ℕ) (a b : S) : Tensor K S :=
    ofCoeffs dim fun x => if (x a).val = (x b).val then 1 else 0
  change table (m u v) u v = table (m v u) v u
  have h : m v u = m u v := by
    funext i
    exact if_congr or_comm rfl rfl
  rw [h]
  simp only [table, eq_comm]

/-- The unique supported tuple with the shared bit t. -/
noncomputable def wireLabel (u v : S) (t : Fin 2) : IndexTuple (wire (K := K) u v).dim := by
  classical
  intro i
  refine ⟨if i = u ∨ i = v then t.val else 0, ?_⟩
  change _ < (if i = u ∨ i = v then 2 else 1)
  split <;> simp_all

private theorem wireLabel_val (u v : S) (t : Fin 2) (i : S) :
    ((wireLabel (K := K) u v t) i).val = if i = u ∨ i = v then t.val else 0 := by
  classical
  by_cases h : i = u ∨ i = v <;> simp [wireLabel, h]

private theorem eq_label_iff (u v : S) (t : Fin 2) (x : IndexTuple (wire (K := K) u v).dim) :
    x = wireLabel u v t ↔ (x u).val = t.val ∧ (x v).val = t.val := by
  classical
  constructor
  · rintro rfl
    simp [wireLabel_val]
  · rintro ⟨hu,hv⟩
    funext i
    apply Fin.ext
    rw [wireLabel_val]
    by_cases h : i = u ∨ i = v
    · rw [if_pos h]
      rcases h with rfl | rfl <;> assumption
    · rw [if_neg h]
      have hi := (x i).isLt
      change _ < (if i = u ∨ i = v then 2 else 1) at hi
      rw [if_neg h] at hi
      omega

variable [Fintype S]

/-- Summing against a wire amounts to choosing its shared bit. -/
theorem sum_wire (u v : S) (g : IndexTuple (wire (K := K) u v).dim → K) :
    ∑ x, (wire u v).coeff x * g x = ∑ t : Fin 2, g (wireLabel u v t) := by
  classical
  have expand (x : IndexTuple (wire (K := K) u v).dim) :
      (wire u v).coeff x = ∑ t : Fin 2, if x = wireLabel u v t then 1 else 0 := by
    have hu := (x u).isLt
    change _ < (if u = u ∨ u = v then 2 else 1) at hu
    simp at hu
    rw [show (wire u v).coeff x = (if (x u).val = (x v).val then (1 : K) else 0) by simp [wire]]
    rw [Fin.sum_univ_two]
    simp only [eq_label_iff, Fin.val_zero, Fin.val_one]
    split_ifs <;> try simp_all <;> try omega
  simp_rw [expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Project every factor to its zero coordinate. -/
theorem scalar_one_restricts_wire (u v : S) :
    Restricts (scalar (1 : K)) (wire u v) := by
  classical
  refine ⟨fun _ _ y => if y.val = 0 then 1 else 0, fun x => ?_⟩
  rw [sum_wire]
  have h : ¬ ∀ i, ((wireLabel (K := K) u v 1) i).val = 0 := by
    intro hall
    simpa [wireLabel_val] using hall u
  simp [scalar, Fin.sum_univ_two, Fintype.prod_boole, h, wireLabel_val]

private theorem sum_wire_pair (a b c : S)
    (g : IndexTuple (product (wire (K := K) a b) (wire b c)).dim → K) :
    ∑ x, (product (wire a b) (wire b c)).coeff x * g x =
      ∑ r : Fin 2, ∑ t : Fin 2,
        g (pairIndex _ _ (wireLabel a b r, wireLabel b c t)) := by
  classical
  rw [← (pairIndex (wire a b) (wire b c)).sum_comp, Fintype.sum_prod_type]
  simp_rw [coeff_product, mul_assoc, ← Finset.mul_sum]
  rw [sum_wire]
  simp_rw [sum_wire]

/-- Contract the shared bits at b, retaining the two outer endpoint bits. -/
theorem wire_restricts_product (a b c : S) :
    Restricts (wire (K := K) a c) (product (wire a b) (wire b c)) := by
  classical
  let gate (i : S) (x : Fin ((wire (K := K) a c).dim i))
      (y : Fin ((product (wire (K := K) a b) (wire b c)).dim i)) : K :=
    let bits : Fin ((wire (K := K) a b).dim i) × Fin ((wire (K := K) b c).dim i) :=
      finProdFinEquiv.symm y
    if (i = a → x.val = bits.1.val) ∧ (i = b → bits.1.val = bits.2.val) ∧
        (i = c → x.val = bits.2.val) then 1 else 0
  refine ⟨gate, fun x => ?_⟩
  rw [sum_wire_pair]
  have evalGate (r t : Fin 2) :
      (∏ i, gate i (x i) (pairIndex _ _ (wireLabel a b r, wireLabel b c t) i)) =
      if (x a).val = r.val ∧ r = t ∧ (x c).val = t.val then 1 else 0 := by
    simp only [gate, pairIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Fintype.prod_boole]
    congr 1
    apply propext
    simp [forall_and, wireLabel_val, Fin.ext_iff]
  simp_rw [evalGate]
  have ha := (x a).isLt
  change _ < (if a = a ∨ a = c then 2 else 1) at ha
  simp at ha
  have hc := (x c).isLt
  change _ < (if c = a ∨ c = c then 2 else 1) at hc
  simp at hc
  rw [show (wire a c).coeff x = (if (x a).val = (x c).val then (1 : K) else 0) by simp [wire]]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  have ha' : (x a).val = 0 ∨ (x a).val = 1 := by omega
  have hc' : (x c).val = 0 ∨ (x c).val = 1 := by omega
  rcases ha' with h | h <;> rcases hc' with k | k <;> simp [h,k]

end SpectralPorts.Tensor
