import Mathlib.Algebra.Field.ZMod
import SpectralPorts.Placement

namespace SpectralPorts

/-- m u v counts arcs from u to v, including any loops. -/
structure RegularGraph (n : ℕ) where
  degree : ℕ
  positive : 0 < degree
  m : Fin n → Fin n → ℕ
  symmetric : ∀ u v, m u v = m v u
  regular : ∀ u, ∑ v, m u v = degree

noncomputable def pairEnergy {n : ℕ} (d : Fin n → Fin n → ℝ) : ℝ :=
  (∑ u, ∑ v, (d u v)^2) / (n : ℝ)^2

noncomputable def edgeEnergy {n : ℕ} (G : RegularGraph n) (d : Fin n → Fin n → ℝ) : ℝ :=
  (∑ u, ∑ v, (G.m u v : ℝ) * (d u v)^2) / ((n : ℝ) * G.degree)

/-- Every Strassen metric has edge energy at least `γ` times its pair energy. -/
def IsStrassenExpander (K : Type) [Field K] {n : ℕ}
    (G : RegularGraph n) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ d : Fin n → Fin n → ℝ,
    IsStrassenMetric K d → γ * pairEnergy d ≤ edgeEnergy G d

/-- The reciprocal form of expansion used in the placement formulation of ports. -/
theorem isStrassenExpander_iff_placement {K : Type} [Field K] {n : ℕ}
    {G : RegularGraph n} {γ : ℝ} (hγ : 0 < γ) :
    IsStrassenExpander K G γ ↔
      ∀ p : Placement K (Fin n), pairEnergy p.distance ≤ (1 / γ) * edgeEnergy G p.distance := by
  have convert (d : Fin n → Fin n → ℝ) :
      γ * pairEnergy d ≤ edgeEnergy G d ↔
        pairEnergy d ≤ (1 / γ) * edgeEnergy G d := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
  constructor
  · intro h p
    exact (convert p.distance).mp (h.2 p.distance ⟨p, rfl⟩)
  · intro h
    refine ⟨hγ, ?_⟩
    rintro d ⟨p, rfl⟩
    exact (convert p.distance).mpr (h p)

/-- Ports is the existence of arbitrarily large Strassen expanders with uniform bounds. -/
def HasPorts (K : Type) [Field K] : Prop :=
  ∃ (D : ℕ) (γ : ℝ), 0 < γ ∧ ∀ N : ℕ,
    ∃ (n : ℕ) (G : RegularGraph n), max 2 N ≤ n ∧ G.degree ≤ D ∧
      IsStrassenExpander K G γ

abbrev F2HasPorts : Prop := HasPorts (ZMod 2)

end SpectralPorts
