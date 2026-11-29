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

def HasPorts (K : Type) [Field K] : Prop :=
  ∃ (D : ℕ) (γ : ℝ), 0 < γ ∧ ∀ N : ℕ,
    ∃ (n : ℕ) (G : RegularGraph n), max 2 N ≤ n ∧ G.degree ≤ D ∧
      ∀ f : Placement K n,
        let d := fun u v => wireDistance f.point (f.site u) (f.site v)
        pairEnergy d ≤ γ * edgeEnergy G d

abbrev F2HasPorts : Prop := HasPorts (ZMod 2)

end SpectralPorts
