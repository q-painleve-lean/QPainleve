/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
import QPainleve.RingTheory.Pure.Basic

/-!
# Projectivity and purity of expansion principal parts

For a spanning expansion with coordinate-stable range, the quotient by
any single expansion step is projective, so the step stays embedded
after arbitrary base change.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)
    {V : Type*} [AddCommGroup V] [Module R V] {g : V →ₗ[R] M}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range g = Set.range g)
    (hf : span R⸨X⸩ (Set.range g) = ⊤)

include hz hf

/-- All principal parts, also at intermediate flag positions, form
a projective coefficient module. -/
theorem projective_quotient_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    Module.Projective R (V ⧸ D.expansionStep g k j) := by
  rw [expansionStep_eq_comap]
  exact LinearMap.projective_quotient_comap_restrictScalars hz hf (D.lattice k j).span_eq_top

/-- The submodule cut out by any single flag bound stays embedded
after tensoring with an arbitrary module. -/
theorem isPure_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    (D.expansionStep g k j).subtype.IsPure := by
  have := D.projective_quotient_expansionStep hz hf k j
  exact Submodule.isPure_subtype_restrictScalars_of_flat_quotient (R := R) (D.expansionStep g k j)

end QPainleve.ToricQConnection.CyclicEndFlag
