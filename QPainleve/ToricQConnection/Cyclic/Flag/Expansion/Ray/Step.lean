/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective

/-!
# The ray filtration cut out by a cyclic end flag

Every intermediate stage gives a decreasing exhaustive chain on the
source of an expansion. The intersection is exactly the kernel of this
one projection. A spanning expansion stable under the local coordinate
recovers every lattice by taking the power series span and gives pure
inclusions of the preimages.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m r : ℕ} {a : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local instance : IsScalarTower R R⸨X⸩ M := .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

variable (D : CyclicEndFlag p F m a t d L)

variable [AddCommGroup W] [Module R W] {f : W →ₗ[R] M}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

include hz hf

/-- All principal parts, also at intermediate flag positions, form
a projective coefficient module. -/
theorem projective_quotient_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    Module.Projective R (W ⧸ D.expansionStep f k j) := by
  let P := (D.lattice k j).toSubmodule
  have : Module.Projective R (M ⧸ P.restrictScalars R) :=
    projective_quotient_restrictScalars (D.lattice k j).span_eq_top
  rw [expansionStep_eq_comap]
  exact Module.Projective.of_equiv (f.quotientComapEquivOfSupEqTop _
    (LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hf
      (D.lattice k j).span_eq_top)).symm

/-- The submodule cut out by any single flag bound stays embedded
after tensoring with an arbitrary module. -/
theorem isPure_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    (D.expansionStep f k j).subtype.IsPure := by
  have := D.projective_quotient_expansionStep hz hf k j
  exact LinearMap.isPure_of_exact_of_flat (D.expansionStep f k j).subtype_injective
    (LinearMap.exact_subtype_mkQ _) (D.expansionStep f k j).mkQ_surjective

end QPainleve.ToricQConnection.CyclicEndFlag
