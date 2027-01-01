/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.RingTheory.Finiteness.Basic

/-! # Transport of finite projective modules along ring equivalences -/

public section

/-- Changing the scalar ring by an equivalence preserves finite projectivity
for the module structure pulled back along the equivalence. -/
theorem Module.finite_projective_compHom {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (M : Type*) [AddCommMonoid M] [Module S M]
    [Module.Finite S M] [Module.Projective S M] :
    letI := Module.compHom M e.toRingHom
    Module.Finite R M ∧ Module.Projective R M := by
  let := Module.compHom M e.toRingHom
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let g : M ≃ₛₗ[(e : R →+* S)] M :=
    { Equiv.refl _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨Module.Finite.compHom_of_surjective e.toRingHom e.surjective,
    Module.Projective.of_equiv g.symm⟩
