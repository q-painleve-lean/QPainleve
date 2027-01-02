/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # Base change of relative subquotients of projective lattices -/

public section

open Submodule

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
    {B' K' V' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
    [AddCommGroup V'] [Module B' V'] [Module K' V'] [IsScalarTower B' K' V']
    [Algebra B B'] [Algebra K K'] [Algebra B K']
    [IsScalarTower B K K'] [IsScalarTower B B' K']
    [Module B V'] [Module K V']
    [IsScalarTower K K' V'] [IsScalarTower B K V']
    [IsScalarTower B B' V']

/-- For nested projective lattices, the induced map to the subquotient of
their spanned images is a base change over the extended integral ring,
with no flatness assumption. -/
theorem _root_.IsBaseChange.toSpanSubquotient (T : Submonoid B) [IsLocalization T K]
    [IsLocalization (Algebra.algebraMapSubmonoid B' T) K'] [FaithfulSMul B' K']
    {f : V →ₗ[K] V'} (hf : IsBaseChange K' f)
    {L L' : ProjectiveLattice B K V} (h : L' ≤ L) :
    IsBaseChange B' (toSpanSubquotient B' (f.restrictScalars B) L.toSubmodule L'.toSubmodule) := by
  have := IsScalarTower.to₁₃₄ B B' K' V'
  let eQ : (L.baseChange B' T hf).RelQuotient (L'.baseChange B' T hf) ≃ₗ[B']
      (span B' (f.restrictScalars B '' L.toSubmodule)).Subquotient
        (span B' (f.restrictScalars B '' L'.toSubmodule)) :=
    Submodule.subquotientEquivOfEq _ _ _ _
      (toSubmodule_baseChange T hf L') (toSubmodule_baseChange T hf L)
  refine IsBaseChange.of_equiv ((relQuotientBaseChangeEquiv (B' := B') T hf h).trans eQ) ?_
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearEquiv.trans_apply, relQuotientBaseChangeEquiv_tmul_mk, toSpanSubquotient_mk]
  unfold eQ
  erw [Submodule.subquotientEquivOfEq_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul _ _))

end TauCeti.ProjectiveLattice
