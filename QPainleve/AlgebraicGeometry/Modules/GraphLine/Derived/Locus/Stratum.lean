/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.SingleFunctor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Stratum

/-! # Pullback of an open graph stratum -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S) (n : ℤ)
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]
    {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

/-- On a test scheme the comparison open is the inverse image of the
open graph stratum. Only the test scheme's total space needs a derived category. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_opensRange
    [HasDerivedCategory.{w'} Y.Modules] [IsOpenImmersion (f.graphLineStratum M hM).arrow]
    (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      g ⁻¹ᵁ (f.graphLineStratum M hM).arrow.opensRange := by
  refine q.derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_of_range f n ⟨M⟩ _ ?_ H
  intro Z W a b i E
  rw [← f.graphLineStratum_factors_iff M hM E]
  simpa only [Subobject.mk_arrow] using!
    IsOpenImmersion.mk_factors_iff (f.graphLineStratum M hM).arrow i

variable [HasDerivedCategory.{w} X.Modules]

/-- An open graph stratum gives base change for the graph locus in any
choice of derived categories on the two total spaces. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_of_isOpenImmersion_graphLineStratum
    [HasDerivedCategory.{w'} Y.Modules] [IsOpenImmersion (f.graphLineStratum M hM).arrow]
    (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  have h := f.derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_opensRange n M hM
    (IsPullback.id_horiz f)
  have he : f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ⟨M⟩) =
      (f.graphLineStratum M hM).arrow.opensRange :=
    (f.derivedGraphLineLocus_congr n _
      ((singleFunctor _ n).mapIso ((pullbackId X).app M).symm)).trans h
  rw [he, f.derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_opensRange n M hM H]

end AlgebraicGeometry.Scheme.Hom
