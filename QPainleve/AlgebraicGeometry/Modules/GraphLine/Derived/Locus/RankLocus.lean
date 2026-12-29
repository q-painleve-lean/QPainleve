/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.SingleFunctor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Openness

/-! # Clopen graph neighbourhoods for a locally free direct image -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S) (n : ℤ)
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    (hF : isFiniteLocallyFree S ((pushforward f).obj M))
    {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

include hM in
/-- The clopen rank-one locus computes the graph open on any base change.
Only the new total space needs a chosen derived category. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_rankLocus
    [HasDerivedCategory.{w'} Y.Modules] (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      g ⁻¹ᵁ (FiniteLocallyFreeSheaf.rankLocus ⟨_, hF⟩ 1).toOpens := by
  apply eq_of_forall_le_iff
  intro V
  rw [le_derivedGraphLineLocus_singleFunctor_pullback_iff,
    f.graphLineProperty_pullback_iff_range_subset M hM hF
      ((isPullback_morphismRestrict q V).flip.paste_horiz H),
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
    Set.image_subset_iff]
  rfl

include hM in
/-- For affine support and a bundle direct image, the largest graph
neighbourhood is the clopen rank-one locus. -/
theorem derivedGraphLineLocus_singleFunctor_eq_rankLocus [HasDerivedCategory.{w} X.Modules] :
    f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) =
      (FiniteLocallyFreeSheaf.rankLocus ⟨_, hF⟩ 1).toOpens := by
  have h := f.derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_rankLocus n M hM hF
    (IsPullback.id_horiz f)
  exact (f.derivedGraphLineLocus_congr n _
    ((singleFunctor _ n).mapIso ((pullbackId X).app M).symm)).trans h

include hM hF in
/-- Arbitrary base change preserves this open, without any finiteness
assumption on the support morphism beyond affineness. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_of_isFiniteLocallyFree
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  rw [derivedGraphLineLocus_singleFunctor_eq_rankLocus f n M hM hF,
    f.derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_rankLocus n M hM hF H]

end AlgebraicGeometry.Scheme.Hom
