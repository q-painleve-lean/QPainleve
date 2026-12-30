/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Presentation
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Proper

/-! # The open subfunctor of normalized graph presentations -/

public section

open CategoryTheory DerivedCategory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (n : ℤ) (V : InvertibleSheaf X)

/-- The graph locus represents the condition that the derived pullback
admit a normalized presentation. The test scheme need not be Noetherian,
and it suffices that either the family or the change of base be flat. -/
theorem exists_normalizedDerivedGraph_iff_existsUnique_lift_derivedGraphLineLocus
    (g : T ⟶ S) [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (Limits.pullback g f).Modules] {K : DerivedCategory X.Modules}
    (h : Flat f ∨ Flat g) (hK : isPerfect X K) :
    (∃ (a : Over.mk g ⟶ Over.mk f) (L : InvertibleSheaf T),
      Nonempty ((Limits.pullback.snd g f).derivedPullback.obj K ≅
        (singleFunctor (Limits.pullback g f).Modules n).obj
          ((pushforward (graphSection a)).obj
            (L.obj ⊗ ((InvertibleSheaf.pullback a.left).obj V).dual.obj)))) ↔
    ∃! l : T ⟶ (f.derivedGraphLineLocus n (Core.mk K)).toScheme,
      l ≫ (f.derivedGraphLineLocus n (Core.mk K)).ι = g := by
  let := HasDerivedCategory.standard S.Modules
  let := HasDerivedCategory.standard T.Modules
  refine (singleCore_graphLineProperty_iff_exists_normalized f n V g
    ((Limits.pullback.snd g f).derivedPullback.obj K)).symm.trans ?_
  have H := (IsPullback.of_hasPullback g f).flip
  change (Limits.pullback.fst g f).graphLineProperty.singleCore n
    (Core.mk ((Limits.pullback.snd g f).derivedPullback.obj K)) ↔ _
  rw [← derivedGraphLineLocus_eq_top_iff,
    H.derivedGraphLineLocus_derivedPullback_of_isProper n h hK,
    Scheme.Hom.preimage_eq_top_iff_range_subset, ← Scheme.Opens.range_ι]
  constructor
  · intro h
    exact ⟨IsOpenImmersion.lift _ g h, IsOpenImmersion.lift_fac _ g h,
      IsOpenImmersion.lift_uniq _ g h⟩
  · rintro ⟨l, hl, -⟩ _ ⟨t, rfl⟩
    exact ⟨l t, by rw [← Scheme.Hom.comp_apply, hl]⟩

end AlgebraicGeometry.Scheme.Hom
