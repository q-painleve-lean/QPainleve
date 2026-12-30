/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Point
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation

/-! # Geometric point sheaves detect derived graph lines -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory DerivedCategory
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) [Flat f] (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)

include hK

/-- Recognition over algebraically closed fields. The point on each
geometric fibre is only required to exist. No descent data or prior
choice of a line bundle is part of the test. -/
theorem singleCore_graphLineProperty_iff_forall_isAlgClosed :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (g : Spec (.of k) ⟶ S),
        letI := HasDerivedCategory.standard (pullback f g : Scheme).Modules
        ∃ a : SplitEpi (pullback.snd f g),
          Nonempty ((pullback.fst f g).derivedPullback.obj K ≅
            (singleFunctor (pullback f g : Scheme).Modules n).obj
              ((pushforward a.section_).obj (𝟙_ (Spec (.of k)).Modules))) := by
  constructor
  · intro h
    obtain ⟨-, -, hi, hL⟩ := (f.singleCore_graphLineProperty_iff_isClosedEmbedding n K).mp h
    refine ⟨hi.isClosedMap, hL.isPerfect, ?_⟩
    intro k _ _ g
    let := HasDerivedCategory.standard (pullback f g : Scheme).Modules
    obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (.of k)))
    have H := IsPullback.of_hasPullback f g
    refine ((H.mem_derivedGraphLineLocus_iff_exists_section_of_subsingleton
      n (.inl inferInstance) hK hi.isClosedMap t).mp ?_).2
    rw [(f.derivedGraphLineLocus_eq_top_iff n _).mpr h]
    trivial
  · rintro ⟨hf, hF, hs⟩
    rw [← derivedGraphLineLocus_eq_top_iff]
    refine top_unique fun s _ ↦ ?_
    let g := S.fromSpecAlgebraicClosure s
    let := HasDerivedCategory.standard (pullback f g : Scheme).Modules
    let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
    obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (.of (AlgebraicClosure (S.residueField s)))))
    have H := IsPullback.of_hasPullback f g
    have e := H.mem_derivedGraphLineLocus_iff_exists_section_of_subsingleton n
      (.inl inferInstance) hK hf t
    rw [show g t = s from S.fromSpecAlgebraicClosure_apply s t] at e
    exact e.mpr ⟨⟨⊤, TopologicalSpace.Opens.mem_top _, isPerfect_derivedRestrict _ hF⟩, hs _ g⟩

end AlgebraicGeometry.Scheme.Hom
