/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.FlatBaseChange
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Point

/-! # Testing the graph locus over a single point -/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w v'

namespace CategoryTheory.IsPullback

/-- One may test a base point after any extension of its residue field.
More generally, any test scheme with one point is allowed when one map
to the base is flat. No perfection of the direct image away from the
point is needed. -/
theorem mem_derivedGraphLineLocus_iff_exists_section_of_subsingleton
    {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [Subsingleton T]
    (H : IsPullback p q f g) (n : ℤ) {K : DerivedCategory X.Modules}
    (h : Flat f ∨ Flat g) (hK : isPerfect X K)
    (hf : IsClosedMap ((cohomologySupport K).domRestrict f)) (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (∃ U : S.Opens, g t ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) ∧
      ∃ a : SplitEpi q, Nonempty (p.derivedPullback.obj K ≅
        (singleFunctor Y.Modules n).obj ((pushforward a.section_).obj (𝟙_ T.Modules))) := by
  let := HasDerivedCategory.standard T.Modules
  rw [← q.singleCore_graphLineProperty_iff_exists_section_of_subsingleton n
    (Core.mk (p.derivedPullback.obj K)), ← Scheme.Hom.derivedGraphLineLocus_eq_top_iff,
    H.mem_derivedGraphLineLocus_iff_of_flat n h hK hf t, and_comm]
  exact and_congr_right fun _ ↦
    ⟨fun ht ↦ top_unique fun r _ ↦ (Subsingleton.elim t r) ▸ ht, fun he ↦ by rw [he]; trivial⟩

end CategoryTheory.IsPullback
