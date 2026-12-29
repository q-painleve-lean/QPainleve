/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
public import QPainleve.AlgebraicGeometry.Sites.Fpqc.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Sites.IsSheafFor

/-! # Gluing closed sections from local graph presentations -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} (M : X.Modules)

private theorem exists_section_of_refinement {Y T Z W : Scheme.{u}}
    {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    (s : SplitEpi q) [IsClosedImmersion s.section_] (L : InvertibleSheaf T)
    (e : (pullback p).obj M ≅ (pushforward s.section_).obj L.obj)
    {r : W ⟶ X} {v : W ⟶ Z} {k : Z ⟶ S} (K : IsPullback r v f k)
    (a : Z ⟶ T) (ha : a ≫ g = k) :
    ∃ t : SplitEpi v, IsClosedImmersion t.section_ ∧ t.section_ ≫ r = a ≫ s.section_ ≫ p ∧
      Nonempty ((pullback r).obj M ≅
        (pushforward t.section_).obj ((InvertibleSheaf.pullback a).obj L).obj) := by
  subst k
  let l := H.lift r (v ≫ a) (by rw [K.w, Category.assoc])
  have hl : l ≫ p = r := H.lift_fst _ _ _
  have K' : IsPullback l v q a := K.of_right' H
  refine ⟨K'.baseChangeSection s, MorphismProperty.of_isPullback
    (K'.isPullback_baseChangeSection s).flip inferInstance, ?_, ?_⟩
  · rw [← hl, ← Category.assoc, K'.baseChangeSection_fst, Category.assoc]
  · exact ⟨(pullbackCongr hl.symm).app M ≪≫ (pullbackComp l p).symm.app M ≪≫
      (pullback l).mapIso e ≪≫ (K'.isPullback_baseChangeSection s).flip.pushforwardLineIso.app L⟩

variable {I : Type*} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S)

include H hg

/-- If a module has presentations on closed sections fpqc locally, the sections
glue uniquely. Compatibility on overlaps follows from the presentations.
No finiteness hypothesis on the ambient module is needed for this step. -/
theorem existsUnique_section_of_local_iso_pushforward_line
    (s : ∀ i, SplitEpi (q i)) (hs : ∀ i, IsClosedImmersion (s i).section_)
    (L : ∀ i, InvertibleSheaf (T i))
    (e : ∀ i, (pullback (p i)).obj M ≅ (pushforward (s i).section_).obj (L i).obj) :
    ∃! t : SplitEpi f, IsClosedImmersion t.section_ ∧
      ∀ i, (H i).baseChangeSection t = s i := by
  have sheaf (V : Scheme.{u}) : Presieve.IsSheaf Scheme.fpqcTopology (yoneda.obj V) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨t, ht⟩ := (sheaf X).exists_ofArrows_comp_eq g hg
    (fun i ↦ (s i).section_ ≫ p i) (by
      intro i j Z a b h
      have K := IsPullback.of_hasPullback f (b ≫ g j)
      obtain ⟨u, _, hu, ⟨eu⟩⟩ :=
        exists_section_of_refinement M (H i) (s i) (L i) (e i) K a h
      obtain ⟨v, _, hv, ⟨ev⟩⟩ :=
        exists_section_of_refinement M (H j) (s j) (L j) (e j) K b rfl
      have huv := eq_of_iso_pushforward_line u v ((InvertibleSheaf.pullback a).obj (L i))
        (eu.symm ≪≫ ev)
      rw [← hu, ← hv, huv])
  have ht' : t ≫ f = 𝟙 S := (sheaf S).hom_ext_ofArrows g hg fun i ↦ by
    rw [← Category.assoc, ht, Category.assoc, (H i).w, ← Category.assoc, (s i).id,
      Category.id_comp, Category.comp_id]
  let w : SplitEpi f := ⟨t, ht'⟩
  have hw (i : I) : (H i).baseChangeSection w = s i :=
    ((H i).eq_baseChangeSection_iff w _).mpr (ht i).symm |>.symm
  have hp : Sieve.ofArrows Y p ∈ Scheme.fpqcTopology X := by
    rw [Sieve.ofArrows_eq_pullback_of_isPullback g H]
    exact Scheme.fpqcTopology.pullback_stable f hg
  refine ⟨w, ⟨?_, hw⟩, ?_⟩
  · have := IsFpqcCover.descendsAlong (@IsClosedImmersion.{u})
    apply (MorphismProperty.iff_of_mem_fpqcTopology (P := @IsClosedImmersion)
      w.section_ (fun i ↦ ((H i).isPullback_baseChangeSection w).flip) hp).mpr
    intro i
    rw [hw]
    exact hs i
  · rintro z ⟨-, hz⟩
    refine SplitEpi.ext ((sheaf X).hom_ext_ofArrows g hg fun i ↦ ?_)
    rw [← (H i).baseChangeSection_fst z, hz, ← (H i).baseChangeSection_fst w, hw]

end AlgebraicGeometry.Scheme.Hom
