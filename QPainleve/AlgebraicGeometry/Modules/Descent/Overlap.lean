/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-!
# Agreement of sheaf maps on fpqc overlaps
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y)

/-- Agreement of maps between the restrictions of two sheaves on pairwise overlaps. -/
abbrev MapsAgreeOnOverlaps {M N : Y.Modules}
    (b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N) : Prop :=
  ∀ i j, (pullback (pullback.fst (f i) (f j))).map (b i) ≫
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
    (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
      (pullback (pullback.snd (f i) (f j))).map (b j)

/-- Restrictions of a single map agree on every overlap. -/
theorem mapsAgreeOnOverlaps_map {M N : Y.Modules} (b : M ⟶ N) :
    MapsAgreeOnOverlaps f (fun j ↦ (pullback (f j)).map b) :=
  fun i j ↦ (pullbackCompIsoOfCommSq
    (IsPullback.of_hasPullback (f i) (f j)).toCommSq).hom.naturality b

variable {M N : Y.Modules} {b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N}

open Pseudofunctor.LocallyDiscreteOpToCat

private theorem mapsAgreeOnOverlaps_pair (h : MapsAgreeOnOverlaps f b) (i j : J) :
    let p := pullback.fst (f i) (f j)
    let r := pullback.snd (f i) (f j)
    modulesPullHom (b i) p _ _ rfl rfl = modulesPullHom (b j) r _ _
      pullback.condition.symm pullback.condition.symm := by
  intro p r
  have he : r ≫ f j = p ≫ f i := pullback.condition.symm
  have hu := h i j
  rw [pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoOfCommSq_hom_app] at hu
  rw [modulesPullHom_eq_iff, modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
  have hw := congrArg (· ≫ (pullbackComp r (f j)).hom.app N ≫ (pullbackCongr he).hom.app N) hu
  simpa [p, r, pullbackCongr] using hw

private theorem restrict_comp {Z L : Scheme.{u}} {j : J}
    (p : L ⟶ T j) (q : L ⟶ Y) (hp : p ≫ f j = q) (l : Z ⟶ L) (a : Z ⟶ T j)
    (w : Z ⟶ Y) (ha : a ≫ f j = w) (hl : l ≫ q = w) (e : l ≫ p = a) :
    modulesPullHom (modulesPullHom (b j) p q q hp hp) l w w hl hl =
      modulesPullHom (b j) a w w ha ha := by
  subst a
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  exact pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
    (f₁ := f j) (f₂ := f j) (b j) p q q l w w hp hp hl hl

private theorem mapsAgreeOnOverlaps_restrict (h : MapsAgreeOnOverlaps f b) (i j : J)
    (Z : Over Y) (a : Z ⟶ Over.mk (f i)) (c : Z ⟶ Over.mk (f j)) :
    modulesPullHom (b i) a.left Z.hom Z.hom (Over.w a) (Over.w a) =
      modulesPullHom (b j) c.left Z.hom Z.hom (Over.w c) (Over.w c) := by
  let p := pullback.fst (f i) (f j)
  let r := pullback.snd (f i) (f j)
  have he : r ≫ f j = p ≫ f i := pullback.condition.symm
  have hh := mapsAgreeOnOverlaps_pair f h i j
  change modulesPullHom (b i) p _ _ rfl rfl = modulesPullHom (b j) r _ _ he he at hh
  have ha : a.left ≫ f i = Z.hom := Over.w a
  have hc : c.left ≫ f j = Z.hom := Over.w c
  let l := pullback.lift a.left c.left (ha.trans hc.symm)
  have hl : l ≫ p ≫ f i = Z.hom := by
    rw [← Category.assoc]
    dsimp only [l, p]
    rw [pullback.lift_fst]
    exact ha
  refine (restrict_comp f (b := b) p _ rfl l a.left _ ha hl (pullback.lift_fst _ _ _)).symm.trans ?_
  rw [hh]
  exact restrict_comp f (b := b) r _ he l c.left _ hc hl (pullback.lift_snd _ _ _)

/-- Glue maps into a quasi-coherent sheaf along a covering family.
The source is arbitrary because the sieve gluing theorem only uses the target
to descend the images of sections. -/
theorem existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology [N.IsQuasicoherent]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N)
    (h : MapsAgreeOnOverlaps f b) :
    ∃! c : M ⟶ N, ∀ j, (pullback (f j)).map c = b j := by
  let π : ∀ i, Over.mk (f i) ⟶ Over.mk (𝟙 Y) := fun i ↦ Over.homMk (f i) (by simp)
  have hR : Sieve.ofArrows _ π ∈ (Scheme.fpqcTopology.over Y) (Over.mk (𝟙 Y)) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hf
  have hfac (Z : Over Y) (g : Z ⟶ Over.mk (𝟙 Y)) (hg : Sieve.ofArrows _ π g) :
      ∃ i, ∃ a : Z ⟶ Over.mk (f i), g = a ≫ π i := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  choose i a _ using hfac
  let m (Z : Over Y) (g : Z ⟶ Over.mk (𝟙 Y)) (hg : Sieve.ofArrows _ π g) :=
    modulesPullHom (b (i Z g hg)) (a Z g hg).left Z.hom Z.hom (Over.w _) (Over.w _)
  obtain ⟨g, hg, _⟩ := existsUnique_pullback_map_eq_of_mem_fpqcTopology (M := M) (N := N) hR
    m (by
      intro Z Z' l c hc
      refine (mapsAgreeOnOverlaps_restrict f h _ (i Z c hc) Z' _ (l ≫ a Z c hc)).trans ?_
      rw [← modulesPullHom_eq_pullHom]
      exact (restrict_comp f (b := b) (a Z c hc).left Z.hom (Over.w _) l.left _
        Z'.hom (Over.w (l ≫ a Z c hc)) (Over.w l) rfl).symm)
  have hg' (j : J) : (pullback (f j)).map g = b j := by
    refine (hg (π j) (Sieve.ofArrows_mk _ _ j)).trans ?_
    refine (mapsAgreeOnOverlaps_restrict f h _ j (Over.mk (f j)) _ (𝟙 _)).trans ?_
    rw [modulesPullHom_eq_pullHom]
    exact pullHom_id (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
      (f₁ := f j) (f₂ := f j) (b j)
  exact ⟨g, hg', fun g' hg'' ↦ Hom.ext_of_fpqc _ _ f hf fun i ↦ (hg'' i).trans (hg' i).symm⟩

end AlgebraicGeometry.Scheme.Modules
