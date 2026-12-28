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

variable {M N : Y.Modules}

open Pseudofunctor.LocallyDiscreteOpToCat

/-- Glue maps into a quasi-coherent sheaf along a covering family.
The source is arbitrary because the sieve gluing theorem only uses the target
to descend the images of sections. -/
theorem existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology [N.IsQuasicoherent]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N)
    (h : MapsAgreeOnOverlaps f b) :
    ∃! c : M ⟶ N, ∀ j, (pullback (f j)).map c = b j := by
  let g : (modulesPseudofunctor.toDescentData f).obj M ⟶
      (modulesPseudofunctor.toDescentData f).obj N :=
    Pseudofunctor.DescentData.homMkOfIsPullback b
      (fun i j ↦ IsPullback.of_hasPullback (f i) (f j)) fun i j ↦ by
        rw [modulesPseudofunctor_toDescentData_obj_hom,
          modulesPseudofunctor_toDescentData_obj_hom]
        exact h i j
  have agree (i j : J) (Z : Over Y) (a : Z ⟶ Over.mk (f i)) (c : Z ⟶ Over.mk (f j)) :
      modulesPullHom (b i) a.left Z.hom Z.hom (Over.w a) (Over.w a) =
        modulesPullHom (b j) c.left Z.hom Z.hom (Over.w c) (Over.w c) := by
    have hu := Pseudofunctor.DescentData.pullHom_hom_eq_pullHom_hom g Z.hom a.left c.left
      (Over.w a) (Over.w c)
    rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
    have hg (j : J) : g.hom j = b j :=
      Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ j
    rw [hg, hg] at hu
    exact hu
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
      refine (agree _ (i Z c hc) Z' _ (l ≫ a Z c hc)).trans ?_
      rw [modulesPullHom_eq_pullHom]
      unfold m
      rw [modulesPullHom_eq_pullHom]
      exact (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
        (f₁ := f (i Z c hc)) (f₂ := f (i Z c hc)) _ (a Z c hc).left Z.hom Z.hom l.left
        Z'.hom Z'.hom (Over.w _) (Over.w _) (Over.w l) (Over.w l)).symm)
  have hg' (j : J) : (pullback (f j)).map g = b j := by
    refine (hg (π j) (Sieve.ofArrows_mk _ _ j)).trans ?_
    refine (agree _ j (Over.mk (f j)) _ (𝟙 _)).trans ?_
    rw [modulesPullHom_eq_pullHom]
    exact pullHom_id (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
      (f₁ := f j) (f₂ := f j) (b j)
  exact ⟨g, hg', fun g' hg'' ↦ Hom.ext_of_fpqc _ _ f hf fun i ↦ (hg'' i).trans (hg' i).symm⟩

end AlgebraicGeometry.Scheme.Modules
