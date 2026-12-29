/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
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

/-- Change the chosen representatives of the source and target of a
compatible family. -/
theorem MapsAgreeOnOverlaps.changeObjects {g : ∀ i, T i ⟶ Y}
    {M N M' N' : Y.Modules} {a : ∀ i, (pullback (g i)).obj M ⟶ (pullback (g i)).obj N}
    (h : MapsAgreeOnOverlaps g a) (hM : M = M') (hN : N = N')
    (b : ∀ i, (pullback (g i)).obj M' ⟶ (pullback (g i)).obj N')
    (hb : ∀ i, a i ≫ (pullback (g i)).map (eqToHom hN) =
      (pullback (g i)).map (eqToHom hM) ≫ b i) :
    MapsAgreeOnOverlaps g b := by
  subst M' N'
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hb
  exact (funext hb : a = b) ▸ h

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
  have hb := ((Pseudofunctor.DescentData.subtypeCompatibleHomEquiv
    modulesPseudofunctor f).symm g).property
  let π : ∀ i, Over.mk (f i) ⟶ Over.mk (𝟙 Y) := fun i ↦ Over.homMk (f i) (by simp)
  have hR : Sieve.ofArrows _ π ∈ (Scheme.fpqcTopology.over Y) (Over.mk (𝟙 Y)) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hf
  obtain ⟨c, hc, _⟩ := existsUnique_pullback_map_eq_of_mem_fpqcTopology (M := M) (N := N) hR
    hb.familyOfElements.sieveExtend (fun _ _ l g hg ↦
      hb.familyOfElements_compatible.sieveExtend.to_sieveCompatible g l hg)
  have hc' (j : J) : (pullback (f j)).map c = b j := by
    refine (hc (π j) (Sieve.ofArrows_mk _ _ j)).trans ?_
    rw [Presieve.extend_agrees hb.familyOfElements_compatible (Presieve.ofArrows.mk j),
      hb.familyOfElements_ofArrows_mk]
    exact Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ j
  exact ⟨c, hc', fun c' hc'' ↦ Hom.ext_of_fpqc _ _ f hf fun i ↦ (hc'' i).trans (hc' i).symm⟩

end AlgebraicGeometry.Scheme.Modules
