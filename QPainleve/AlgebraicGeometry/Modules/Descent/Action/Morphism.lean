/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Overlap
public import QPainleve.CategoryTheory.Monoidal.Mod.Linearity
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-!
# Gluing equivariant morphisms with quasicoherent targets

Epimorphic scalar maps suffice to detect linearity after base change.
The overlap equation is only needed for the forward underlying morphisms.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

variable {A : Y.Modules} [MonObj A] {W Z : Mod Y.Modules A}

variable {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)] [∀ j, Epi (a j)]

local notation "R[" j "]" => Functor.mapMod (pullback (f j)) A ⋙ Mod.comap (a j)

include hf

/-- No quasicoherence hypotheses are needed to detect linearity of an
already given map. The lifted maps on the cover are automatically unique. -/
theorem isModHom_iff_exists_local (b : W.X ⟶ Z.X) :
    IsModHom A b ↔ ∀ j, ∃ g : (R[j]).obj W ⟶ (R[j]).obj Z,
      (pullback (f j)).map b = g.hom := by
  constructor
  · intro h j
    exact ⟨(R[j]).map (Mod.Hom.mk' b h.smul_hom), rfl⟩
  · intro h
    refine ⟨Scheme.Modules.Hom.ext_of_fpqc _ _ f hf fun j ↦ ?_⟩
    obtain ⟨g, hg⟩ := h j
    exact (pullback (f j)).map_smul_hom_of_comap (a j) g b hg

variable [Z.X.IsQuasicoherent]

/-- Equivariant maps glue even if the local coefficient algebras only map
epimorphically to the pullback algebra. -/
theorem existsUnique_modHom_of_cover
    (g : ∀ j, (R[j]).obj W ⟶ (R[j]).obj Z)
    (hg : MapsAgreeOnOverlaps f (M := W.X) (N := Z.X) (fun j ↦ (g j).hom)) :
    ∃! b : W ⟶ Z, ∀ j, (R[j]).map b = g j := by
  obtain ⟨b, hb, _⟩ :=
    existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology f hf _ hg
  have h := (isModHom_iff_exists_local f hf a (W := W) (Z := Z) b).mpr fun j ↦ ⟨g j, hb j⟩
  refine ⟨Mod.Hom.mk' b h.smul_hom, fun j ↦ Mod.hom_ext _ _ (hb j), fun d hd ↦ ?_⟩
  exact Mod.hom_ext _ _ (Scheme.Modules.Hom.ext_of_fpqc _ _ f hf fun j ↦
    (congrArg Mod.Hom.hom (hd j)).trans (hb j).symm)

/-- Local isomorphisms glue from the overlap equation for their forward maps alone. -/
theorem existsUnique_modIso_of_cover
    (g : ∀ j, (R[j]).obj W ≅ (R[j]).obj Z)
    (hg : MapsAgreeOnOverlaps f (M := W.X) (N := Z.X) (fun j ↦ (g j).hom.hom)) :
    ∃! b : W ≅ Z, ∀ j, (R[j]).mapIso b = g j := by
  obtain ⟨b, hb, hu⟩ :=
    existsUnique_modHom_of_cover f hf a (W := W) (Z := Z) (fun j ↦ (g j).hom) hg
  have : IsIso b.hom := Scheme.Modules.Hom.isIso_of_fpqc _ f hf fun j ↦ by
    change IsIso ((R[j]).map b).hom
    rw [hb]
    exact (Mod.forget (B j)).map_isIso (g j).hom
  have : IsIso ((Mod.forget A).map b) := this
  have : IsIso b := isIso_of_reflects_iso b (Mod.forget A)
  refine ⟨asIso b,
    fun j ↦ Iso.ext (hb j), fun e he ↦ ?_⟩
  exact Iso.ext (hu e.hom fun j ↦ congrArg Iso.hom (he j))

end AlgebraicGeometry.Scheme.Modules
