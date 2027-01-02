/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Strict

/-!
# Strictness and isomorphisms of ordered ray modules

A map carrying an integral step onto its target carries each stage over
that step onto its target as well. In particular, an isomorphism of the
integral filtrations lifts as soon as the forward map preserves the
ordered flags. The inverse needs no separate test.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]

namespace FlaggedRayModule

variable {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

local notation "U" => forget (o := o) (h := h) (q := q) (v := v) (t := t) (d := d)

@[no_expose] instance : Preadditive (FlaggedRayModule.{u, w} o h q v t d) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.homSpace Y))
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.val g.val h.val)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.val g.val h.val)

@[simp] theorem zero_val : (0 : X ⟶ Y).val = 0 := (rfl)

@[simp] theorem add_val (f g : X ⟶ Y) : (f + g).val = f.val + g.val := (rfl)

@[simp] theorem neg_val (f : X ⟶ Y) : (-f).val = -f.val := (rfl)

@[simp] theorem sub_val (f g : X ⟶ Y) : (f - g).val = f.val - g.val := (rfl)

@[no_expose] instance : Linear R (FlaggedRayModule.{u, w} o h q v t d) where
  homModule X Y := inferInstanceAs (Module R (X.homSpace Y))
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.val g.val)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.val r g.val)

@[simp] theorem smul_val (r : R) (f : X ⟶ Y) : (r • f).val = r • f.val := (rfl)

instance : (U).Additive where
  map_add := add_val _ _

instance : (U).Linear R where
  map_smul _ _ := smul_val _ _

/-- Strictness at one integral step turns forward preservation of a single
stage into equality at that stage. Neither preservation of other stages nor
surjectivity elsewhere is needed. -/
theorem map_stage_eq_of_map_step_eq (f : X.underlying ⟶ Y.underlying) {i : ι} {n : ℤ}
    (hstep : (X.underlying.step i n).map f.linear = Y.underlying.step i n)
    {j : Fin (r i + 1)} (hj : Set.MapsTo f.linear (X.stage i n j) (Y.stage i n j)) :
    (X.stage i n j).map f.linear = Y.stage i n j := by
  have hX := (X.flag i).flag n
  have hY := (Y.flag i).flag n
  rw [← hX.last, ← hY.last] at hstep
  have ht := hX.span_image_eq_and_isBaseChange_of_sum_le (f := f.linear) hY
    (hY.monotone (Fin.le_last j)) (by simpa only [span_image, span_eq] using hstep)
    (by simpa only [span_image, span_eq] using map_le_iff_le_comap.mpr hj) le_rfl
  simpa only [span_image, span_eq] using ht.1

instance : (U).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.val := hf
    have he := ((RayModule.isIso_iff _).mp this).2
    have hg : inv f.val ∈ Y.homSpace X := by
      rw [mem_homSpace_iff]
      intro i n j
      apply map_le_iff_le_comap.mp
      rw [← map_stage_eq_of_map_step_eq f.val (he i n) ((mem_homSpace_iff _).mp f.property i n j),
        ← Submodule.map_comp, ← RayModule.comp_linear, IsIso.hom_inv_id,
        RayModule.id_linear, Submodule.map_id]
    exact ⟨⟨inv f.val, hg⟩, hom_ext (IsIso.hom_inv_id f.val), hom_ext (IsIso.inv_hom_id f.val)⟩

/-- A filtered isomorphism lifts uniquely to the ordered objects exactly
when its forward map belongs to the morphism space. -/
theorem existsUnique_iso_iff (e : X.underlying ≅ Y.underlying) :
    (∃! φ : X ≅ Y, (U).mapIso φ = e) ↔ e.hom ∈ X.homSpace Y := by
  refine ((U).mapIso_injective.existsUnique_iff_exists (b := e)).trans ?_
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.hom.property, fun he ↦ ?_⟩
  let f : X ⟶ Y := ⟨e.hom, he⟩
  have : IsIso ((U).map f) := inferInstanceAs (IsIso e.hom)
  have := isIso_of_reflects_iso f (U)
  exact ⟨asIso f, Iso.ext rfl⟩

end FlaggedRayModule

end QPainleve.IntegralTorus
