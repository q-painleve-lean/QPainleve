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

/-- Strictness at one integral step gives strictness at every ordered
position in the grade below it. Surjectivity elsewhere is unnecessary. -/
theorem map_stage_eq_of_map_step_eq (f : X ⟶ Y) {i : ι} {n : ℤ}
    (hstep : (X.underlying.step i n).map f.val.linear = Y.underlying.step i n)
    (j : Fin (r i + 1)) :
    (X.stage i n j).map f.val.linear = Y.stage i n j := by
  have ht := ((X.flag i).flag n).span_image_eq_and_isBaseChange
    (f := f.val.linear) ((Y.flag i).flag n)
  simp only [span_image, span_eq] at ht
  exact (ht hstep fun l ↦ map_le_iff_le_comap.mpr
    ((mem_homSpace_iff _).mp f.property i n l)).1 j

instance : (U).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.val := hf
    have he := ((RayModule.isIso_iff _).mp this).2
    have hg : inv f.val ∈ Y.homSpace X := by
      rw [mem_homSpace_iff]
      intro i n j
      apply map_le_iff_le_comap.mp
      rw [← map_stage_eq_of_map_step_eq f (he i n) j, ← Submodule.map_comp,
        ← RayModule.comp_linear, IsIso.hom_inv_id, RayModule.id_linear, Submodule.map_id]
    exact ⟨⟨inv f.val, hg⟩, hom_ext (IsIso.hom_inv_id f.val), hom_ext (IsIso.inv_hom_id f.val)⟩

/-- A filtered isomorphism lifts uniquely to the ordered objects exactly
when its forward map belongs to the morphism space. -/
theorem existsUnique_iso_iff (e : X.underlying ≅ Y.underlying) :
    (∃! φ : X ≅ Y, (U).mapIso φ = e) ↔ e.hom ∈ X.homSpace Y := by
  constructor
  · rintro ⟨φ, rfl, -⟩
    exact φ.hom.property
  · intro he
    let f : X ⟶ Y := ⟨e.hom, he⟩
    have : IsIso ((U).map f) := inferInstanceAs (IsIso e.hom)
    have := isIso_of_reflects_iso f (U)
    refine ⟨asIso f, Iso.ext rfl, fun φ hφ ↦ (U).mapIso_injective ?_⟩
    exact hφ.trans (Iso.ext rfl)

/-- A filtered isomorphism lifts uniquely to the ordered objects exactly
when its forward map preserves the flag at the chosen degrees. -/
theorem existsUnique_iso_iff_mapsTo (hv : ∀ i, IsPrimitive (v i))
    (e : X.underlying ≅ Y.underlying) (k : ∀ i, Fin (r i + 1) → ℤ) :
    (∃! φ : X ≅ Y, (U).mapIso φ = e) ↔ ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
      Set.MapsTo e.hom.linear (X.stage i (k i j) j) (Y.stage i (k i j) j) :=
  (existsUnique_iso_iff e).trans (mem_homSpace_iff_mapsTo hv _ k)

end FlaggedRayModule

end QPainleve.IntegralTorus
