/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Linear
public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Cut
public import QPainleve.ToricQConnection.Filtration.RayModule.Isomorphism
import QPainleve.Algebra.Module.Filtration.Diagonal.Isomorphism

/-! # One cut detects isomorphisms of ordered ray modules -/

public section

open CategoryTheory Module Submodule TauCeti Function

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    {r : ι → ℕ} {a : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {X Y : FlaggedRayModule.{u, w} o h q v a d}

/-- For ordered objects the prescribed multiplicities already fix
the grade ranks. One simultaneous bijection detects invertibility,
with no separate conditions on the inverse or on intermediate stages. -/
theorem isIso_iff_bijOn_intersectionStep (f : X ⟶ Y)
    (hu : ∀ i, IsPrimitive (v i)) {c : ι → ℤ}
    (hx : Surjective (filtrationDiagonal X.underlying.step c))
    (hy : Surjective (filtrationDiagonal Y.underlying.step (c + 1))) :
    IsIso f ↔ Set.BijOn f.val.linear (intersectionStep X.underlying.step c)
      (intersectionStep Y.underlying.step c) := by
  rw [← isIso_iff_of_reflects_iso f forget, forget_map]
  apply RayModule.isIso_iff_bijOn_intersectionStep_of_rankAtStalk_eq f.val hu hy hx
  intro i I hI
  exact (((X.flag i).flag 0).finite_projective_rankAtStalk_endpoints.2.2 _).trans
    (((Y.flag i).flag 0).finite_projective_rankAtStalk_endpoints.2.2 _).symm

local notation "H(" Z "," c ")" => intersectionStep (RayModule.step (underlying Z)) c

/-- Test the forward flag conditions entirely inside one simultaneous
cut. The target needs no lifting hypothesis. Only rows with interior
stages need be primitive. -/
theorem mem_homSpace_iff_mapsTo_intersectionStep
    (f : X.underlying ⟶ Y.underlying) (hu : ∀ i, 1 < r i → IsPrimitive (v i))
    {c : ι → ℤ} (hx : Surjective (filtrationDiagonal X.underlying.step (c + 1))) :
    f ∈ X.homSpace Y ↔ ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
      Set.MapsTo (f.linear ∘ H(X,c).subtype) (X.cutStage c i j) (Y.stage i (c i) j) := by
  rw [mem_homSpace_iff_mapsTo hu f (fun i _ ↦ c i)]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hX := ((X.flag i).flag (c i)).mem_Icc j
  have hY := ((Y.flag i).flag (c i)).mem_Icc j
  have he := X.intersectionStep_sup_stage hx i 0
  rw [((X.flag i).flag (c i)).first, sup_comm] at he
  rw [← Set.mapsTo_image_iff, ← Submodule.map_coe, map_subtype_cutStage]
  change X.stage i (c i) j ≤ (Y.stage i (c i) j).comap f.linear ↔
    H(X,c) ⊓ X.stage i (c i) j ≤ (Y.stage i (c i) j).comap f.linear
  refine ⟨fun h ↦ inf_le_right.trans h, fun h ↦ ?_⟩
  have hl : X.underlying.step i (c i + 1) ≤ (Y.stage i (c i) j).comap f.linear :=
    (show _ ≤ (Y.underlying.step i (c i + 1)).comap f.linear from
      f.mapsTo i _).trans (comap_mono hY.1)
  have := sup_le hl h
  rwa [← sup_inf_assoc_of_le _ hX.1, he, inf_eq_right.mpr hX.2] at this

/-- An integral intertwiner lifts to a unique ordered isomorphism
precisely when it is bijective on the cut and carries the interior
stages there into the indicated target stages. -/
theorem existsUnique_iso_iff_bijOn_and_mapsTo
    (f : X.underlying ⟶ Y.underlying) (hu : ∀ i, IsPrimitive (v i))
    {c : ι → ℤ} (hx : Surjective (filtrationDiagonal X.underlying.step (c + 1)))
    (hy : Surjective (filtrationDiagonal Y.underlying.step (c + 1))) :
    (∃! e : X ≅ Y, e.hom.val = f) ↔ Set.BijOn f.linear H(X,c) H(Y,c) ∧
      ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
        Set.MapsTo (f.linear ∘ H(X,c).subtype) (X.cutStage c i j) (Y.stage i (c i) j) := by
  rw [← mem_homSpace_iff_mapsTo_intersectionStep f (fun i _ ↦ hu i) hx]
  have hl : Surjective (filtrationDiagonal X.underlying.step c) := by
    rw [filtrationDiagonal_def] at hx ⊢
    exact Subquotient.surjective_pi_mkQ_of_le _ _
      (fun i ↦ X.underlying.antitone i (Int.le_add_one le_rfl)) hx
  constructor
  · rintro ⟨e, rfl, _⟩
    exact ⟨(isIso_iff_bijOn_intersectionStep e.hom hu hl hy).mp inferInstance, e.hom.property⟩
  · rintro ⟨hb, hf⟩
    let g : X ⟶ Y := ⟨f, hf⟩
    have := (isIso_iff_bijOn_intersectionStep g hu hl hy).mpr hb
    exact ⟨asIso g, rfl, fun e he ↦ Iso.ext (hom_ext he)⟩

end QPainleve.IntegralTorus.FlaggedRayModule
