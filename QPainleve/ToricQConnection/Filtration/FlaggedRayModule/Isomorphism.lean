/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Linear
public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Cut
public import QPainleve.ToricQConnection.Filtration.RayModule.Isomorphism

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
  apply RayModule.isIso_iff_bijOn_intersectionStep_of_rankAtStalk_le f.val hu hy hx
  intro i I hI
  exact ((((X.flag i).flag 0).finite_projective_rankAtStalk_endpoints.2.2 _).trans
    (((Y.flag i).flag 0).finite_projective_rankAtStalk_endpoints.2.2 _).symm).le

local notation "H(" Z "," c ")" => intersectionStep (RayModule.step (underlying Z)) c

/-- An integral intertwiner lifts to a unique ordered isomorphism
precisely when it is bijective on the cut and carries the interior
stages there into the indicated target stages. -/
theorem existsUnique_iso_hom_val_eq_iff_bijOn_and_mapsTo
    (f : X.underlying ⟶ Y.underlying) (hu : ∀ i, IsPrimitive (v i))
    {c : ι → ℤ} (hx : Surjective (filtrationDiagonal X.underlying.step (c + 1)))
    (hy : Surjective (filtrationDiagonal Y.underlying.step (c + 1))) :
    (∃! e : X ≅ Y, e.hom.val = f) ↔ Set.BijOn f.linear H(X,c) H(Y,c) ∧
      ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
        Set.MapsTo (f.linear ∘ H(X,c).subtype) (X.cutStage c i j) (Y.stage i (c i) j) := by
  rw [← mem_homSpace_iff_mapsTo_cutStage f (fun i _ ↦ hu i) hx]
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
