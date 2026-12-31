/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Frobenius
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Scalar
public import TauCeti.CategoryTheory.Inserter.Preadditive

/-! # The submodule of regular horizontal bundle maps -/

public noncomputable section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [σ.hom.IsOver (Spec (.of R))]
    (A B : RationalDifferenceConnection σ)

local notation "F" => forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)

/-- The regular bundle maps admitting a horizontal lift. They form a
submodule over the base ring when the shift is defined over that ring. -/
def horizontalMaps : Submodule R (A.bundle.obj ⟶ B.bundle.obj) where
  carrier := Set.range ((F).map (X := A) (Y := B))
  zero_mem' := ⟨0, (F).map_zero A B⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, (F).map_add⟩
  smul_mem' := by
    rintro r _ ⟨g, rfl⟩
    exact exists_hom_eq_smul g r

/-- Membership means that a regular horizontal morphism induces the map. -/
theorem mem_horizontalMaps_iff (f : A.bundle.obj ⟶ B.bundle.obj) :
    f ∈ horizontalMaps R A B ↔ ∃ g : A ⟶ B, g.hom.hom.hom = f := Iff.rfl

/-- Horizontality can be tested on the generic fibre of the bundle map. -/
theorem mem_horizontalMaps_iff_semiconj (f : A.bundle.obj ⟶ B.bundle.obj) :
    f ∈ horizontalMaps R A B ↔
      Function.Semiconj ((genericFiber X).map (ObjectProperty.homMk f : A.bundle ⟶ B.bundle)).hom
        A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius := by
  rw [mem_horizontalMaps_iff, ← existsUnique_forgetBundle_map_eq_iff_semiconj,
    (forgetBundle σ).map_injective.existsUnique_iff_exists]
  exact exists_congr fun _ ↦
    ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).map_injective
      (X := A.bundle) (Y := B.bundle)).eq_iff

/-- The submodule identifies additively with the morphisms of connections. -/
def horizontalMapsEquiv : (A ⟶ B) ≃+ horizontalMaps R A B :=
  AddEquiv.ofBijective ((F).mapAddHom (X := A) (Y := B)).rangeRestrict
    ⟨fun _ _ h ↦ (F).map_injective (congrArg Subtype.val h),
     AddMonoidHom.rangeRestrict_surjective _⟩

@[simp]
theorem horizontalMapsEquiv_apply (g : A ⟶ B) :
    (horizontalMapsEquiv R A B g).val = g.hom.hom.hom := (rfl)

@[simp]
theorem horizontalMapsEquiv_symm_apply (f : horizontalMaps R A B) :
    ((horizontalMapsEquiv R A B).symm f).hom.hom.hom = f.val :=
  congrArg Subtype.val ((horizontalMapsEquiv R A B).apply_symm_apply f)

variable {A B} {C : RationalDifferenceConnection σ}

@[simp]
theorem id_mem_horizontalMaps : 𝟙 A.bundle.obj ∈ horizontalMaps R A A :=
  (mem_horizontalMaps_iff R A A _).mpr ⟨𝟙 A, rfl⟩

/-- Horizontal bundle maps are closed under composition. -/
theorem comp_mem_horizontalMaps {f : A.bundle.obj ⟶ B.bundle.obj}
    {g : B.bundle.obj ⟶ C.bundle.obj} (hf : f ∈ horizontalMaps R A B)
    (hg : g ∈ horizontalMaps R B C) : f ≫ g ∈ horizontalMaps R A C := by
  obtain ⟨u, rfl⟩ := (mem_horizontalMaps_iff R A B _).mp hf
  obtain ⟨v, rfl⟩ := (mem_horizontalMaps_iff R B C _).mp hg
  exact (mem_horizontalMaps_iff R A C _).mpr ⟨u ≫ v, rfl⟩

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
