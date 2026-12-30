/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Coevaluation.Boundary
public import QPainleve.CategoryTheory.Triangulated.MapTriangle

/-! # Common boundary neighborhoods for diagrams -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

variable {J : Type*} [Category* J] {T : J ⥤ Triangle (DerivedCategory X.Modules)}
    {D : Set X} {A : ObjectProperty (DerivedCategory X.Modules)}
    (hA : A ≤ isPerfect X) (hT : ∀ j, boundaryTriangles D A (T.obj j))

include hT in
/-- An entire diagram works on one neighborhood exactly when the union
of the middle supports has closure disjoint from the boundary. -/
theorem exists_open_boundaryTriangles_iff :
    (∃ V : X.Opens, D ⊆ V ∧ ∀ j, boundaryTriangles (V : Set X) A (T.obj j)) ↔
      Disjoint D (closure (⋃ j, cohomologySupport (T.obj j).obj₂)) := by
  constructor
  · rintro ⟨V, hd, hv⟩
    refine (disjoint_compl_right.mono_right
      (closure_minimal ?_ V.isOpen.isClosed_compl)).mono_left hd
    apply Set.iUnion_subset
    intro j
    obtain ⟨h, _, _, _, he⟩ := (boundaryTriangles_iff _ _ _).mp (hv j)
    exact Set.subset_compl_iff_disjoint_right.mpr
      (((subset_derivedIsoLocus_mor₃_iff h _).mp he).symm)
  · intro hd
    refine ⟨⟨_, isClosed_closure.isOpen_compl⟩, Set.subset_compl_iff_disjoint_right.mpr hd,
      fun j ↦ ?_⟩
    obtain ⟨h, hB, h₁, h₃, _⟩ := (boundaryTriangles_iff _ _ _).mp (hT j)
    exact (boundaryTriangles_iff _ _ _).mpr ⟨h, hB, h₁, h₃,
      (subset_derivedIsoLocus_mor₃_iff h _).mpr (disjoint_compl_left.mono_right
        ((Set.subset_iUnion (fun j ↦ cohomologySupport (T.obj j).obj₂) j).trans subset_closure))⟩

include hA hT in
/-- A common boundary neighborhood for a finite diagram of triangles. -/
theorem exists_open_boundaryTriangles [Finite J] :
    ∃ V : X.Opens, D ⊆ V ∧ ∀ j, boundaryTriangles (V : Set X) A (T.obj j) := by
  have hp (j : J) := (perfectAway_iff _ _).mp
    (((boundaryTriangles_iff_extensionTriangles_and_perfectAway D hA _).mp (hT j)).2)
  rw [exists_open_boundaryTriangles_iff hT,
    (isClosed_iUnion_of_finite fun j ↦ isClosed_cohomologySupport (hp j).1).closure_eq]
  exact Set.disjoint_iUnion_right.mpr fun j ↦ (hp j).2

/-- On one open containing D, the connecting maps identify the whole
diagram of fibres with the coefficient diagram shifted back by one. -/
theorem exists_open_iso_derivedRestrict_of_disjoint
    (ht : ∀ j, T.obj j ∈ distTriang _)
    (hd : Disjoint D (closure (⋃ j, cohomologySupport (T.obj j).obj₂))) :
    ∃ V : X.Opens, D ⊆ V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      ∃ e : ((T ⋙ Triangle.π₃) ⋙ V.ι.derivedRestrict) ⋙
          shiftFunctor (DerivedCategory V.toScheme.Modules) (-1 : ℤ) ≅
            (T ⋙ Triangle.π₁) ⋙ V.ι.derivedRestrict,
        ∀ j, e.hom.app j =
          (V.ι.derivedRestrict.map (T.obj j).mor₃ ≫
            (V.ι.derivedRestrict.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁)⟦(-1 : ℤ)⟧' ≫
            (shiftFunctorCompIsoId (DerivedCategory V.toScheme.Modules)
              (1 : ℤ) (-1) (by decide)).hom.app (V.ι.derivedRestrict.obj (T.obj j).obj₁) := by
  let V : X.Opens := ⟨(closure (⋃ j, cohomologySupport (T.obj j).obj₂))ᶜ,
    isClosed_closure.isOpen_compl⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  have hz (j : J) : IsZero (V.ι.derivedRestrict.obj (T.obj j).obj₂) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, V.range_ι]
    exact disjoint_compl_left.mono_right
      ((Set.subset_iUnion (fun j ↦ cohomologySupport (T.obj j).obj₂) j).trans subset_closure)
  exact ⟨V, Set.subset_compl_iff_disjoint_right.mpr hd,
    V.ι.derivedRestrict.shiftMapTriangleMor₃Iso ht hz,
    fun j ↦ V.ι.derivedRestrict.shiftMapTriangleMor₃Iso_hom_app _ _ j⟩

include hA hT in
/-- For a finite diagram, on one open containing D, the connecting maps identify the whole
diagram of fibres with the coefficient diagram shifted back by one. -/
theorem exists_open_iso_derivedRestrict_of_boundaryTriangles [Finite J] :
    ∃ V : X.Opens, D ⊆ V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      ∃ e : ((T ⋙ Triangle.π₃) ⋙ V.ι.derivedRestrict) ⋙
          shiftFunctor (DerivedCategory V.toScheme.Modules) (-1 : ℤ) ≅
            (T ⋙ Triangle.π₁) ⋙ V.ι.derivedRestrict,
        ∀ j, e.hom.app j =
          (V.ι.derivedRestrict.map (T.obj j).mor₃ ≫
            (V.ι.derivedRestrict.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁)⟦(-1 : ℤ)⟧' ≫
            (shiftFunctorCompIsoId (DerivedCategory V.toScheme.Modules)
              (1 : ℤ) (-1) (by decide)).hom.app (V.ι.derivedRestrict.obj (T.obj j).obj₁) := by
  exact exists_open_iso_derivedRestrict_of_disjoint
    (fun j ↦ ((boundaryTriangles_iff _ _ _).mp (hT j)).1)
    ((exists_open_boundaryTriangles_iff hT).mp (exists_open_boundaryTriangles hA hT))

end AlgebraicGeometry.Scheme.Modules
