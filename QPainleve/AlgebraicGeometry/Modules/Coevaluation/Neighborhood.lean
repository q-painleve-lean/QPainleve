/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Coevaluation.Boundary

/-! # Common boundary neighborhoods for diagrams -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

variable {ι : Type*} {T : ι → Triangle (DerivedCategory X.Modules)}
    {D : Set X} {A : ObjectProperty (DerivedCategory X.Modules)}
    (hA : A ≤ isPerfect X) (hT : ∀ j, boundaryTriangles D A (T j))

include hT in
/-- An indexed family works on one neighborhood exactly when the union
of the middle supports has closure disjoint from the boundary. -/
theorem exists_open_boundaryTriangles_iff :
    (∃ V : X.Opens, D ⊆ V ∧ ∀ j, boundaryTriangles (V : Set X) A (T j)) ↔
      Disjoint D (closure (⋃ j, cohomologySupport (T j).obj₂)) := by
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
        ((Set.subset_iUnion (fun j ↦ cohomologySupport (T j).obj₂) j).trans subset_closure))⟩

include hA hT in
/-- A common boundary neighborhood for a finite family of triangles. -/
theorem exists_open_boundaryTriangles [Finite ι] :
    ∃ V : X.Opens, D ⊆ V ∧ ∀ j, boundaryTriangles (V : Set X) A (T j) := by
  have hp (j : ι) := (perfectAway_iff _ _).mp
    (((boundaryTriangles_iff_extensionTriangles_and_perfectAway D hA _).mp (hT j)).2)
  rw [exists_open_boundaryTriangles_iff hT,
    (isClosed_iUnion_of_finite fun j ↦ isClosed_cohomologySupport (hp j).1).closure_eq]
  exact Set.disjoint_iUnion_right.mpr fun j ↦ (hp j).2

end AlgebraicGeometry.Scheme.Modules
