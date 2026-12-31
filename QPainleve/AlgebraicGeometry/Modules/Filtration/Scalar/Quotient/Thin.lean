/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Diagram
public import QPainleve.CategoryTheory.Functor.Thin

/-! # When the quotient of labelled modules by global units is thin -/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

/-- Every pair of scalar classes of arrows with the same endpoints agrees
exactly when every automorphism of a labelled module comes from a global unit. -/
theorem isThin_scalarDiagram_obj_iff (X : C) :
    Quiver.IsThin ((scalarDiagram P).obj ⟨op X⟩) ↔
      ∀ V : (labelledPropertyAt P X).FullSubcategory,
        Function.Surjective (labelledScalars _ V) := by
  refine (((scalarDiagramProjection P).app ⟨op X⟩).toFunctor.isThin_iff_ker_mapAut_eq_top).trans ?_
  refine forall_congr' fun V ↦ ?_
  rw [ker_scalarDiagramProjection_app_mapAut, MonoidHom.range_eq_top]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration
