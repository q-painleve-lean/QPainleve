/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-! # Evaluation of a derived diagram and its cohomology -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe v w

variable {J A : Type*} [Category* J] [Category* A] [Abelian A]
    [HasDerivedCategory.{v} (J ⥤ A)] [HasDerivedCategory.{w} A]
    (X : DerivedCategory (J ⥤ A))

/-- The diagram in the derived category obtained by exact evaluation at each vertex. -/
@[expose, simps]
def vertexDiagram : J ⥤ DerivedCategory A where
  obj j := ((evaluation J A).obj j).mapDerivedCategory.obj X
  map f := ((evaluation J A).map f).mapDerivedCategory.app X
  map_id j := by simp
  map_comp f g := by simp

/-- Computing cohomology vertexwise agrees with cohomology in the diagram category,
including the maps between vertices. -/
def vertexDiagramCompHomologyFunctorIso (d : ℤ) :
    X.vertexDiagram ⋙ homologyFunctor A d ≅ (homologyFunctor _ d).obj X :=
  NatIso.ofComponents (fun j ↦
    (((evaluation J A).obj j).mapDerivedCategoryCompHomologyFunctorIso d).app X)
    fun f ↦ by
      simp only [Functor.comp_map, vertexDiagram_map]
      exact ((evaluation J A).map f).homologyFunctor_map_mapDerivedCategory_app X d

@[simp] theorem vertexDiagramCompHomologyFunctorIso_hom_app (d : ℤ) (j : J) :
    (X.vertexDiagramCompHomologyFunctorIso d).hom.app j =
      (((evaluation J A).obj j).mapDerivedCategoryCompHomologyFunctorIso d).hom.app X := (rfl)

@[simp] theorem vertexDiagramCompHomologyFunctorIso_inv_app (d : ℤ) (j : J) :
    (X.vertexDiagramCompHomologyFunctorIso d).inv.app j =
      (((evaluation J A).obj j).mapDerivedCategoryCompHomologyFunctorIso d).inv.app X := (rfl)

/-- Vanishing of a cohomology object is detected at all vertices. -/
theorem isZero_homology_iff_vertexDiagram (d : ℤ) :
    IsZero ((homologyFunctor _ d).obj X) ↔
      ∀ j, IsZero ((homologyFunctor A d).obj (X.vertexDiagram.obj j)) := by
  rw [← (X.vertexDiagramCompHomologyFunctorIso d).isZero_iff]
  exact ⟨fun h j ↦ ((evaluation J A).obj j).map_isZero h, fun h ↦ Functor.isZero _ h⟩

/-- Pointwise concentration gives both bounds in the derived category
of diagrams, enabling the natural comparison with a single object. -/
theorem isGE_and_isLE_of_vertexDiagram (d : ℤ)
    (h : ∀ j n, n ≠ d → IsZero ((homologyFunctor A n).obj (X.vertexDiagram.obj j))) :
    X.IsGE d ∧ X.IsLE d := by
  have hz (n : ℤ) (hn : n ≠ d) :=
    (X.isZero_homology_iff_vertexDiagram n).mpr fun j ↦ h j n hn
  exact ⟨(isGE_iff _ _).mpr fun n hn ↦ hz n (by lia),
    (isLE_iff _ _).mpr fun n hn ↦ hz n (by lia)⟩

end DerivedCategory
