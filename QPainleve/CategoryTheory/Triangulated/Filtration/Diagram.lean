/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Map
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.ExtensionTriangle

/-! # Successive factors of a diagram of filtrations -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ}
    {J : Type*} [Category* J] {L : J ⥤ ComposableArrows C n}
    (T : ∀ x, (L.obj x).DistinguishedFactors) (i : Fin n)
    {P : ObjectProperty C} [P.IsStableUnderShiftBy (-1 : ℤ)]
    (h : ∀ x, P.leftOrthogonal ((L.obj x).obj i.castSucc))
    (ht : ∀ x, P ((T x).obj i))

open DistinguishedFactors

/-- The selected factors form a diagram, using only orthogonality at this step. -/
@[expose, simps]
def factorFunctor : J ⥤ C where
  obj x := (T x).obj i
  map {x y} f := (T x).map (T y) i (h x) (ht y) (L.map f)
  map_id x := by rw [L.map_id, DistinguishedFactors.map_id]
  map_comp {x y z} f g := by
    rw [L.map_comp, (T x).map_comp (T y) (T z) i (h x) (ht y) (h y) (ht z) (ht z)]

/-- The natural projection onto the selected factor. -/
@[expose, simps]
def factorProjection :
    L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ ⟶ factorFunctor T i h ht where
  app x := (T x).π i
  naturality x y f := ((T x).π_map (T y) i (h x) (ht y) (L.map f)).symm

/-- The connecting maps are natural in the diagram. -/
@[expose, simps]
def factorBoundary :
    factorFunctor T i h ht ⟶
      (L ⋙ (evaluation (Fin (n + 1)) C).obj i.castSucc) ⋙ shiftFunctor C 1 where
  app x := (T x).δ i
  naturality x y f := (T x).map_δ (T y) i (h x) (ht y) (L.map f)

/-- The diagram of distinguished triangles at step i. -/
@[expose, simps!]
def factorTriangle : J ⥤ Triangle C :=
  Triangle.functorMk
    (Functor.whiskerLeft L ((evaluation (Fin (n + 1)) C).map (homOfLE i.castSucc_le_succ)))
    (factorProjection T i h ht) (factorBoundary T i h ht)

theorem factorTriangle_obj_mem_distTriang (x : J) :
    (factorTriangle T i h ht).obj x ∈ distTriang C :=
  (T x).distinguished i

/-- If the factors lie in a smaller class, the resulting diagram retains
that constraint. This gives the extension triangles used for coevaluation. -/
theorem factorTriangle_obj_mem_extensionTriangles {Q : ObjectProperty C} (x : J)
    (hx : Q ((T x).obj i)) :
    P.leftOrthogonal.extensionTriangles Q ((factorTriangle T i h ht).obj x) :=
  (extensionTriangles_iff _ _ _).mpr ⟨factorTriangle_obj_mem_distTriang T i h ht x, h x, hx⟩

end CategoryTheory.ComposableArrows
