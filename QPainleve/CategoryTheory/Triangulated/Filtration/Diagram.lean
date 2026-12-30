/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Map
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Extension.Triangle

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
def factorProjection :
    L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ ⟶ factorFunctor T i h ht where
  app x := (T x).π i
  naturality x y f := ((T x).π_map (T y) i (h x) (ht y) (L.map f)).symm

@[simp]
lemma factorProjection_app (x : J) : (factorProjection T i h ht).app x = (T x).π i := by rfl

/-- The connecting maps are natural in the diagram. -/
def factorBoundary :
    factorFunctor T i h ht ⟶
      (L ⋙ (evaluation (Fin (n + 1)) C).obj i.castSucc) ⋙ shiftFunctor C 1 where
  app x := (T x).δ i
  naturality x y f := (T x).map_δ (T y) i (h x) (ht y) (L.map f)

@[simp]
lemma factorBoundary_app (x : J) : (factorBoundary T i h ht).app x = (T x).δ i := by rfl

/-- The diagram of distinguished triangles at step i. -/
def factorTriangle : J ⥤ Triangle C :=
  Triangle.functorMk
    (Functor.whiskerLeft L ((evaluation (Fin (n + 1)) C).map (homOfLE i.castSucc_le_succ)))
    (factorProjection T i h ht) (factorBoundary T i h ht)

@[simp]
lemma factorTriangle_obj (x : J) :
    (factorTriangle T i h ht).obj x =
      Triangle.mk ((L.obj x).map (homOfLE i.castSucc_le_succ)) ((T x).π i) ((T x).δ i) := by rfl

@[simp]
lemma factorTriangle_comp_π₁ :
    factorTriangle T i h ht ⋙ Triangle.π₁ =
      L ⋙ (evaluation (Fin (n + 1)) C).obj i.castSucc := by rfl

@[simp]
lemma factorTriangle_comp_π₂ :
    factorTriangle T i h ht ⋙ Triangle.π₂ =
      L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ := by rfl

@[simp]
lemma factorTriangle_comp_π₃ :
    factorTriangle T i h ht ⋙ Triangle.π₃ = factorFunctor T i h ht := by rfl

@[simp]
lemma factorTriangle_map_hom₁ {x y : J} (g : x ⟶ y) :
    ((factorTriangle T i h ht).map g).hom₁ =
      eqToHom (by rw [factorTriangle_obj]; rfl) ≫ (L.map g).app i.castSucc ≫
        eqToHom (by rw [factorTriangle_obj]; rfl) :=
  Functor.congr_hom (factorTriangle_comp_π₁ T i h ht) g

@[simp]
lemma factorTriangle_map_hom₂ {x y : J} (g : x ⟶ y) :
    ((factorTriangle T i h ht).map g).hom₂ =
      eqToHom (by rw [factorTriangle_obj]; rfl) ≫ (L.map g).app i.succ ≫
        eqToHom (by rw [factorTriangle_obj]; rfl) :=
  Functor.congr_hom (factorTriangle_comp_π₂ T i h ht) g

@[simp]
lemma factorTriangle_map_hom₃ {x y : J} (g : x ⟶ y) :
    ((factorTriangle T i h ht).map g).hom₃ =
      eqToHom (by rw [factorTriangle_obj]; rfl) ≫ (T x).map (T y) i (h x) (ht y) (L.map g) ≫
        eqToHom (by rw [factorTriangle_obj]; rfl) :=
  Functor.congr_hom (factorTriangle_comp_π₃ T i h ht) g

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
