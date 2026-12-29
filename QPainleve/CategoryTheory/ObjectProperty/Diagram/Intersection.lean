/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

import QPainleve.CategoryTheory.Subobject.Quotient.Functor

/-!
# Intersecting a diagram with a subobject at a terminal vertex

In a full subcategory of diagrams, a subobject is determined by its components
when the inclusion preserves monomorphisms. Suppose moreover that constant
diagrams are allowed and pullbacks are computed in the ambient functor category.
The inverse images of a subobject at the terminal vertex then give a subobject
of the whole diagram. It is the largest one with the prescribed terminal value.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

variable {J A : Type*} [Category* J] [Category* A] [HasPullbacks A]
  {P : ObjectProperty (J ⥤ A)} {X : P.FullSubcategory}

section Evaluation

variable [P.ι.PreservesMonomorphisms]

/-- Evaluation of a diagram subobject at one vertex, as a monotone map. -/
noncomputable def FullSubcategory.vertexSubobject (X : P.FullSubcategory) (j : J) :
    Subobject X →o Subobject (X.obj.obj j) where
  toFun S := Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map S.arrow)
  monotone' := by
    intro S T h
    let V := P.ι ⋙ (evaluation J A).obj j
    exact V.subobjectMk_map_arrow_le h

theorem FullSubcategory.vertexSubobject_apply (S : Subobject X) (j : J) :
    X.vertexSubobject j S = Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map S.arrow) := by
  rfl

/-- On a representative, vertex evaluation takes the component of the mono. -/
@[simp]
theorem vertexSubobject_mk {Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] (j : J) :
    X.vertexSubobject j (Subobject.mk f) =
      Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map f) := by
  exact (P.ι ⋙ (evaluation J A).obj j).subobjectMk_map_arrow_mk f

/-- Subobject containment is detected by all vertex subobjects. Componentwise
factorizations are automatically natural by cancellation against a mono. -/
theorem le_iff_vertexSubobject_le (S T : Subobject X) :
    S ≤ T ↔ ∀ j, X.vertexSubobject j S ≤ X.vertexSubobject j T := by
  refine ⟨fun h j ↦ (X.vertexSubobject j).monotone h, fun h ↦ ?_⟩
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have hs : Mono S.arrow.hom := P.ι.map_mono S.arrow
  let a (j : J) := Subobject.ofMkLEMk (S.arrow.hom.app j) (T.arrow.hom.app j) (h j)
  have ha (j : J) : a j ≫ T.arrow.hom.app j = S.arrow.hom.app j :=
    Subobject.ofMkLEMk_comp _
  refine Subobject.le_of_comm (homMk { app := a, naturality := ?_ }) ?_
  · intro j k f
    rw [← cancel_mono (T.arrow.hom.app k), Category.assoc, ha, Category.assoc,
      T.arrow.hom.naturality, ← Category.assoc, ha, S.arrow.hom.naturality]
  · ext j
    exact ha j

/-- Naturality bounds the subobject at the source of each arrow by the
inverse image of the subobject at the target. -/
theorem vertexSubobject_le_pullback (S : Subobject X) {j k : J} (f : j ⟶ k) :
    X.vertexSubobject j S ≤ (Subobject.pullback (X.obj.map f)).obj (X.vertexSubobject k S) := by
  have : Mono S.arrow.hom := P.ι.map_mono S.arrow
  refine Subobject.le_pullback_of_comm _ ((Subobject.underlyingIso (S.arrow.hom.app j)).hom ≫
    (Subobject.underlying.obj S).obj.map f ≫ (Subobject.underlyingIso (S.arrow.hom.app k)).inv) ?_
  change _ ≫ (Subobject.mk (S.arrow.hom.app k)).arrow =
    (Subobject.mk (S.arrow.hom.app j)).arrow ≫ X.obj.map f
  erw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow, S.arrow.hom.naturality,
    ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

end Evaluation

section Intersection

variable [HasPullbacks P.FullSubcategory]
  [PreservesLimitsOfShape WalkingCospan P.ι]
  (hP : ∀ B : A, P ((Functor.const J).obj B)) {w : J} (hw : IsTerminal w)
  (X : P.FullSubcategory)

private noncomputable abbrev toConstant : X ⟶ (P.lift (Functor.const J) hP).obj (X.obj.obj w) :=
  homMk (coconeOfDiagramTerminal hw X.obj).ι

private noncomputable abbrev constantMono (S : Subobject (X.obj.obj w)) :=
  (P.lift (Functor.const J) hP).map S.arrow

private instance mono_constantMono (S : Subobject (X.obj.obj w)) :
    Mono (constantMono hP X S) :=
  P.ι.mono_of_mono_map (NatTrans.mono_of_mono_app ((Functor.const J).map S.arrow))

private noncomputable def intersectAt (S : Subobject (X.obj.obj w)) : Subobject X :=
  Subobject.mk (pullback.snd (constantMono hP X S) (toConstant hP hw X))

private theorem vertex_intersectAt (S : Subobject (X.obj.obj w)) (j : J) :
    X.vertexSubobject j (intersectAt hP hw X S) =
      (Subobject.pullback (X.obj.map (hw.from j))).obj S := by
  rw [intersectAt, vertexSubobject_mk]
  have h := (IsPullback.of_hasPullback (constantMono hP X S) (toConstant hP hw X)).map
    (P.ι ⋙ (evaluation J A).obj j)
  have e := Subobject.pullback_obj_mk h
  change (Subobject.pullback (X.obj.map (hw.from j))).obj (Subobject.mk S.arrow) = _ at e
  rw [Subobject.mk_arrow] at e
  exact e.symm

private noncomputable def intersectAtInsertion :
    GaloisInsertion (X.vertexSubobject w) (intersectAt hP hw X) := by
  have terminal (S : Subobject (X.obj.obj w)) :
      X.vertexSubobject w (intersectAt hP hw X S) = S := by
    rw [vertex_intersectAt, hw.from_self, Functor.map_id, Subobject.pullback_id]
  refine GaloisConnection.toGaloisInsertion ?_ (fun S ↦ (terminal S).ge)
  intro Y S
  refine ⟨fun h ↦ ?_, fun h ↦ ((X.vertexSubobject w).monotone h).trans_eq (terminal S)⟩
  rw [le_iff_vertexSubobject_le]
  intro j
  rw [vertex_intersectAt]
  exact (vertexSubobject_le_pullback Y (hw.from j)).trans ((Subobject.pullback _).monotone h)

/-- The subdiagram obtained by intersecting the vertices with a subobject at
the terminal vertex, using the pullback in the full subcategory. -/
noncomputable def diagramIntersection : Subobject (X.obj.obj w) ↪o Subobject X :=
  OrderEmbedding.ofMapLEIff (intersectAt hP hw X)
    (fun _ _ ↦ (intersectAtInsertion hP hw X).u_le_u_iff)

/-- Each component is the inverse image along the map to the terminal vertex. -/
@[simp] theorem vertexSubobject_diagramIntersection (S : Subobject (X.obj.obj w)) (j : J) :
    X.vertexSubobject j (diagramIntersection hP hw X S) =
      (Subobject.pullback (X.obj.map (hw.from j))).obj S := by
  exact vertex_intersectAt hP hw X S j

/-- The subdiagram recovers the prescribed subobject at the terminal vertex. -/
@[simp high]
theorem vertexSubobject_diagramIntersection_self (S : Subobject (X.obj.obj w)) :
    X.vertexSubobject w (diagramIntersection hP hw X S) = S :=
  (intersectAtInsertion hP hw X).l_u_eq S

/-- Intersection gives the largest subdiagram whose terminal value is contained
in the prescribed subobject. -/
theorem le_diagramIntersection_iff (Y : Subobject X) (S : Subobject (X.obj.obj w)) :
    Y ≤ diagramIntersection hP hw X S ↔ X.vertexSubobject w Y ≤ S :=
  ((intersectAtInsertion hP hw X).gc Y S).symm

/-- Terminal evaluation and intersection form a Galois insertion. -/
noncomputable def diagramIntersectionInsertion :
    GaloisInsertion (X.vertexSubobject w) (diagramIntersection hP hw X) :=
  intersectAtInsertion hP hw X

end Intersection

end CategoryTheory.ObjectProperty
