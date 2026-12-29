/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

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
noncomputable def vertexSubobject (X : P.FullSubcategory) (j : J) :
    Subobject X →o Subobject (X.obj.obj j) where
  toFun S := Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map S.arrow)
  monotone' := by
    intro S T h
    let V := P.ι ⋙ (evaluation J A).obj j
    exact Subobject.mk_le_mk_of_comm (V.map (S.ofLE T h)) (by rw [← V.map_comp,
      Subobject.ofLE_arrow])

/-- On a representative, vertex evaluation takes the component of the mono. -/
@[simp]
theorem vertexSubobject_mk {Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] (j : J) :
    vertexSubobject X j (Subobject.mk f) =
      Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map f) := by
  let V := P.ι ⋙ (evaluation J A).obj j
  exact Subobject.mk_eq_mk_of_comm _ _ (V.mapIso (Subobject.underlyingIso f)) (by
    change V.map _ ≫ V.map _ = V.map _
    rw [← V.map_comp]
    simp)

/-- Subobject containment is detected by all vertex subobjects. Componentwise
factorizations are automatically natural by cancellation against a mono. -/
theorem le_iff_vertexSubobject_le (S T : Subobject X) :
    S ≤ T ↔ ∀ j, vertexSubobject X j S ≤ vertexSubobject X j T := by
  refine ⟨fun h j ↦ (vertexSubobject X j).monotone h, fun h ↦ ?_⟩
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
    vertexSubobject X j S ≤ (Subobject.pullback (X.obj.map f)).obj (vertexSubobject X k S) := by
  have : Mono S.arrow.hom := P.ι.map_mono S.arrow
  rw [Subobject.pullback_obj]
  change Subobject.mk (S.arrow.hom.app j) ≤ _
  let a := (Subobject.underlying.obj S).obj.map f
  let i := S.arrow.hom.app k
  have h : (a ≫ (Subobject.underlyingIso i).inv) ≫ (Subobject.mk i).arrow =
      S.arrow.hom.app j ≫ X.obj.map f := by
    rw [Category.assoc, Subobject.underlyingIso_arrow]
    exact S.arrow.hom.naturality f
  exact Subobject.mk_le_mk_of_comm (pullback.lift _ _ h) (pullback.lift_snd _ _ h)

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

/-- The subdiagram obtained by intersecting the vertices with a subobject at
the terminal vertex, using the pullback in the full subcategory. -/
noncomputable def diagramIntersection (S : Subobject (X.obj.obj w)) : Subobject X :=
  Subobject.mk (pullback.snd (constantMono hP X S) (toConstant hP hw X))

/-- Each component is the inverse image along the map to the terminal vertex. -/
theorem vertexSubobject_diagramIntersection (S : Subobject (X.obj.obj w)) (j : J) :
    vertexSubobject X j (diagramIntersection hP hw X S) =
      (Subobject.pullback (X.obj.map (hw.from j))).obj S := by
  rw [diagramIntersection, vertexSubobject_mk]
  have h := (IsPullback.of_hasPullback (constantMono hP X S) (toConstant hP hw X)).map
    (P.ι ⋙ (evaluation J A).obj j)
  have e := Subobject.pullback_obj_mk h
  change (Subobject.pullback (X.obj.map (hw.from j))).obj (Subobject.mk S.arrow) = _ at e
  rw [Subobject.mk_arrow] at e
  exact e.symm

/-- The subdiagram recovers the prescribed subobject at the terminal vertex. -/
@[simp]
theorem vertexSubobject_diagramIntersection_self (S : Subobject (X.obj.obj w)) :
    vertexSubobject X w (diagramIntersection hP hw X S) = S := by
  rw [vertexSubobject_diagramIntersection, hw.from_self, Functor.map_id, Subobject.pullback_id]

/-- Intersection gives the largest subdiagram whose terminal value is contained
in the prescribed subobject. -/
theorem le_diagramIntersection_iff (Y : Subobject X) (S : Subobject (X.obj.obj w)) :
    Y ≤ diagramIntersection hP hw X S ↔ vertexSubobject X w Y ≤ S := by
  refine ⟨fun h ↦ ((vertexSubobject X w).monotone h).trans_eq
    (vertexSubobject_diagramIntersection_self hP hw X S), fun h ↦ ?_⟩
  rw [le_iff_vertexSubobject_le]
  intro j
  rw [vertexSubobject_diagramIntersection]
  exact (vertexSubobject_le_pullback Y (hw.from j)).trans ((Subobject.pullback _).monotone h)

/-- Terminal evaluation and intersection form a Galois insertion. -/
noncomputable def diagramIntersectionInsertion :
    GaloisInsertion (vertexSubobject X w) (diagramIntersection hP hw X) :=
  GaloisConnection.toGaloisInsertion (fun Y S ↦ (le_diagramIntersection_iff hP hw X Y S).symm)
    (fun S ↦ (vertexSubobject_diagramIntersection_self hP hw X S).ge)

end Intersection

end CategoryTheory.ObjectProperty
