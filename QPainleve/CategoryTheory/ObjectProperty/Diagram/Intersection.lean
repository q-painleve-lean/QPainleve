/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import QPainleve.CategoryTheory.Subobject.Functor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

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
    Subobject X →o Subobject (X.obj.obj j) :=
  (P.ι ⋙ (evaluation J A).obj j).subobjectOrderHom X

theorem FullSubcategory.vertexSubobject_apply (S : Subobject X) (j : J) :
    X.vertexSubobject j S = Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map S.arrow) :=
  (P.ι ⋙ (evaluation J A).obj j).subobjectOrderHom_apply S

/-- On a representative, vertex evaluation takes the component of the mono. -/
@[simp]
theorem vertexSubobject_mk {Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] (j : J) :
    X.vertexSubobject j (Subobject.mk f) =
      Subobject.mk ((P.ι ⋙ (evaluation J A).obj j).map f) := by
  exact (P.ι ⋙ (evaluation J A).obj j).subobjectOrderHom_mk f

/-- Subobject containment is detected by all vertex subobjects. Componentwise
factorizations are automatically natural by cancellation against a mono. -/
theorem le_iff_vertexSubobject_le (S T : Subobject X) :
    S ≤ T ↔ ∀ j, X.vertexSubobject j S ≤ X.vertexSubobject j T := by
  refine ⟨fun h j ↦ (X.vertexSubobject j).monotone h, fun h ↦ ?_⟩
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have hs : Mono S.arrow.hom := P.ι.map_mono S.arrow
  simp only [FullSubcategory.vertexSubobject_apply] at h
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
  rw [FullSubcategory.vertexSubobject_apply, FullSubcategory.vertexSubobject_apply,
    Subobject.pullback_obj_mk (IsPullback.of_hasPullback _ _)]
  exact Subobject.mk_le_mk_of_comm (pullback.lift _ _ (S.arrow.hom.naturality f))
    (pullback.lift_snd _ _ _)

variable {Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] {w j : J}

/-- A cartesian square computes the value of the subobject at its source. -/
theorem vertexSubobject_mk_eq_pullback (a : j ⟶ w)
    (h : IsPullback (Y.obj.map a) (f.hom.app j) (f.hom.app w) (X.obj.map a)) :
    X.vertexSubobject j (Subobject.mk f) =
      (Subobject.pullback (X.obj.map a)).obj (X.vertexSubobject w (Subobject.mk f)) := by
  have : Mono f.hom := P.ι.map_mono f
  rw [vertexSubobject_mk, vertexSubobject_mk]
  exact (Subobject.pullback_obj_mk h).symm

/-- Containment in a cartesian subdiagram can be checked at a single vertex. -/
theorem le_mk_iff_vertexSubobject_le
    (h : ∀ k, ∃ a : k ⟶ w, IsPullback (Y.obj.map a) (f.hom.app k) (f.hom.app w) (X.obj.map a))
    (S : Subobject X) :
    S ≤ Subobject.mk f ↔ X.vertexSubobject w S ≤ X.vertexSubobject w (Subobject.mk f) := by
  refine ⟨fun hs ↦ (X.vertexSubobject w).monotone hs, fun hs ↦ ?_⟩
  rw [le_iff_vertexSubobject_le]
  intro k
  obtain ⟨a, ha⟩ := h k
  rw [vertexSubobject_mk_eq_pullback f a ha]
  exact (vertexSubobject_le_pullback S a).trans ((Subobject.pullback _).monotone hs)

end Evaluation

section Intersection

variable [HasPullbacks P.FullSubcategory]
  [PreservesLimitsOfShape WalkingCospan P.ι]
  (hP : ∀ B : A, P ((Functor.const J).obj B)) {w : J} (hw : IsTerminal w)
  (X : P.FullSubcategory)

private noncomputable abbrev toConstant : X ⟶ (P.lift (Functor.const J) hP).obj (X.obj.obj w) :=
  homMk (coconeOfDiagramTerminal hw X.obj).ι

private theorem vertexSubobject_pullback_const {B : A}
    (f : X ⟶ (P.lift (Functor.const J) hP).obj B) (S : Subobject B) (j : J) :
    X.vertexSubobject j ((Subobject.pullback f).obj
      ((P.lift (Functor.const J) hP).subobjectOrderHom B S)) =
      (Subobject.pullback (f.hom.app j)).obj S := by
  induction S using Subobject.ind with
  | h m =>
    have h := IsPullback.of_hasPullback ((P.lift (Functor.const J) hP).map m) f
    rw [Functor.subobjectOrderHom_mk, Subobject.pullback_obj_mk h, vertexSubobject_mk]
    exact (Subobject.pullback_obj_mk (h.map (P.ι ⋙ (evaluation J A).obj j))).symm

private noncomputable def intersectAt : Subobject (X.obj.obj w) →o Subobject X :=
  (Subobject.pullback (toConstant hP hw X)).toOrderHom.comp
    ((P.lift (Functor.const J) hP).subobjectOrderHom _)

private theorem vertex_terminal (S : Subobject (X.obj.obj w)) :
    X.vertexSubobject w (intersectAt hP hw X S) = S := by
  have h := vertexSubobject_pullback_const hP X (toConstant hP hw X) S w
  change _ = (Subobject.pullback (X.obj.map (hw.from w))).obj S at h
  rwa [hw.from_self, Functor.map_id, Subobject.pullback_id] at h

private noncomputable def intersectionInsertion :
    GaloisInsertion (X.vertexSubobject w) (intersectAt hP hw X) := by
  refine GaloisInsertion.monotoneIntro (intersectAt hP hw X).monotone
    (X.vertexSubobject w).monotone ?_ (vertex_terminal hP hw X)
  intro S
  rw [le_iff_vertexSubobject_le]
  intro j
  exact (vertexSubobject_le_pullback S (hw.from j)).trans_eq
    (vertexSubobject_pullback_const hP X (toConstant hP hw X) (X.vertexSubobject w S) j).symm

/-- The subdiagram obtained by intersecting the vertices with a subobject at
the terminal vertex, using the pullback in the full subcategory. -/
noncomputable def diagramIntersection : Subobject (X.obj.obj w) ↪o Subobject X :=
  let gi := intersectionInsertion hP hw X
  OrderEmbedding.ofMapLEIff (intersectAt hP hw X) fun _ _ ↦ gi.u_le_u_iff

/-- Each component is the inverse image along the map to the terminal vertex. -/
@[simp] theorem vertexSubobject_diagramIntersection (S : Subobject (X.obj.obj w)) (j : J) :
    X.vertexSubobject j (diagramIntersection hP hw X S) =
      (Subobject.pullback (X.obj.map (hw.from j))).obj S := by
  exact vertexSubobject_pullback_const hP X (toConstant hP hw X) S j

/-- Terminal evaluation and intersection form a Galois insertion. -/
noncomputable def diagramIntersectionInsertion :
    GaloisInsertion (X.vertexSubobject w) (diagramIntersection hP hw X) :=
  intersectionInsertion hP hw X

/-- At the terminal vertex the prescribed subobject is recovered exactly. -/
@[simp high] theorem vertexSubobject_diagramIntersection_terminal (S : Subobject (X.obj.obj w)) :
    X.vertexSubobject w (diagramIntersection hP hw X S) = S :=
  (diagramIntersectionInsertion hP hw X).l_u_eq S

end Intersection

end CategoryTheory.ObjectProperty
