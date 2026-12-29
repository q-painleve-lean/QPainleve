/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Hom
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Projection
public import QPainleve.CategoryTheory.Sites.Descent.Morphism

import Mathlib.CategoryTheory.Sites.Descent.Precoverage

/-! # The fpqc prestack of labelled modules -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- Descent morphisms between restrictions come uniquely from global
labelled morphisms. Only the target needs to be quasi-coherent. -/
theorem labelled_bijective_toDescentData_map
    (he : ∀ i, Epi (algebraAtMap A (f i)).hom)
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (M N : P.Obj (O Y)) [hq : N.obj.W.X.IsQuasicoherent] :
    Function.Bijective ((P.fullsubcategory.toDescentData f).map : (M ⟶ N) → _) := by
  refine (Pseudofunctor.bijective_toDescentData_map_iff_existsUnique
    (F := P.fullsubcategory) f (M := M) (N := N)).mpr ?_
  intro a
  let Q (i : J) : ObjectProperty (Labelled I G (algebraAt A (T i)).X) := P.prop (O (T i))
  have h (i : J) (X : P.Obj (O Y)) :=
    ((P.fullsubcategory.map (f i).op.toLoc).toFunctor.obj X).property
  have ha := labelled_mapsAgreeOnOverlaps.{u,v,w} f P a
  exact @existsUnique_fullHom_of_cover Y.left J (fun i ↦ (T i).left) (fun i ↦ (f i).left) I G
      (algebraAt A Y).X (algebraAt A Y).mon (fun i ↦ (algebraAt A (T i)).X)
      (fun i ↦ (algebraAt A (T i)).mon)
      (fun i ↦ (algebraAtMap A (f i)).hom) (fun i ↦ algebraAtMap_isMonHom A (f i))
      (P.prop (O Y)) Q h M N he hf hq (fun i ↦ a.hom i) ha

/-- A pullback-stable class of labelled quasi-coherent modules is a prestack
for the fpqc topology. The scalar algebra comparisons need only be epic on flat maps. -/
theorem labelled_isPrestack
    (he : ∀ {X Y : Over B} (g : X ⟶ Y) [Flat g.left], Epi (algebraAtMap A g).hom)
    (hq : ∀ (X : Over B) (M : P.Obj (O X)), M.obj.W.X.IsQuasicoherent) :
    P.fullsubcategory.IsPrestack (Scheme.fpqcTopology.over B) := by
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
  refine Pseudofunctor.IsPrestack.of_precoverage fun X R hR ↦ ?_
  obtain ⟨J, T, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  have hflat : ∀ i, Flat (f i).left := ((ofArrows_mem_precoverage_iff _).mp hR.2).2
  rw [Pseudofunctor.isPrestackFor_ofArrows_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro M N
  have := hq X N
  exact labelled_bijective_toDescentData_map.{u,v,w} f P (fun i ↦ @he _ _ (f i) (hflat i))
    (Precoverage.generate_mem_toGrothendieck hR) M N

end AlgebraicGeometry.Scheme.Modules.Filtration
