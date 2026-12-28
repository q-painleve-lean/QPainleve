/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Total
public import QPainleve.CategoryTheory.Monoidal.Reindex

/-!
# Twisted direct sums of families of weight modules

A common factor set twists the multiplication in each family. Monoidal
natural transformations between the weight functors induce algebra maps.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}} {B : Type*} [Category B] {D : Type} [AddMonoid D] [DecidableEq D]
    (L : B ⥤ Discrete (Multiplicative D) ⥤ Y.Modules)
    [∀ P, (L.obj P).LaxMonoidal] [∀ {P Q} (f : P ⟶ Q), NatTrans.IsMonoidal (L.map f)]
    (b : Multiplicative D → Multiplicative D → Γ(Y, ⊤)ˣ) [TauCeti.IsFactorSet b]

/-- Twist the graded direct sums of a diagram of weight functors by a common factor set. -/
@[expose] def gradedFamily : B ⥤ Mon Y.Modules where
  obj P := twistedTotal (L.obj P).onAdditiveWeights b
  map f := twistedTotalMap b (Functor.onAdditiveWeightsMap (L.map f))
  map_id P := by rw [← twistedTotalMap_id]; congr 1; exact L.map_id P
  map_comp f g := by rw [← twistedTotalMap_comp]; congr 1; exact L.map_comp f g

@[simp] theorem gradedFamily_obj (P : B) :
    (gradedFamily L b).obj P = twistedTotal (L.obj P).onAdditiveWeights b := by rfl

@[simp] theorem gradedFamily_map {P Q : B} (f : P ⟶ Q) :
    (gradedFamily L b).map f = twistedTotalMap b (Functor.onAdditiveWeightsMap (L.map f)) := by rfl

/-- Transport in a twisted family restricts on each summand to the original weight map. -/
@[reassoc] theorem ιTwistedTotal_gradedFamily_map_hom {P Q : B} (f : P ⟶ Q) (m : D) :
    ιTwistedTotal (L.obj P).onAdditiveWeights b m ≫ ((gradedFamily L b).map f).hom =
      (L.map f).app ⟨Multiplicative.ofAdd m⟩ ≫ ιTwistedTotal (L.obj Q).onAdditiveWeights b m :=
  ιTwistedTotal_twistedTotalMap_hom b (Functor.onAdditiveWeightsMap (L.map f)) m

end AlgebraicGeometry.Scheme.Modules
