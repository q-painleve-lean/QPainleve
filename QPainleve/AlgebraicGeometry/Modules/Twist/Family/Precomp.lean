/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Basic

/-!
# Restriction of weight diagrams

A diagram can be restricted along any functor on the parameter categories.
In particular, one can pull weights on torsors back to torsors with a map.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.WeightDiagram

universe u

variable {B C : Type*} [Category* B] [Category* C] {S : C ⥤ Scheme.{u}}
    {M : Type*} [AddMonoid M] (D : WeightDiagram S M) {X Y Z : C}

/-- The identity comparison for any representative of the identity. -/
theorem map_id' (f : X ⟶ X) (h : f = 𝟙 X) (m : M) :
    (D.map f).app ⟨m⟩ ≫ (pullbackCongr (show S.map f = 𝟙 _ by rw [h, S.map_id])).hom.app
      ((D.weight X).obj ⟨m⟩) ≫ (pullbackId _).hom.app ((D.weight X).obj ⟨m⟩) = 𝟙 _ := by
  subst f
  exact D.map_id X m

/-- The transition for any chosen representative of a composite. -/
theorem map_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) (m : M) :
    (D.map k).app ⟨m⟩ ≫
      (pullbackCongr (show S.map f ≫ S.map g = S.map k by rw [← S.map_comp, h])).inv.app
        ((D.weight Z).obj ⟨m⟩) ≫
      (pullbackComp (S.map f) (S.map g)).inv.app ((D.weight Z).obj ⟨m⟩) =
        (D.map f).app ⟨m⟩ ≫ (pullback (S.map f)).map ((D.map g).app ⟨m⟩) := by
  subst k
  exact D.map_comp f g m

/-- Restriction of a weight diagram. -/
@[expose, simps weight map]
def precomp (K : B ⥤ C) : WeightDiagram (K ⋙ S) M where
  weight X := D.weight (K.obj X)
  map f := D.map (K.map f)
  map_id X m := D.map_id' _ (K.map_id X) m
  map_comp f g m := D.map_comp' _ _ _ (K.map_comp f g).symm m

instance (K : B ⥤ C) {U V : B} (f : U ⟶ V) [IsIso (D.map (K.map f))] :
    IsIso ((D.precomp K).map f) := inferInstanceAs (IsIso (D.map (K.map f)))

end AlgebraicGeometry.Scheme.Modules.WeightDiagram
