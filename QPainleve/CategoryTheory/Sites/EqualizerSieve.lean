/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed
public import Mathlib.CategoryTheory.Sites.LocallyInjective

/-! # Equalizer sieves and local injectivity -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Presheaf

variable {C D : Type*} [Category* C] [Category* D] {FD : D → D → Type*}
    {CD : D → Type*} [∀ A B, FunLike (FD A B) (CD A) (CD B)] [ConcreteCategory D FD]
    {F G : Cᵒᵖ ⥤ D} {J : GrothendieckTopology C} {X Y : Cᵒᵖ}

/-- Restricting both sections pulls back their equalizer sieve. -/
theorem pullback_equalizerSieve (x y : ToType (F.obj X)) (f : X ⟶ Y) :
    (equalizerSieve x y).pullback f.unop = equalizerSieve (F.map f x) (F.map f y) := by
  ext Z g
  simp [Sieve.pullback]

/-- Equality in a separated presheaf is local on every test object. -/
theorem isClosed_equalizerSieve (hF : Presieve.IsSeparated J (F ⋙ forget D))
    (x y : ToType (F.obj X)) : J.IsClosed (equalizerSieve x y) := by
  intro Y f hf
  rw [GrothendieckTopology.covers_iff, ← Quiver.Hom.unop_op f, pullback_equalizerSieve] at hf
  exact (hF _ hf).ext fun _ _ he ↦ he

/-- A locally injective map preserves and reflects local equality, with
no separatedness assumption on either presheaf. -/
theorem close_equalizerSieve_app (p : F ⟶ G) [IsLocallyInjective J p]
    (x y : ToType (F.obj X)) :
    J.close (equalizerSieve (p.app X x) (p.app X y)) = J.close (equalizerSieve x y) := by
  refine le_antisymm ?_ (J.monotone_close ?_)
  · intro Y f hf
    change J.Covers (equalizerSieve (p.app X x) (p.app X y)) f at hf
    change J.Covers (equalizerSieve x y) f
    rw [GrothendieckTopology.covers_iff, ← Quiver.Hom.unop_op f, pullback_equalizerSieve] at hf ⊢
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at hf
    exact equalizerSieve_mem_of_equalizerSieve_app_mem J p _ _ hf
  · intro Y f hf
    change G.map f.op (p.app X x) = G.map f.op (p.app X y)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact congrArg (p.app _) hf

/-- Under a locally injective morphism into a separated presheaf, the
equalizer sieve of the images is the closure of the original sieve. -/
theorem close_equalizerSieve (p : F ⟶ G) [IsLocallyInjective J p]
    (hG : Presieve.IsSeparated J (G ⋙ forget D)) (x y : ToType (F.obj X)) :
    J.close (equalizerSieve x y) = equalizerSieve (p.app X x) (p.app X y) := by
  rw [← close_equalizerSieve_app (J := J) p x y]
  exact J.close_eq_self_of_isClosed (isClosed_equalizerSieve hG _ _)

end CategoryTheory.Presheaf
