/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Bounds on maps between images of heart objects with a duality pairing -/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift D ℤ] (F : C ⥤ D) [F.Full] [F.CommShift ℤ] (v : TStructure C)
  {X Y : C}

/-- Orthogonality in the source implies vanishing in the target, even
if the functor is not faithful and the target has no t-structure. -/
theorem subsingleton_hom_shift_obj_of_lt
    (a b n : ℤ) [v.IsLE X a] [v.IsGE Y b] (hn : n < b - a) :
    Subsingleton (F.obj X ⟶ (F.obj Y)⟦n⟧) := by
  have := v.isGE_shift Y b n (b - n)
  have : Subsingleton (X ⟶ Y⟦n⟧) :=
    subsingleton_of_forall_eq 0 fun f ↦ v.zero f a (b - n)
  exact ((F.commShiftIso n).app Y).homToEquiv.subsingleton_congr.mp
    (Function.Surjective.subsingleton F.map_surjective)

/-- Negative maps in either direction vanish between two images of
heart objects, including after replacing one by an isomorphic object. -/
theorem subsingleton_hom_shift_of_heart {P : D}
    (hX : v.heart X) (hP : ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P)) (n : ℤ) (hn : n < 0) :
    Subsingleton (F.obj X ⟶ P⟦n⟧) ∧ Subsingleton (P ⟶ (F.obj X)⟦n⟧) := by
  obtain ⟨Z, hZ, ⟨i⟩⟩ := hP
  obtain ⟨h₁, h₂⟩ := (v.mem_heart_iff X).mp hX
  obtain ⟨h₃, h₄⟩ := (v.mem_heart_iff Z).mp hZ
  exact ⟨((shiftFunctor D n).mapIso i).homToEquiv.subsingleton_congr.mp
      (F.subsingleton_hom_shift_obj_of_lt v 0 0 n (by lia)),
    i.homFromEquiv.subsingleton_congr.mp
      (F.subsingleton_hom_shift_obj_of_lt v 0 0 n (by lia))⟩

/-- For images of heart objects, a Serre duality pairing of degree `d`
bounds maps in the opposite direction. Only shifts above `d` require
duality, and the second object may be given up to isomorphism. -/
theorem subsingleton_hom_shift_of_heart_of_duality [Preadditive D]
    {k : Type*} [CommSemiring k] [CategoryTheory.Linear k D] {P : D} {d : ℤ}
    (hX : v.heart X) (hP : ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P))
    (e : ∀ n : ℤ, d < n → (F.obj X ⟶ P⟦n⟧) ≃ₗ[k] Module.Dual k (P ⟶ (F.obj X)⟦d - n⟧))
    (n : ℤ) (hn : n < 0 ∨ d < n) :
    Subsingleton (F.obj X ⟶ P⟦n⟧) := by
  rcases hn with hn | hn
  · exact (F.subsingleton_hom_shift_of_heart v hX hP n hn).1
  · have := (F.subsingleton_hom_shift_of_heart v hX hP (d - n) (by lia)).2
    exact (e n hn).injective.subsingleton

end CategoryTheory.Functor
