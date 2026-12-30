/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Orthogonal
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Shift

/-! # Finiteness tests via trace duality -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    {k : Type*} [CommSemiring k] [Linear k C] {F P E X : C} {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k} (hX : hasTraceDuality τ X)
    {s : F ⟶ P} (hs : ∀ i : ℤ, Function.Bijective (fun g : P ⟶ X⟦i⟧ ↦ s ≫ g))

include hX hs in
/-- Boundedness against the trace target can be tested from any source
which agrees with the trace source on all maps to shifts of X. -/
theorem finite_support_hom_shift_iff_of_bijective_precomp
    [∀ n : ℤ, Module.Projective k (P ⟶ X⟦n⟧)] :
    Set.Finite {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)} ↔
      Set.Finite {n : ℤ | Nontrivial (F ⟶ X⟦n⟧)} := by
  let e := Equiv.subLeft d
  have he : {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)} =
      e ⁻¹' {n : ℤ | Nontrivial (F ⟶ X⟦n⟧)} := by
    ext n
    change Nontrivial _ ↔ Nontrivial (F ⟶ X⟦d - n⟧)
    rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
      hX.subsingleton_hom_shift_iff n, (Equiv.ofBijective _ (hs (d - n))).subsingleton_congr]
  rw [he]
  exact ⟨fun h ↦ h.of_preimage e.surjective, fun h ↦ h.preimage e.injective.injOn⟩

include hX in
/-- Complementary degrees have equivalent finiteness conditions. -/
theorem finite_hom_shift_iff_of_bijective_precomp (n : ℤ)
    [(shiftFunctor C (d - n)).Additive] [(shiftFunctor C (d - n)).Linear k]
    [Module.Free k (P ⟶ X⟦d - n⟧)]
    (h : Function.Bijective (fun g : P ⟶ X⟦d - n⟧ ↦ s ≫ g)) :
    Module.Finite k (X ⟶ E⟦n⟧) ↔ Module.Finite k (F ⟶ X⟦d - n⟧) :=
  (Module.Finite.equiv_iff (hX.homShiftEquivDual n)).trans <|
    (Module.finite_dual_iff k).trans (Module.Finite.equiv_iff
      (LinearEquiv.ofBijective (Linear.leftComp k _ s) h))

end CategoryTheory.Linear.hasTraceDuality
