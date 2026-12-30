/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Orthogonal
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Shift
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Basis

/-! # Single-degree coevaluation from the covariant test -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.ObjectProperty

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

section

variable
    {k : Type*} [CommSemiring k] [Linear k C] {F P E : C} {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k} {T : Triangle C}
    (hX : hasTraceDuality τ T.obj₂)
    (hT : T ∈ distTriang _) (hB : (singleton E).triangEnvelope.leftOrthogonal T.obj₁)
    {s : F ⟶ P}
    (n : ℤ) [(shiftFunctor C (d - n)).Linear k]
    (hs : Function.Bijective (fun g : P ⟶ T.obj₂⟦d - n⟧ ↦ s ≫ g))

include hX hT hB hs

/-- The arrow out of the input identifies the dual of maps from F with the maps
out of the last term. This only uses the fiber condition. -/
def coevaluationHomEquivDual :
    (T.obj₃ ⟶ E⟦n⟧) ≃ₗ[k] Module.Dual k (F ⟶ T.obj₂⟦d - n⟧) :=
  let a := LinearEquiv.ofBijective (leftComp k _ T.mor₂)
    ((leftOrthogonal_obj₁_iff_bijective_precomp hT E).mp hB n)
  let b := LinearEquiv.ofBijective (leftComp k _ s) hs
  (a.trans (hX.homShiftEquivDual n)).trans b.symm.dualMap

@[simp] theorem coevaluationHomEquivDual_apply_comp
    (f : T.obj₃ ⟶ E⟦n⟧)
    (g : P ⟶ T.obj₂⟦d - n⟧) :
    hX.coevaluationHomEquivDual hT hB n hs f (s ≫ g) =
      τ (g ≫ (T.mor₂ ≫ f)⟦d - n⟧' ≫
        (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) := by
  let b := LinearEquiv.ofBijective (leftComp k _ s) hs
  change hX.homShiftEquivDual n (T.mor₂ ≫ f) (b.symm (b g)) = _
  rw [LinearEquiv.symm_apply_apply, homShiftEquivDual_apply]

@[simp] theorem trace_apply_coevaluationHomEquivDual_symm
    (φ : Module.Dual k (F ⟶ T.obj₂⟦d - n⟧))
    (g : P ⟶ T.obj₂⟦d - n⟧) :
    τ (g ≫ T.mor₂⟦d - n⟧' ≫ ((hX.coevaluationHomEquivDual hT hB n hs).symm φ)⟦d - n⟧' ≫
      (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) = φ (s ≫ g) := by
  rw [← Category.assoc (T.mor₂⟦d - n⟧'), ← Functor.map_comp,
    ← hX.coevaluationHomEquivDual_apply_comp hT hB n hs, LinearEquiv.apply_symm_apply]

end

variable
    {k : Type*} [CommSemiring k] [StrongRankCondition k] [Linear k C] {F P E : C} {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k} {T : Triangle C}
    (hX : hasTraceDuality τ T.obj₂)
    (hT : T ∈ distTriang _) (hB : (singleton E).triangEnvelope.leftOrthogonal T.obj₁)
    {s : F ⟶ P}
    (hs : ∀ i : ℤ, Function.Bijective (fun g : P ⟶ T.obj₂⟦i⟧ ↦ s ≫ g))

include hX hT hB hs in
/-- If the covariant test is concentrated in one degree, the last term is a sum
of shifts in complementary degree, with multiplicity given by the test. -/
theorem nonempty_iso_biproduct_shift_of_coevaluation
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Surjective (algebraMap k (End E)))
    (hY : (singleton E).triangEnvelope T.obj₃)
    (m : ℤ) [(shiftFunctor C (d - m)).Linear k] [(shiftFunctor C m).Linear k]
    [Module.Free k (P ⟶ T.obj₂⟦m⟧)]
    (hv : ∀ i : ℤ, i ≠ m → Subsingleton (F ⟶ T.obj₂⟦i⟧))
    (hf : Module.Finite k (F ⟶ T.obj₂⟦m⟧)) :
    Nonempty (T.obj₃ ≅ ⨁ fun _ : Fin (Module.finrank k (F ⟶ T.obj₂⟦m⟧)) ↦ E⟦d - m⟧) := by
  have : (shiftFunctor C (d - (d - m))).Linear k := by rwa [sub_sub_cancel]
  let a := hX.coevaluationHomEquivDual hT hB (d - m) (hs _)
  have := Module.Free.of_equiv (LinearEquiv.ofBijective (leftComp k _ s) (hs m))
  rw [sub_sub_cancel] at a
  let e := a.trans (Module.finBasis k (F ⟶ T.obj₂⟦m⟧)).toDualEquiv.symm
  have := Module.Free.of_equiv e.symm
  refine nonempty_iso_biproduct_shift_of_finrank_eq ho hEnd hY ?_
    ((Module.Finite.equiv_iff e).mpr hf) e.finrank_eq
  intro i hi
  have := (Equiv.ofBijective _ (hs (d - i))).subsingleton_congr.mpr (hv _ (by lia))
  let b := Equiv.ofBijective _ ((leftOrthogonal_obj₁_iff_bijective_precomp hT E).mp hB i)
  exact b.subsingleton_congr.mpr ((hX.subsingleton_hom_shift_iff i).mpr this)

end CategoryTheory.Linear.hasTraceDuality
