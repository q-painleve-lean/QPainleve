/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import QPainleve.Algebra.Module.Filtration.Shift

/-!
# Universal filtrations
-/

public noncomputable section

open CategoryTheory QPainleve

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} {I : Type*}

/-- Decreasing quasicoherent steps with universally injective inclusions and
exhaustion after every pullback. -/
structure ExhaustiveSteps {M : Y.Modules} (U : I → ℤ → Subobject M) : Prop where
  quasi : ∀ i n, (U i n : Y.Modules).IsQuasicoherent
  antitone : ∀ i, Antitone (U i)
  injective : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i n, Mono ((pullback f).map (U i n).arrow)
  exhaustive : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i, (⨆ n, pulled f (U i n)) = ⊤

/-- Universal exhaustiveness includes exhaustiveness on the original scheme. -/
theorem ExhaustiveSteps.iSup_eq_top {M : Y.Modules}
    {U : I → ℤ → Subobject M}
    (h : ExhaustiveSteps U) (i : I) : ⨆ n, U i n = ⊤ := by
  have he := h.exhaustive (𝟙 Y) i
  apply_fun Subobject.mapIsoToOrderIso ((pullbackId Y).app M) at he
  rw [OrderIso.map_iSup, OrderIso.map_top] at he
  simpa only [Subobject.mapIsoToOrderIso_apply, Iso.app_hom, pulled_id] using he

theorem ExhaustiveSteps.shift {M : Y.Modules} {U : I → ℤ → Subobject M}
    (hu : ExhaustiveSteps U) (h : I → ℤ) : ExhaustiveSteps (shiftSteps h U) where
  quasi i n := by simpa only [shiftSteps_apply] using hu.quasi i (n + h i)
  antitone i j k he := by
    simpa only [shiftSteps_apply] using hu.antitone i (add_le_add_left he (h i))
  injective f i n := by
    rw [shiftSteps_apply]
    exact hu.injective f i (n + h i)
  exhaustive f i := by
    simp only [shiftSteps_apply]
    refine (Equiv.iSup_comp (g := fun n ↦ pulled f (U i n)) (Equiv.addRight (h i))).trans ?_
    exact hu.exhaustive f i

variable {M : Y.Modules}

/-- The steps remain exhaustive and universally injective after base change. -/
theorem ExhaustiveSteps.baseChange {U : I → ℤ → Subobject M}
    (h : ExhaustiveSteps U) (f : T ⟶ Y) : ExhaustiveSteps (fun i n ↦ pulled f (U i n)) where
  quasi i n := by
    have hq := h.quasi i n
    exact isQuasicoherent_pulled f _ (h.injective f i n)
  antitone i := (pulled_mono f).comp_antitone (h.antitone i)
  injective g i n := mono_pulled_arrow g f _ (h.injective (g ≫ f) i n)
  exhaustive g i := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [OrderIso.map_iSup, OrderIso.map_top, ← h.exhaustive (g ≫ f) i]
    exact iSup_congr fun n ↦ pulled_comp g f (U i n)

theorem ExhaustiveSteps.mapIso {M N : Y.Modules} (e : M ≅ N) {V : I → ℤ → Subobject M}
    (h : ExhaustiveSteps V) : ExhaustiveSteps (fun i n ↦ Subobject.mapIsoToOrderIso e (V i n)) where
  quasi i n := (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (Subobject.mapIsoToOrderIsoObjIso e _)
    (h.quasi i n)
  antitone i := (Subobject.mapIsoToOrderIso e).monotone.comp_antitone (h.antitone i)
  injective f i n := mono_stepIso e _ f (h.injective f i n)
  exhaustive f i := by
    simp only [pulled_mapIso, ← OrderIso.map_iSup, h.exhaustive, map_top]

/-- Decreasing quasicoherent steps with universally injective inclusions and
exhaustiveness and separation after every pullback. -/
structure StepConditions {M : Y.Modules} (U : I → ℤ → Subobject M) : Prop
    extends ExhaustiveSteps U where
  separated : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i, (⨅ n, pulled f (U i n)) = ⊥

theorem StepConditions.shift {M : Y.Modules} {U : I → ℤ → Subobject M}
    (hu : StepConditions U) (h : I → ℤ) : StepConditions (shiftSteps h U) where
  __ := hu.toExhaustiveSteps.shift h
  separated f i := by
    simp only [shiftSteps_apply]
    refine (Equiv.iInf_comp (g := fun n ↦ pulled f (U i n)) (Equiv.addRight (h i))).trans ?_
    exact hu.separated f i

/-- Universal filtrations remain universal over any new base. The arbitrary unions
and intersections in exhaustiveness and separatedness are computed after both changes. -/
theorem StepConditions.baseChange {U : I → ℤ → Subobject M}
    (h : StepConditions U) (f : T ⟶ Y) : StepConditions (fun i n ↦ pulled f (U i n)) where
  __ := h.toExhaustiveSteps.baseChange f
  separated g i := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [pulled_comp_iInf, OrderIso.map_bot, h.separated]

theorem StepConditions.mapIso {M N : Y.Modules} (e : M ≅ N) {V : I → ℤ → Subobject M}
    (h : StepConditions V) : StepConditions (fun i n ↦ Subobject.mapIsoToOrderIso e (V i n)) where
  __ := h.toExhaustiveSteps.mapIso e
  separated f i := by
    simp only [pulled_mapIso, ← OrderIso.map_iInf, h.separated, map_bot]

end AlgebraicGeometry.Scheme.Modules.Filtration
