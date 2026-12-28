/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import QPainleve.Algebra.Module.Filtration.Shift

/-!
# Universal filtrations and intersections of prescribed rank
-/

public noncomputable section

open CategoryTheory QPainleve

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T S : Scheme.{u}} {I : Type*}

/-- Rank and base change in positive degree, universal vanishing in negative degree.
At zero there is no condition on the recomputed intersection. -/
structure Window {M : Y.Modules} (k : ℤ) (U : I → Subobject M) : Prop where
  fixedRank : 0 < k → isVectorBundleOfRank Y k.toNat (⨅ i, U i : Subobject M)
  injective : 0 < k → ∀ {T : Scheme.{u}} (f : T ⟶ Y), Mono ((pullback f).map (⨅ i, U i).arrow)
  comparison : 0 < k → ∀ {T : Scheme.{u}} (f : T ⟶ Y),
    pulled f (⨅ i, U i) = ⨅ i, pulled f (U i)
  vanish : k < 0 → ∀ {T : Scheme.{u}} (f : T ⟶ Y), (⨅ i, pulled f (U i)) = ⊥

/-- Decreasing quasicoherent steps with universally injective inclusions and
exhaustiveness and separation after every pullback. -/
structure StepConditions {M : Y.Modules} (U : I → ℤ → Subobject M) : Prop where
  quasi : ∀ i n, (U i n : Y.Modules).IsQuasicoherent
  antitone : ∀ i, Antitone (U i)
  injective : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i n, Mono ((pullback f).map (U i n).arrow)
  exhaustive : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i, (⨆ n, pulled f (U i n)) = ⊤
  separated : ∀ {T : Scheme.{u}} (f : T ⟶ Y) i, (⨅ n, pulled f (U i n)) = ⊥

/-- The window conditions at variable Euler constant. -/
@[expose] def AllWindows [Fintype I] {M : Y.Modules} (e : ℤ) (d : I → ℤ)
    (U : I → ℤ → Subobject M) : Prop :=
  ∀ t : I → ℤ, Window (e - t ⬝ᵥ d) (fun i ↦ U i (t i))

theorem StepConditions.shift {M : Y.Modules} {U : I → ℤ → Subobject M}
    (hu : StepConditions U) (h : I → ℤ) : StepConditions (shiftSteps h U) where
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
  separated f i := by
    simp only [shiftSteps_apply]
    refine (Equiv.iInf_comp (g := fun n ↦ pulled f (U i n)) (Equiv.addRight (h i))).trans ?_
    exact hu.separated f i

theorem AllWindows.shift_iff [Fintype I] {M : Y.Modules} {U : I → ℤ → Subobject M}
    {d : I → ℤ} {e : ℤ} (h : I → ℤ) :
    AllWindows (e - h ⬝ᵥ d) d (shiftSteps h U) ↔ AllWindows e d U := by
  unfold AllWindows
  refine Iff.trans ?_ (Equiv.addRight h).surjective.forall.symm
  simp only [Equiv.coe_addRight, shiftSteps_apply, Pi.add_apply, add_dotProduct, sub_sub,
    add_comm (h ⬝ᵥ d)]

section

variable {M : Y.Modules}

namespace Window

variable {k : ℤ} {U : I → Subobject M}

/-- The recomputed intersection agrees with the image of the original intersection
for nonzero Euler characteristic. For a negative characteristic this follows by
monotonicity and vanishing. -/
theorem comparison_of_ne_zero (h : Window k U) (hk : k ≠ 0) (f : T ⟶ Y) :
    pulled f (⨅ i, U i) = ⨅ i, pulled f (U i) := by
  rcases hk.lt_or_gt with hn | hp
  · refine le_antisymm (le_iInf fun i ↦ pulled_mono f (iInf_le U i)) ?_
    rw [h.vanish hn f]
    exact bot_le
  · exact h.comparison hp f

/-- For positive Euler characteristic, identify the pulled back module of sections
with the intersection recomputed on the new base. -/
def comparisonIso (h : Window k U) (hk : 0 < k) (f : T ⟶ Y) :
    (pullback f).obj (⨅ i, U i : Subobject M) ≅
      (⨅ i, pulled f (U i) : Subobject ((pullback f).obj M)) :=
  pulledIso f _ (h.injective hk f) ≪≫ Subobject.isoOfEq _ _ (h.comparison hk f)

/-- The comparison of modules of sections respects the ambient inclusion. -/
@[reassoc (attr := simp)]
theorem comparisonIso_hom_arrow (h : Window k U) (hk : 0 < k) (f : T ⟶ Y) :
    (h.comparisonIso hk f).hom ≫ (⨅ i, pulled f (U i)).arrow =
      (pullback f).map (⨅ i, U i).arrow := by
  simp [comparisonIso]

/-- All window conditions persist under arbitrary base change. For Euler characteristic
zero the new window is defined by the new intersection alone. -/
theorem baseChange (h : Window k U) (f : T ⟶ Y) :
    Window k (fun i ↦ pulled f (U i)) where
  fixedRank hk :=
    (isVectorBundleOfRank T k.toNat).prop_of_iso (h.comparisonIso hk f)
      (isVectorBundleOfRank_pullback f (M := (⨅ i, U i : Subobject M)) (h.fixedRank hk))
  injective hk _ g := by
    rw [← h.comparison hk f]
    exact mono_pulled_arrow g f _ (h.injective hk (g ≫ f))
  comparison hk _ g := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [← h.comparison hk f, pulled_comp, pulled_comp_iInf, h.comparison hk]
  vanish hk _ g := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [pulled_comp_iInf, OrderIso.map_bot, h.vanish hk]

/-- The comparison of positive windows is unital. -/
theorem comparisonIso_id (h : Window k U) (hk : 0 < k) :
    h.comparisonIso hk (𝟙 Y) ≪≫ pulledIdInfIso U = (pullbackId Y).app (⨅ i, U i : Subobject M) := by
  apply Iso.ext
  apply (cancel_mono (⨅ i, U i).arrow).mp
  rw [Iso.trans_hom, Category.assoc, pulledIdInfIso_hom_arrow, comparisonIso_hom_arrow_assoc]
  exact (pullbackId Y).hom.naturality (⨅ i, U i).arrow

/-- Comparing positive windows in two stages agrees with comparing along the composite. -/
theorem comparisonIso_comp (h : Window k U) (hk : 0 < k) (g : S ⟶ T) (f : T ⟶ Y) :
    (pullback g).mapIso (h.comparisonIso hk f) ≪≫
      (h.baseChange f).comparisonIso hk g ≪≫ pulledCompInfIso g f U =
        (pullbackComp g f).app (⨅ i, U i : Subobject M) ≪≫ h.comparisonIso hk (g ≫ f) := by
  apply Iso.ext
  apply (cancel_mono (⨅ i, pulled (g ≫ f) (U i)).arrow).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, pulledCompInfIso_hom_arrow,
    comparisonIso_hom_arrow, comparisonIso_hom_arrow_assoc]
  rw [← Functor.map_comp_assoc, comparisonIso_hom_arrow]
  exact (pullbackComp g f).hom.naturality (⨅ i, U i).arrow

end Window

/-- Universal filtrations remain universal over any new base. The arbitrary unions
and intersections in exhaustiveness and separatedness are computed after both changes. -/
theorem StepConditions.baseChange {U : I → ℤ → Subobject M}
    (h : StepConditions U) (f : T ⟶ Y) : StepConditions (fun i n ↦ pulled f (U i n)) where
  quasi i n := by
    have hq := h.quasi i n
    have hm := h.injective f i n
    exact (SheafOfModules.isQuasicoherent T.ringCatSheaf).prop_of_iso
      (pulledIso f _ hm)
      (isQuasicoherent_pullback f _)
  antitone i := (pulled_mono f).comp_antitone (h.antitone i)
  injective g i n := mono_pulled_arrow g f _ (h.injective (g ≫ f) i n)
  exhaustive g i := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [OrderIso.map_iSup, OrderIso.map_top, ← h.exhaustive (g ≫ f) i]
    exact iSup_congr fun n ↦ pulled_comp g f (U i n)
  separated g i := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [pulled_comp_iInf, OrderIso.map_bot, h.separated]

/-- Base change preserves all the rank conditions at once. -/
theorem AllWindows.baseChange [Fintype I] {e : ℤ} {d : I → ℤ} {U : I → ℤ → Subobject M}
    (h : AllWindows e d U) (f : T ⟶ Y) : AllWindows e d (fun i n ↦ pulled f (U i n)) :=
  fun t ↦ (h t).baseChange f

end

theorem StepConditions.mapIso {M N : Y.Modules} (e : M ≅ N) {V : I → ℤ → Subobject M}
    (h : StepConditions V) : StepConditions (fun i n ↦ Subobject.mapIsoToOrderIso e (V i n)) where
  quasi i n := (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (Subobject.mapIsoToOrderIsoObjIso e _)
    (h.quasi i n)
  antitone i := (Subobject.mapIsoToOrderIso e).monotone.comp_antitone (h.antitone i)
  injective f i n := mono_stepIso e _ f (h.injective f i n)
  exhaustive f i := by
    simp only [pulled_mapIso, ← OrderIso.map_iSup, h.exhaustive, map_top]
  separated f i := by
    simp only [pulled_mapIso, ← OrderIso.map_iInf, h.separated, map_bot]

variable {M N : Y.Modules} (e : M ≅ N)
local notation "E" => Subobject.mapIsoToOrderIso e

theorem Window.mapIso {k : ℤ} {V : I → Subobject M}
    (h : Window k V) : Window k (fun i ↦ (E) (V i)) where
  fixedRank hk := by
    rw [← OrderIso.map_iInf]
    exact (isVectorBundleOfRank Y k.toNat).prop_of_iso
      (Subobject.mapIsoToOrderIsoObjIso e _) (h.fixedRank hk)
  injective hk _ f := by
    rw [← OrderIso.map_iInf]
    exact mono_stepIso e _ f (h.injective hk f)
  comparison hk _ f := by
    simp only [← OrderIso.map_iInf, pulled_mapIso, h.comparison hk]
  vanish hk _ f := by
    simp only [pulled_mapIso, ← OrderIso.map_iInf, h.vanish hk, map_bot]

end AlgebraicGeometry.Scheme.Modules.Filtration
