/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Step
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# Intersections of prescribed rank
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

/-- The window conditions at variable Euler constant. -/
def AllWindows [Fintype I] {M : Y.Modules} (e : ℤ) (d : I → ℤ)
    (U : I → ℤ → Subobject M) : Prop :=
  ∀ t : I → ℤ, Window (e - t ⬝ᵥ d) (fun i ↦ U i (t i))

/-- The window test at each multi-index characterizes the numerical conditions. -/
theorem allWindows_iff [Fintype I] {M : Y.Modules} {e : ℤ} {d : I → ℤ}
    {U : I → ℤ → Subobject M} :
    AllWindows e d U ↔ ∀ t : I → ℤ, Window (e - t ⬝ᵥ d) (fun i ↦ U i (t i)) := Iff.rfl

theorem AllWindows.shift_iff [Fintype I] {M : Y.Modules} {U : I → ℤ → Subobject M}
    {d : I → ℤ} {e : ℤ} (h : I → ℤ) :
    AllWindows (e - h ⬝ᵥ d) d (shiftSteps h U) ↔ AllWindows e d U := by
  rw [allWindows_iff, allWindows_iff]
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

/-- The window intersection on the base vanishes in negative degree. -/
theorem iInf_eq_bot (h : Window k U) (hn : k < 0) : (⨅ i, U i) = ⊥ := by
  have hb := h.vanish hn (𝟙 Y)
  apply_fun Subobject.mapIsoToOrderIso ((pullbackId Y).app M) at hb
  rw [OrderIso.map_iInf, OrderIso.map_bot] at hb
  simpa only [Subobject.mapIsoToOrderIso_apply, Iso.app_hom, pulled_id] using hb

/-- The window inclusion of nonzero Euler characteristic remains monic
under arbitrary pullbacks. The negative window vanishes already on the base. -/
theorem injective_of_ne_zero (h : Window k U) (hk : k ≠ 0) (f : T ⟶ Y) :
    Mono ((pullback f).map (⨅ i, U i).arrow) := by
  rcases hk.lt_or_gt with hn | hp
  · rw [h.iInf_eq_bot hn]
    exact Limits.mono_of_source_iso_zero _
      ((pullback f).mapIso Subobject.botCoeIsoZero ≪≫ Functor.mapZeroObject _)
  · exact h.injective hp f

/-- For nonzero Euler characteristic, identify the pulled back module of sections
with the intersection recomputed on the new base. -/
def comparisonIso (h : Window k U) (hk : k ≠ 0) (f : T ⟶ Y) :
    (pullback f).obj (⨅ i, U i : Subobject M) ≅
      (⨅ i, pulled f (U i) : Subobject ((pullback f).obj M)) :=
  pulledIso f _ (h.injective_of_ne_zero hk f) ≪≫
    Subobject.isoOfEq _ _ (h.comparison_of_ne_zero hk f)

/-- The comparison of modules of sections respects the ambient inclusion. -/
@[reassoc (attr := simp)]
theorem comparisonIso_hom_arrow (h : Window k U) (hk : k ≠ 0) (f : T ⟶ Y) :
    (h.comparisonIso hk f).hom ≫ (⨅ i, pulled f (U i)).arrow =
      (pullback f).map (⨅ i, U i).arrow := by
  simp [comparisonIso]

/-- All window conditions persist under arbitrary base change. For Euler characteristic
zero the new window is defined by the new intersection alone. -/
theorem baseChange (h : Window k U) (f : T ⟶ Y) :
    Window k (fun i ↦ pulled f (U i)) where
  fixedRank hk :=
    (isVectorBundleOfRank T k.toNat).prop_of_iso (h.comparisonIso hk.ne' f)
      (isVectorBundleOfRank_pullback f (M := (⨅ i, U i : Subobject M)) (h.fixedRank hk))
  injective hk _ g := by
    rw [← h.comparison hk f]
    exact mono_pulled_arrow g f _ (h.injective hk (g ≫ f))
  comparison hk _ g := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [← h.comparison hk f, pulled_comp_iInf]
    exact (pulled_comp g f _).trans (h.comparison hk _)
  vanish hk _ g := by
    apply (Subobject.mapIsoToOrderIso ((pullbackComp g f).app M)).injective
    rw [pulled_comp_iInf, OrderIso.map_bot, h.vanish hk]

/-- The comparison of nonzero windows is unital. -/
theorem comparisonIso_id (h : Window k U) (hk : k ≠ 0) :
    h.comparisonIso hk (𝟙 Y) ≪≫ pulledIdInfIso U = (pullbackId Y).app (⨅ i, U i : Subobject M) := by
  apply Iso.ext
  apply (cancel_mono (⨅ i, U i).arrow).mp
  rw [Iso.trans_hom, Category.assoc, pulledIdInfIso_hom_arrow, comparisonIso_hom_arrow_assoc]
  exact (pullbackId Y).hom.naturality (⨅ i, U i).arrow

/-- Comparing nonzero windows in two stages agrees with comparing along the composite. -/
theorem comparisonIso_comp (h : Window k U) (hk : k ≠ 0) (g : S ⟶ T) (f : T ⟶ Y) :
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

/-- Base change preserves all the rank conditions at once. -/
theorem AllWindows.baseChange [Fintype I] {e : ℤ} {d : I → ℤ} {U : I → ℤ → Subobject M}
    (h : AllWindows e d U) (f : T ⟶ Y) : AllWindows e d (fun i n ↦ pulled f (U i n)) :=
  allWindows_iff.mpr fun t ↦ (allWindows_iff.mp h t).baseChange f

end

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
