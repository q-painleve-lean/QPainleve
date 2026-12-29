/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.Filtration

/-! # The surviving degree of an exceptional quotient -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open CategoryTheory.MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π

private theorem vanishing_criterion (m : ℤ) (P : ℕ → Prop)
    (hall : (∀ q, P q) ↔ m = 1)
    (hv : ∀ q, (q = 0 → 0 < m) → (q = 1 → m ≤ 1) → P q) (q : ℕ) :
    P q ↔ (q = 0 → 0 < m) ∧ (q = 1 → m ≤ 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ hv q h.1 h.2⟩
  by_contra! hbad
  suffices m = 1 by omega
  apply hall.mp
  intro n
  by_cases hn : n = q
  · exact hn.symm ▸ h
  · exact hv n (by omega) (by omega)

/-- For the restriction quotient of the twist by `mE`, degree zero survives
exactly for `m ≤ 0` and degree one exactly for `2 ≤ m`. All other higher direct
images vanish. -/
theorem isZero_higherDirectImage_pointBlowup_exceptional_quotient_iff
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m)
    (q : ℕ) :
    IsZero (((π).higherDirectImage q).obj (M.obj ⊗ (E).pushforwardSubscheme)) ↔
      (q = 0 → 0 < m) ∧ (q = 1 → m ≤ 1) := by
  refine vanishing_criterion m
    (fun n ↦ IsZero (((π).higherDirectImage n).obj (M.obj ⊗ (E).pushforwardSubscheme))) ?_ ?_ q
  · let := HasDerivedCategory.standard X.Modules
    let := HasDerivedCategory.standard (Y).Modules
    exact ((pushforward π).isZero_rightDerivedFunctor_singleFunctor_obj_iff _).symm.trans
      (isZero_totalDirectImage_pointBlowup_exceptional_quotient_iff hp hdim a m M hM)
  intro n h₀ h₁
  let b := Pi.basisFun (X.residueField p) (Fin 2)
  refine isZero_higherDirectImage_pointBlowup_exceptional_quotient_of_subsingleton
    hp hdim a m M hM n ?_
  match n with
  | 0 =>
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      (neg_lt_zero.mpr (h₀ rfl)) b
  | 1 =>
    exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := -m) (q := 1)
      (by rw [Fintype.card_fin]; omega) (by decide)
  | n + 2 =>
    exact b.subsingleton_cohomology_proj_of_card_le _ (n + 2) (by rw [Fintype.card_fin]; omega)

end AlgebraicGeometry.Scheme.IdealSheafData
