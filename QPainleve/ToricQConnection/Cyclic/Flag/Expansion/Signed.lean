/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Refinement
import QPainleve.Logic.Equiv

/-!
# Ordered ray refinements in global degrees

The expansion at infinity reads the local flag one period later and
uses reciprocal labels. The test on the row uses the same global
degree and labels on both charts.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus Module Module.Basis

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

open Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {b : Basis (Fin 2) ℤ N} {hb : b.orientation = o} {w : N}
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommGroup W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} {P : ℤ → Submodule R W}
    (hw : IsPrimitive w) (hm : 0 < m) (hy : b.repr w 1 = a)
    (hP : IsRayEquivariant (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P)
    (ha : P 1 ≤ P 0) (hsp : span R⸨X⸩ (Set.range f) = ⊤)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

variable (i : Fin 2)
local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
local notation "p" => ite (i = 0) q q⁻¹
local notation "offset" => ite (i = 0) (0 : ℤ) (m : ℤ)
local notation "cut" => L.toSubmodule.restrictScalars R

include hw hm hy hP ha hsp in
/-- A spanning expansion realizes an entire ordered row by a unique cyclic
flag exactly when its refinement has the prescribed boundary action.
Only the preimage at global degree zero needs to be specified. -/
theorem isRayScalarFlag_iff_existsUnique_expansionStep
    (hx : b.repr w 0 = (m : ℤ) * ε)
    (hF : ∀ c : R⸨X⸩, ∀ u, F (c • u) = rescale p c • F u)
    (hf : f ∈ B.intertwiners (ofRescale hF (s := ε) (by split <;> simp)))
    (he : (if i = 0 then cut else coordinate R M • cut).comap f = P 0)
    (t : Fin r → Rˣ) (d : Fin r → ℕ) (C : ℤ → Fin (r + 1) → Submodule R W) :
    IsRayScalarFlag α w P (fun j ↦ ↑(t j)) d C ↔
      ∃! D : CyclicEndFlag p F m a (fun j ↦ ↑(t j ^ ε)) d L,
        (fun n ↦ D.expansionStep f (n + offset)) = C := by
  revert hF
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, mul_one, add_zero] at hx he ⊢
    intro hF hf
    rw [show (fun j ↦ ↑(t j ^ ε) : Fin r → R) = (fun j ↦ ↑(t j)) by simp [hi],
      ite_eq_left hi]
    have H := Equiv.existsUnique_val_eq_iff
      (zeroRayEquiv hw hm hy hP ha hsp hx hF hf he (fun j ↦ ↑(t j)) d) C
    simpa only [zeroRayEquiv_apply] using H.symm
  · simp only [hi, ↓reduceIte, mul_neg_one] at hx he ⊢
    intro hF hf
    rw [show (fun j ↦ ↑(t j ^ ε) : Fin r → R) = (fun j ↦ ↑(t j)⁻¹) by simp [hi],
      ite_eq_right hi]
    have H := Equiv.existsUnique_val_eq_iff
      (inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d) C
    simpa only [inftyRayEquiv_apply] using H.symm

end QPainleve.ToricQConnection.CyclicEndFlag
