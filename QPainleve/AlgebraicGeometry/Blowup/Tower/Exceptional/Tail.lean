/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Restriction

/-!
# Twists by total exceptional divisors from a given stage onward

In the dual exceptional collection the line on the total transform at
stage `i` carries the twist by that exceptional divisor and all later
ones. On each later total transform the corresponding coefficient is
one. On a difference of two of them the degree correction cancels when
the two residue degrees agree.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "Pic" Z:arg => Additive (LineBundleClass Z)

/-- The product of the total exceptional classes from stage `i` onward.
It combines the original exceptional twist with the later twists in the
right adjoints to the blowup pushforwards. -/
noncomputable def exceptionalTail (T : BlowupTower X n Y) (i : Fin n) : LineBundleClass Y :=
  ∏ j ∈ Finset.Ici i, T.exceptionalClass j

theorem exceptionalTail_def (T : BlowupTower X n Y) (i : Fin n) :
    T.exceptionalTail i = ∏ j ∈ Finset.Ici i, T.exceptionalClass j := (rfl)

@[simp] theorem exceptionalTail_snoc_last (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).exceptionalTail (Fin.last n) = I.blowupExceptionalClass := by
  simpa only [exceptionalTail, ← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton] using
    T.exceptionalClass_snoc_last I

@[simp] theorem exceptionalTail_snoc_castSucc (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    (i : Fin n) :
    (T.snoc I).exceptionalTail i.castSucc =
      pullback I.blowupToBase (T.exceptionalTail i) * I.blowupExceptionalClass := by
  rw [exceptionalTail, exceptionalTail, ← Finset.prod_ite_mem_eq, Fin.prod_univ_castSucc,
    ← Finset.prod_ite_mem_eq (Finset.Ici i), pullback_prod]
  simp [apply_ite, Fin.le_last]

/-- Picard coordinates of the product starting at a prescribed stage. -/
theorem exceptionalTail_eq_picardHom (T : BlowupTower X n Y) (i : Fin n) :
    T.exceptionalTail i =
      (T.picardHom (0, fun j ↦ if i ≤ j then 1 else 0)).toMul := by
  rw [exceptionalTail, picardHom_apply_toMul]
  rw [toMul_zero, pullback_one, one_mul]
  simpa only [Finset.mem_Ici, pow_ite, zpow_one, zpow_zero] using
    (Finset.prod_ite_mem_eq (Finset.Ici i) T.exceptionalClass).symm

/-- Multiplication by the tail adds one to the exceptional coefficients
from `i` onward and leaves the other coordinates unchanged. -/
theorem picardHom_mul_exceptionalTail (T : BlowupTower X n Y)
    (a : Pic X × (Fin n → ℤ)) (i : Fin n) :
    (T.picardHom a).toMul * T.exceptionalTail i =
      (T.picardHom (a.1, fun j ↦ a.2 j + if i ≤ j then 1 else 0)).toMul := by
  rw [exceptionalTail_eq_picardHom, ← toMul_add, ← map_add]
  obtain ⟨L, b⟩ := a
  simp only [Prod.mk_add_mk, add_zero, ← Pi.add_def]

namespace IsRegularPointTower

variable [IsProper (X ↘ Spec (.of k))] (hT : IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
  (hdim : topologicalKrullDim I.subscheme < 2)

include hdim

/-- The twisted line has degree `-1` plus the untwisted degree over
a rational centre, with both terms weighted over a general field. -/
theorem intersectionNumber_mul_exceptionalTail {i j : Fin n} (hij : i ≤ j)
    (hj : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j)
    (a : Pic X × (Fin n → ℤ)) :
    intersectionNumber k I.subschemeι ((T.picardHom a).toMul * T.exceptionalTail i) =
      (hT.centreResidueDegree k j : ℤ) * (-a.2 j - 1) := by
  rw [picardHom_mul_exceptionalTail, hT.intersectionNumber_of_exceptionalClass k hI hdim hj]
  simp only [ite_eq_left hij]
  ring

/-- For a difference of two later total transforms the tail adds the
difference of their residue degrees. -/
theorem intersectionNumber_mul_exceptionalTail_of_div {i l j : Fin n}
    (hil : i ≤ l) (hij : i ≤ j) (hne : l ≠ j)
    (h : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass l / T.exceptionalClass j)
    (a : Pic X × (Fin n → ℤ)) :
    intersectionNumber k I.subschemeι ((T.picardHom a).toMul * T.exceptionalTail i) =
      (hT.centreResidueDegree k l : ℤ) * (-a.2 l - 1) -
      (hT.centreResidueDegree k j : ℤ) * (-a.2 j - 1) := by
  rw [picardHom_mul_exceptionalTail,
    hT.intersectionNumber_of_exceptionalClass_div k hI hdim hne h]
  simp only [ite_eq_left hil, ite_eq_left hij]
  ring

/-- On every later total transform the Euler characteristic of the twisted
line is the negative of the original exceptional coefficient, weighted by
the residue degree. -/
theorem eulerCharBelow_pullback_mul_exceptionalTail {i j : Fin n} (hij : i ≤ j)
    (hj : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j)
    (a : Pic X × (Fin n → ℤ)) :
    eulerCharBelow k (pullback I.subschemeι ((T.picardHom a).toMul * T.exceptionalTail i)) 2 =
      -(hT.centreResidueDegree k j : ℤ) * a.2 j := by
  rw [picardHom_mul_exceptionalTail,
    hT.eulerCharBelow_pullback_of_exceptionalClass k hI hdim hj]
  simp only [ite_eq_left hij]
  ring

include hT in
/-- The restriction of an exceptional tail has Euler characteristic zero
on every total transform from its starting stage onward. -/
theorem eulerCharBelow_eq_zero_of_exceptionalTail {i j : Fin n} (hij : i ≤ j)
    (hj : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j)
    (L : InvertibleSheaf I.subscheme) (hL : mk L = pullback I.subschemeι (T.exceptionalTail i)) :
    Scheme.Modules.eulerCharBelow k I.subscheme L.obj 2 = 0 := by
  have he := hT.eulerCharBelow_pullback_mul_exceptionalTail k hI hdim hij hj 0
  rw [← eulerCharBelow_mk, hL]
  simpa only [map_zero, toMul_zero, one_mul, Prod.snd_zero, Pi.zero_apply, mul_zero] using he

include hT in
/-- The twisted line is numerically right orthogonal to pullbacks from
the base. The Euler pairing with the pullback of a line is zero. -/
theorem eulerCharBelow_pullback_exceptionalTail_div_pullback {i : Fin n}
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i)
    (L : LineBundleClass X) :
    eulerCharBelow k (pullback I.subschemeι (T.exceptionalTail i / pullback T.toBase L)) 2 = 0 := by
  have he := hT.eulerCharBelow_pullback_mul_exceptionalTail k hI hdim le_rfl hi
    (Additive.ofMul L⁻¹, 0)
  rw [picardHom_apply_zero_right, toMul_ofMul, toMul_ofMul, pullback_inv,
    mul_comm, ← div_eq_mul_inv] at he
  simpa only [Pi.zero_apply, mul_zero] using he

/-- The Euler pairing with `[𝒪(Eⱼ)] - [𝒪]` is diagonal. This uses the
structure sheaf of the entire total transform at `i`, even when reducible. -/
theorem eulerCharBelow_pullback_exceptionalTail_div_exceptionalClass_sub {i : Fin n}
    (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i) (j : Fin n) :
    eulerCharBelow k (pullback I.subschemeι (T.exceptionalTail i / T.exceptionalClass j)) 2 -
      eulerCharBelow k (pullback I.subschemeι (T.exceptionalTail i)) 2 =
        if i = j then (hT.centreResidueDegree k i : ℤ) else 0 := by
  have he := hT.eulerCharBelow_pullback_mul_exceptionalTail k hI hdim le_rfl hi
    (-(0, Pi.single j 1))
  have hz := hT.eulerCharBelow_pullback_mul_exceptionalTail k hI hdim le_rfl hi 0
  simp only [map_zero, toMul_zero, one_mul, Prod.snd_zero, Pi.zero_apply, mul_zero] at hz
  simp only [map_neg, picardHom_apply_single, toMul_neg, toMul_ofMul, Prod.snd_neg,
    Pi.neg_apply, neg_mul_neg, mul_comm _ (T.exceptionalTail i), ← div_eq_mul_inv] at he
  rw [hz, sub_zero, he]
  simp [Pi.single_apply]

end IsRegularPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
