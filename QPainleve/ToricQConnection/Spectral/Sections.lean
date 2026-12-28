/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Spectral.Point
public import QPainleve.ToricQConnection.Spectral.DividedBasis
import TauCeti.LinearAlgebra.LinearIndependent.Smul
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Sections vanishing at a marked point and their ordered basis

The finite-chart sections lie in the dual of the point ideal. The last
one vanishes at the mark exactly when its correction solves both pole equations.
After the base differences become units their images form an ordered
basis, without any separability or irreducibility condition.
-/

public noncomputable section

open Polynomial AdjoinRoot Module

namespace QPainleve.ToricQConnection.Spectral

variable {R S : Type*} [CommRing R] [CommRing S] {f : R[X][X]} {ξ w : R}
    (hf : f.Monic) (hp : (f.eval (C w)).eval ξ = 0) (l μ γ : R) {n : ℕ}

local notation "incl" => Submodule.subtype (pointIdeal f ξ w)

/-- The corrected sections, in the order of the point basis. -/
def pointSection (i : Fin (n + 2)) : Dual (AdjoinRoot f) (pointIdeal f ξ w) :=
  if i = 0 then of f (X - C l) • incl
  else if i = Fin.last (n + 1) then pole hf hp - of f (C γ) • incl
  else (root f ^ i.val - of f (C (μ ^ i.val))) • incl

@[simp] theorem pointSection_zero :
    pointSection hf hp l μ γ (0 : Fin (n + 2)) = of f (X - C l) • incl := by
  simp [pointSection]

@[simp] theorem pointSection_last :
    pointSection hf hp l μ γ (Fin.last (n + 1)) = pole hf hp - of f (C γ) • incl := by
  simp [pointSection]

/-- Every intervening section is multiplication by a corrected power. -/
@[simp] theorem pointSection_of_ne (i : Fin (n + 2)) (h : i ≠ 0) (h' : i ≠ Fin.last (n + 1)) :
    pointSection hf hp l μ γ i = (root f ^ i.val - of f (C (μ ^ i.val))) • incl := by
  simp [pointSection, h, h']

variable {l μ γ}

/-- The pole equations are exactly the condition for all corrected sections
to take values in the ideal of the marked point. -/
theorem pointSection_vanish_iff (ho : f.eval₂ (evalRingHom l) μ = 0) (n : ℕ) :
    (∀ i : Fin (n + 2), ∀ t, lift (evalRingHom l) μ ho (pointSection hf hp l μ γ i t) = 0) ↔
      IsPoleValue f ξ w (evalRingHom l) μ γ := by
  rw [isPoleValue_iff_lift hp hf ho]
  constructor
  · intro h t
    have H := h (Fin.last (n + 1)) t
    simpa [sub_eq_zero, mul_comm γ] using H
  · intro h i t
    by_cases hi : i = 0
    · simp [hi]
    by_cases hj : i = Fin.last (n + 1)
    · simp [hj, h, mul_comm γ]
    rw [pointSection_of_ne _ _ _ _ _ i hi hj]
    simp

/-- Two disjoint sections of the finite chart determine the correction
uniquely, even when their base coordinates agree. -/
theorem existsUnique_pointSection_vanish (ho : f.eval₂ (evalRingHom l) μ = 0)
    (h : IsCoprime (l - ξ) (μ - w)) (n : ℕ) :
    ∃! γ, ∀ i : Fin (n + 2), ∀ t,
      lift (evalRingHom l) μ ho (pointSection hf hp l μ γ i t) = 0 := by
  simp_rw [pointSection_vanish_iff hf hp ho]
  exact (existsUnique_poleValue_iff hp (by simpa using h)).mpr ho

section Basis

variable (hd : f.natDegree = n + 2) (φ : R[X] →+* S)
    (hξ : IsUnit (φ (X - C ξ))) (hl : IsUnit (φ (X - C l))) (w μ γ : R)

/-- The basis after pulling back to the open where both base differences
are units. No incidence is needed for the triangular change of basis. -/
def pointBasis : Basis (Fin (n + 2)) S (AdjoinRoot (f.map φ)) :=
  open scoped Classical in
  if hS : Nontrivial S then
    dividedBasis _ (φ (C w)) _
      (fun i : Fin (n + 1) ↦ if i = Fin.last n then φ (C γ) else φ (C (μ ^ i.succ.val)))
      hl (hξ.unit⁻¹).isUnit (hf.map φ) ((hf.natDegree_map φ).trans hd)
  else
    letI := not_nontrivial_iff_subsingleton.mp hS
    default

local notation "B" => pointBasis hf hd φ hξ hl w μ γ

@[simp] theorem pointBasis_zero :
    B 0 = of (f.map φ) (φ (X - C l)) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := Module.subsingleton S (AdjoinRoot (f.map φ))
    exact Subsingleton.elim _ _
  simp [pointBasis, dite_eq_left hS]

@[simp] theorem pointBasis_last :
    B (Fin.last (n + 1)) = of (f.map φ) (↑hξ.unit⁻¹) * mk (f.map φ) ((polar f w).map φ) -
      of (f.map φ) (φ (C γ)) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := Module.subsingleton S (AdjoinRoot (f.map φ))
    exact Subsingleton.elim _ _
  simp [pointBasis, dite_eq_left hS, polar_eq, map_divByMonic _ (monic_X_sub_C _)]

/-- Between the first and last entries one has the shifted powers. -/
@[simp] theorem pointBasis_of_ne (i : Fin (n + 2)) (h : i ≠ 0) (h' : i ≠ Fin.last (n + 1)) :
    B i = root (f.map φ) ^ i.val - of (f.map φ) (φ (C (μ ^ i.val))) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := Module.subsingleton S (AdjoinRoot (f.map φ))
    exact Subsingleton.elim _ _
  have hh : i.pred h ≠ Fin.last n := fun he ↦ h' (by rw [← Fin.succ_pred i h, he, Fin.succ_last])
  simp [pointBasis, dite_eq_left hS, dividedColumn_of_ne _ _ _ _ _ i h h', hh,
    Nat.sub_add_cancel (show 1 ≤ i.val from Fin.pos_of_ne_zero h)]

local notation "ψ" => RingHom.comp (of (Polynomial.map φ f)) φ
local notation "ζ" => root (Polynomial.map φ f)

/-- Away from the base coordinate of the point, the polar divided by
the base difference represents the pole at the universal root. -/
theorem poleValue_root (hp : (f.eval (C w)).eval ξ = 0) :
    IsPoleValue f ξ w ψ ζ
      (of (f.map φ) (↑hξ.unit⁻¹) * mk (f.map φ) ((polar f w).map φ)) := by
  rw [poleValue_iff_base hp (by rw [← eval₂_map, eval₂_root])
    (hξ.map (of (f.map φ))).isRegular.left, RingHom.comp_apply, ← mul_assoc, ← map_mul,
    IsUnit.mul_val_inv, map_one, one_mul]
  exact (AdjoinRoot.map_mk (f := φ) (p := f) (dvd_refl (f.map φ)) (polar f w)).symm

/-- Pulling the sections to the base where both differences are invertible
gives exactly the ordered basis, via multiplication on the point ideal. -/
theorem lift_pointSection (hp : (f.eval (C w)).eval ξ = 0)
    (i : Fin (n + 2)) (t : pointIdeal f ξ w) :
    lift ψ ζ (by rw [← eval₂_map, eval₂_root]) (pointSection hf hp l μ γ i t) =
      lift ψ ζ (by rw [← eval₂_map, eval₂_root]) t.val * B i := by
  by_cases hi : i = 0
  · simp [hi, mul_comm]
  by_cases hj : i = Fin.last (n + 1)
  · have H := (isPoleValue_iff_lift (φ := ψ) (z := ζ) hp hf
      (by rw [← eval₂_map, eval₂_root]) _).mp
      (poleValue_root φ hξ w hp) t
    rw [hj, pointSection_last, pointBasis_last, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, smul_eq_mul, map_sub, H, map_mul, lift_of, RingHom.comp_apply,
      mul_sub, mul_comm _ (lift _ _ _ t.val)]
  rw [pointSection_of_ne _ _ _ _ _ i hi hj, pointBasis_of_ne _ _ _ _ _ _ _ _ i hi hj]
  rw [LinearMap.smul_apply, Submodule.subtype_apply, smul_eq_mul, map_mul, map_sub, map_pow,
    lift_root, lift_of, RingHom.comp_apply, mul_comm]

include hd hf in
/-- A basis representing all the pulled-back point sections exists precisely when
both base differences become invertible. -/
theorem exists_basis_lift_pointSection_iff (hp : (f.eval (C w)).eval ξ = 0) :
    (∃ b : Basis (Fin (n + 2)) S (AdjoinRoot (f.map φ)),
      ∀ (i : Fin (n + 2)) (t : pointIdeal f ξ w),
        lift ψ ζ (by rw [← eval₂_map, eval₂_root]) (pointSection hf hp l μ γ i t) =
          lift ψ ζ (by rw [← eval₂_map, eval₂_root]) t.val * b i) ↔
      IsUnit (φ (X - C ξ)) ∧ IsUnit (φ (X - C l)) := by
  have unit_of_smul (T : Basis (Fin (n + 2)) S (AdjoinRoot (f.map φ))) (i : Fin (n + 2))
      (s : S) (y : AdjoinRoot (f.map φ)) (hy : T i = of (f.map φ) s * y) : IsUnit s := by
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def] at hy
    exact T.linearIndependent.isUnit_of_eq_smul_of_mem_span (T.mem_span y) hy
  constructor
  · rintro ⟨T, ht⟩
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
    let U := dividedBasis 1 (φ (C w)) 1 (fun _ : Fin (n + 1) ↦ 0)
      isUnit_one isUnit_one (hf.map φ) ((hf.natDegree_map φ).trans hd)
    have hU : U (Fin.last (n + 1)) = mk (f.map φ) ((polar f w).map φ) := by
      simp [U, dividedBasis_apply, polar_eq, map_divByMonic _ (monic_X_sub_C _)]
    have hb := ht (Fin.last (n + 1)) (baseGenerator f ξ w)
    rw [pointSection_last, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.subtype_apply,
      smul_eq_mul, pole_base, coe_baseGenerator, map_sub, map_mul, lift_of, lift_of,
      RingHom.comp_apply, RingHom.comp_apply] at hb
    have hu : IsUnit (φ (X - C ξ)) := by
      apply unit_of_smul U (Fin.last (n + 1)) _ (T (Fin.last (n + 1)) + ψ (C γ))
      have hD : lift ψ ζ (by rw [← eval₂_map, eval₂_root]) (mk f (polar f w)) =
          mk (f.map φ) ((polar f w).map φ) :=
        AdjoinRoot.map_mk (f := φ) (p := f) (dvd_refl (f.map φ)) (polar f w)
      rw [hU, mul_add, add_comm, ← sub_eq_iff_eq_add', ← hD, ← hb, mul_comm _ (ψ (C γ))]
      rfl
    have h₀ := ht 0 (baseGenerator f ξ w)
    rw [pointSection_zero, LinearMap.smul_apply, Submodule.subtype_apply, smul_eq_mul,
      coe_baseGenerator, map_mul, lift_of, lift_of, RingHom.comp_apply, RingHom.comp_apply] at h₀
    exact ⟨hu, unit_of_smul T 0 _ 1 (by
      rw [mul_one]
      exact (hu.map (of (f.map φ))).mul_right_inj.mp ((mul_comm _ _).trans h₀).symm)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨pointBasis hf hd φ h₁ h₂ w μ γ, lift_pointSection hf hd φ h₁ h₂ w μ γ hp⟩

end Basis

end QPainleve.ToricQConnection.Spectral
