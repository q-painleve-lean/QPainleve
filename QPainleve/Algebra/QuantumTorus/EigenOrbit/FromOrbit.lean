/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.Basic
public import QPainleve.Algebra.QuantumTorus.Intertwiner
import QPainleve.Algebra.QuantumTorus.OperatorAction
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Group.Action.Pow

/-! # Maps from an orbit of eigenlines -/

public noncomputable section

open Module Finsupp TauCeti

namespace QPainleve.IntegralTorus.eigenOrbit

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q : Rˣ} (a : Rˣ) (p : Operators q (Module.End R M))

/-- The linear extension of the translates of a vector. -/
def fromOrbit (v : M) : (ℤ →₀ R) →ₗ[R] M :=
  linearCombination R fun j : ℤ ↦ p.F ^ j • v

@[simp] theorem fromOrbit_single (v : M) (j : ℤ) (c : R) :
    fromOrbit p v (single j c) = c • p.F ^ j • v := by
  rw [fromOrbit, linearCombination_single]

variable {a p}

/-- Each translate is an eigenvector at the corresponding weight. -/
theorem X_translate {v : M} (hv : p.X • v = (a : R) • v) (j : ℤ) :
    p.X • p.F ^ j • v = (↑(q ^ (-j) * a) : R) • p.F ^ j • v := by
  rw [p.X_F_zpow, hv, Units.smul_def (p.F ^ j), End.smul_def, map_smul,
    Units.val_mul, mul_smul]
  rfl

/-- The extension of an eigenvector intertwines the full torus actions. -/
theorem semiconj_fromOrbit {v : M} (hv : p.X • v = (a : R) • v) :
    ∀ z, Function.Semiconj (fromOrbit p v) ((eigenOrbit q a).lift z) (p.lift z) := by
  apply (Operators.semiconj_lift_iff _ _ _).mpr
  constructor
  · suffices he : fromOrbit p v ∘ₗ (eigenOrbit q a).X.val = p.X.val ∘ₗ fromOrbit p v from
      LinearMap.congr_fun he
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply]
    change fromOrbit p v ((eigenOrbit q a).X • single i c) = p.X • fromOrbit p v (single i c)
    rw [X_single, map_smul, fromOrbit_single, smul_comm, ← X_translate hv,
      Units.smul_def p.X, End.smul_def]
    exact (map_smul p.X.val c _).symm
  · suffices he : fromOrbit p v ∘ₗ (eigenOrbit q a).F.val = p.F.val ∘ₗ fromOrbit p v from
      LinearMap.congr_fun he
    apply Finsupp.lhom_ext
    intro i c
    change fromOrbit p v ((eigenOrbit q a).F • single i c) = p.F • fromOrbit p v (single i c)
    rw [F_single, fromOrbit_single, fromOrbit_single, add_comm, zpow_one_add, mul_smul,
      Units.smul_def p.F, End.smul_def]
    exact (map_smul p.F.val c _).symm

/-- Evaluation at position zero determines a map out of the orbit. -/
theorem eq_fromOrbit {f : (ℤ →₀ R) →ₗ[R] M}
    (hf : ∀ z, Function.Semiconj f ((eigenOrbit q a).lift z) (p.lift z)) :
    f = fromOrbit p (f (single 0 1)) := by
  have h := ((Operators.semiconj_lift_iff _ _ _).mp hf).2
  apply Finsupp.lhom_ext
  intro i c
  rw [fromOrbit_single, ← apply_zpow_smul h, F_zpow_single, zero_add, ← map_smul]
  simp [smul_single]

/-- Maps out of the orbit correspond to eigenvectors, including zero. -/
def fromOrbitEquiv (a : Rˣ) (p : Operators q (Module.End R M)) :
    {f : (ℤ →₀ R) →ₗ[R] M // ∀ z, Function.Semiconj f ((eigenOrbit q a).lift z) (p.lift z)} ≃
      {v : M // p.X • v = (a : R) • v} where
  toFun f := ⟨f.val (single 0 1), by
    have h := ((Operators.semiconj_lift_iff _ _ _).mp f.prop).1 (single 0 1)
    rw [X_single, map_smul] at h
    simpa only [neg_zero, zpow_zero, one_mul] using h.symm⟩
  invFun v := ⟨fromOrbit p v.val, semiconj_fromOrbit v.prop⟩
  left_inv f := Subtype.ext (eq_fromOrbit f.prop).symm
  right_inv v := Subtype.ext (by simp)

@[simp] theorem fromOrbitEquiv_apply (f) :
    (fromOrbitEquiv a p f).val = f.val (single 0 1) := by rfl

@[simp] theorem fromOrbitEquiv_symm_apply (v) :
    ((fromOrbitEquiv a p).symm v).val = fromOrbit p v.val := by rfl

variable {K V : Type*} [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V]
    [IsTorsionFree K V] {r b : Kˣ} {s : Operators r (Module.End K V)}

/-- A nonzero eigenvector generates an embedded orbit over a domain. -/
theorem injective_fromOrbit (hr : ¬ IsOfFinOrder r) {v : V}
    (hv : s.X • v = (b : K) • v) (hne : v ≠ 0) : Function.Injective (fromOrbit s v) := by
  rw [fromOrbit, ← linearIndependent_iff_injective_finsuppLinearCombination]
  refine End.eigenvectors_linearIndependent' s.X.val _ (injective_weights b hr) _
    fun j ↦ ⟨End.mem_eigenspace_iff.mpr (X_translate hv j), ?_⟩
  exact (smul_ne_zero_iff_ne (s.F ^ j)).mpr hne

end QPainleve.IntegralTorus.eigenOrbit
