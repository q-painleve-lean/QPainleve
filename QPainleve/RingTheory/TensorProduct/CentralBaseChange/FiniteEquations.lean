/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Semilinear
public import QPainleve.LinearAlgebra.TensorProduct.Kernel.FiniteEquations
public import QPainleve.Algebra.Module.LocalizedModule.Bilinear
public import TauCeti.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.End.Basic

/-! # Finite tests for vanishing of a family of semilinear maps -/

public section

open TensorProduct

universe u

namespace LinearMap

section

variable {R : Type*} [CommSemiring R] {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {M N P : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommMonoid P] [Module R P]

/-- A single finite list of equations over the ground ring detects vanishing
of a semilinear family with finitely generated image at every scalar extension.
The source must be finite over its acting algebra, but may be infinite over
the ground ring. The scalar homomorphism need not be invertible. -/
theorem exists_baseChange_apply_eq_zero_iff_of_semilinear
    [Module.Finite A M] [Module.Projective R N]
    {σ : A →ₐ[R] B} (f : P →ₗ[R] M →ₗ[R] N) [Module.Finite R f.range]
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x) :
    ∃ (n : ℕ) (d : P →ₗ[R] Fin n → R), ∀ (S : Type u) [CommSemiring S] [Algebra R S]
      (z : S ⊗[R] P), d.baseChange S z = 0 ↔ f.baseChange₂ S z = 0 := by
  obtain ⟨k, m, hm⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let e (i : Fin k) := f.flip (m i)
  have : Module.Finite R (LinearMap.pi e).range := by
    let eval : (M →ₗ[R] N) →ₗ[R] Fin k → N := LinearMap.pi fun i ↦ applyₗ (m i)
    change Module.Finite R (eval.comp f).range
    rw [range_comp]
    infer_instance
  obtain ⟨n, d, hd⟩ := (LinearMap.pi e).exists_ker_baseChange_eq_of_projective
  refine ⟨n, d, fun S _ _ z ↦ ?_⟩
  rw [← mem_ker, hd, mem_ker, f.baseChange₂_apply_eq_zero_iff_of_span_eq_top S h hm,
    Set.forall_mem_range, baseChange_eq_lTensor]
  simpa only [zero_tmul, baseChange_eq_lTensor] using lTensor_pi_eq_tmul_iff e z (0 : S) (fun _ ↦ 0)

end

section

variable {R B P M N Z : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommMonoid Z] [Module R Z] [Module B Z] [IsScalarTower R B Z]

/-- A common denominator can be cancelled in a test over a base algebra
when the lattice map stays injective after this base change. -/
theorem baseChange₂_apply_eq_zero_iff_of_isLocalizedModule
    (f : P →ₗ[R] M →ₗ[R] Z) {T : Submonoid B} {j : N →ₗ[B] Z} [IsLocalizedModule T j]
    {S : Type*} [CommSemiring S] [Algebra R S]
    (hj : Function.Injective ((j.restrictScalars R).baseChange S)) {g : P →ₗ[R] M →ₗ[R] N}
    {t : T} (he : g.compr₂ (j.restrictScalars R) = f.compr₂ (Algebra.lsmul R R Z (t : B)))
    (z : S ⊗[R] P) :
    g.baseChange₂ S z = 0 ↔ f.baseChange₂ S z = 0 := by
  let D := Algebra.lsmul R R Z (t : B)
  have hd : IsUnit D := by
    convert (IsLocalizedModule.map_units j t).map
      (Module.End.restrictScalarsRingHom R B Z) using 1
    ext
    simp [D, Algebra.algebraMap_eq_smul_one]
  have hi : Function.Injective (D.baseChange S) :=
    ((Module.End.isUnit_iff _).mp (hd.map (Module.End.baseChangeHom R S Z))).injective
  have h := congrArg (LinearMap.baseChange₂ S) he
  rw [baseChange₂_compr₂, baseChange₂_compr₂] at h
  rw [← LinearMap.cancel_left hi, ← LinearMap.cancel_left hj, comp_zero, comp_zero]
  exact iff_of_eq (congrArg (· = 0) (LinearMap.congr_fun h z))

end

variable {R A B P M N Z : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] [AddCommGroup Z] [Module R Z] [Module B Z] [IsScalarTower R B Z]

/-- A family with poles and finitely generated image has finite equations if the
lattice is projective over the base and remains embedded after tensoring.
The same list detects vanishing in the localization on every test algebra. -/
theorem exists_baseChange_apply_eq_zero_iff_of_isLocalizedModule
    [Module.Finite A M] [Module.Projective R N]
    (f : P →ₗ[R] M →ₗ[R] Z) [Module.Finite R f.range]
    (T : Submonoid B) (j : N →ₗ[B] Z) [IsLocalizedModule T j]
    (hj : (j.restrictScalars R).IsPure) {σ : A →ₐ[R] B}
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x) :
    ∃ (n : ℕ) (d : P →ₗ[R] Fin n → R), ∀ (S : Type u) [CommRing S] [Algebra R S]
      (z : S ⊗[R] P), d.baseChange S z = 0 ↔ f.baseChange₂ S z = 0 := by
  have hf (p : f.range) (a : A) (x : M) :
      f.range.subtype p (a • x) = σ a • f.range.subtype p x := by
    obtain ⟨p, rfl⟩ := f.surjective_rangeRestrict p
    exact h p a x
  obtain ⟨t, g, he, hg⟩ :=
    IsLocalizedModule.exists_compr₂_eq_lsmul_of_semilinear T j hf hj.injective
  obtain ⟨n, d, hd⟩ := g.exists_baseChange_apply_eq_zero_iff_of_semilinear (σ := σ) hg
  refine ⟨n, d.comp f.rangeRestrict, fun S _ _ z ↦ ?_⟩
  rw [baseChange_comp, comp_apply, hd,
    f.range.subtype.baseChange₂_apply_eq_zero_iff_of_isLocalizedModule
      (t := t) (hj.lTensor_injective S) he]
  have eq : f.range.subtype.compl₁₂ f.rangeRestrict LinearMap.id = f := rfl
  rw [← eq, baseChange₂_compl₁₂, baseChange_id]
  rfl

end LinearMap
