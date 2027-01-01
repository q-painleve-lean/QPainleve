/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Coordinates on a completion from finite precision data

The coefficient maps need only be linear over the base ring. They need not
respect the action of the ring containing the ideal of definition.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R S M ι : Type*} [Semiring R] [CommRing S] [SMul R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  {I : Ideal S} {c : ∀ i, M →ₗ[R] V i} {J : ℕ → Set ι}

private def coefficientLift {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0) :
    (M ⧸ (I ^ n • ⊤ : Submodule S M)) →ₗ[R] N :=
  { QuotientAddGroup.lift (I ^ n • ⊤ : Submodule S M).toAddSubgroup
    f.toAddMonoidHom (fun _ hx ↦ hf _ hx) with
    map_smul' r x := by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact map_smul f r y }

/-- A coefficient determined at finite precision extends to the completion. -/
def coefficient {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0) :
    AdicCompletion I M →ₗ[R] N :=
  coefficientLift f n hf ∘ₗ (eval I M n).restrictScalars R

@[simp] theorem coefficient_of {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0) (x : M) :
    coefficient f n hf (of I M x) = f x := by rfl

/-- A representative at any sufficiently high order computes the coefficient. -/
theorem coefficient_eq_of_eval_eq {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {n m : ℕ} (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0)
    {x : AdicCompletion I M} {y : M} (h : n ≤ m)
    (hy : x.val m = Submodule.Quotient.mk y) :
    coefficient f n hf x = f y := by
  have he := val_eq_mk_of_le I h hy
  exact congrArg (coefficientLift f n hf) he

/-- A coefficient computed at two different levels gives the same linear map. -/
theorem coefficient_eq {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {n m : ℕ} (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0)
    (hg : ∀ x ∈ (I ^ m • ⊤ : Submodule S M), f x = 0) :
    coefficient f n hf = coefficient f m hg := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (max n m))
  exact (coefficient_eq_of_eval_eq hf (le_max_left _ _) hy.symm).trans
    (coefficient_eq_of_eval_eq hg (le_max_right _ _) hy.symm).symm

variable (hex : ∀ i, ∃ n, i ∈ J n)
  (hk : ∀ n x, x ∈ (I ^ n • ⊤ : Submodule S M) ↔ ∀ i ∈ J n, c i x = 0)

/-- Extend all the coefficients by evaluating each at a level at which it is visible. -/
def coefficients (hex : ∀ i, ∃ n, i ∈ J n)
    (hk : ∀ n x, x ∈ (I ^ n • ⊤ : Submodule S M) ↔ ∀ i ∈ J n, c i x = 0) :
    AdicCompletion I M →ₗ[R] ∀ i, V i :=
  LinearMap.pi fun i ↦ coefficient (c i) (hex i).choose
    (fun x hx ↦ (hk _ x).mp hx i (hex i).choose_spec)

@[simp] theorem coefficients_of (x : M) (i : ι) :
    coefficients hex hk (of I M x) i = c i x := by rfl

theorem coefficients_eq_of_eval_eq {x : AdicCompletion I M} {n : ℕ} {y : M}
    (hy : x.val n = Submodule.Quotient.mk y) {i : ι} (hi : i ∈ J n) :
    coefficients hex hk x i = c i y := by
  let hf : ∀ z ∈ (I ^ n • ⊤ : Submodule S M), c i z = 0 :=
    fun z hz ↦ (hk n z).mp hz i hi
  rw [coefficients, LinearMap.pi_apply, coefficient_eq _ hf]
  exact coefficient_eq_of_eval_eq hf le_rfl hy

/-- Agreement at order `n` is exactly agreement on the visible coefficients. -/
theorem eval_eq_iff_coefficients_eq (x y : AdicCompletion I M) (n : ℕ) :
    x.val n = y.val n ↔ ∀ i ∈ J n, coefficients hex hk x i = coefficients hex hk y i := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  rw [← hu, ← hv, Submodule.Quotient.eq, hk]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [coefficients_eq_of_eval_eq hex hk hu.symm hi,
    coefficients_eq_of_eval_eq hex hk hv.symm hi, map_sub, sub_eq_zero]

theorem coefficients_injective : Function.Injective (coefficients hex hk) := by
  intro x y he
  exact ext fun n ↦ (eval_eq_iff_coefficients_eq hex hk x y n).mpr fun i _ ↦ congrFun he i

/-- Arbitrary coefficient data are realized in the completion precisely when
each truncation can be interpolated in the original module. -/
theorem coefficients_surjective_iff (hm : Monotone J) :
    Function.Surjective (coefficients hex hk) ↔
      ∀ n (v : ∀ i, V i), ∃ x, ∀ i ∈ J n, c i x = v i := by
  constructor
  · intro hs n v
    obtain ⟨x, rfl⟩ := hs v
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    exact ⟨y, fun i hi ↦ (coefficients_eq_of_eval_eq hex hk hy.symm hi).symm⟩
  · intro hs v
    choose y hy using fun n ↦ hs n v
    have hc (n : ℕ) : y n ≡ y (n + 1) [SMOD (I ^ n • ⊤ : Submodule S M)] := by
      rw [SModEq.sub_mem, hk]
      intro i hi
      rw [map_sub, hy n i hi, hy _ i (hm (Nat.le_succ n) hi), sub_self]
    let x := AdicCompletion.mk I M (AdicCauchySequence.mk I M y hc)
    refine ⟨x, funext fun i ↦ ?_⟩
    obtain ⟨n, hn⟩ := hex i
    exact (coefficients_eq_of_eval_eq hex hk (x := x) (y := y n) rfl hn).trans (hy n i hn)

/-- An exhaustive increasing family of coefficient windows cutting out the
adic powers identifies the completion with the full product. -/
def coefficientsEquiv (hex : ∀ i, ∃ n, i ∈ J n)
    (hk : ∀ n x, x ∈ (I ^ n • ⊤ : Submodule S M) ↔ ∀ i ∈ J n, c i x = 0)
    (hm : Monotone J) (hs : ∀ n (v : ∀ i, V i), ∃ x, ∀ i ∈ J n, c i x = v i) :
    AdicCompletion I M ≃ₗ[R] ∀ i, V i :=
  LinearEquiv.ofBijective _ ⟨coefficients_injective hex hk,
    (coefficients_surjective_iff hex hk hm).mpr hs⟩

@[simp] theorem coefficientsEquiv_apply (hm : Monotone J)
    (hs : ∀ n (v : ∀ i, V i), ∃ x, ∀ i ∈ J n, c i x = v i) (x) :
    coefficientsEquiv hex hk hm hs x = coefficients hex hk x := by rfl

/-- The order-`n` value of the inverse is the unique residue class with
the specified visible coordinates. -/
theorem coefficientsEquiv_symm_val_eq_iff (hm : Monotone J)
    (hs : ∀ n (v : ∀ i, V i), ∃ x, ∀ i ∈ J n, c i x = v i)
    (v : ∀ i, V i) (x : M) (n : ℕ) :
    ((coefficientsEquiv hex hk hm hs).symm v).val n = Submodule.Quotient.mk x ↔
      ∀ i ∈ J n, v i = c i x := by
  let e := coefficientsEquiv hex hk hm hs
  have he : coefficients hex hk (e.symm v) = v := e.apply_symm_apply v
  exact (eval_eq_iff_coefficients_eq hex hk (e.symm v) (of I M x) n).trans
    (by rw [he]; simp)

end AdicCompletion
