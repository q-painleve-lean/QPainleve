/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Coordinates on a completion from finite precision data

The coefficient maps need only be linear over the base ring. They need not
respect the action of the ring containing the ideal of definition.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  {I : Ideal S} {c : ∀ i, M →ₗ[R] V i} {J : ℕ → Set ι}

/-- A coefficient determined at finite precision extends to the completion. -/
def coefficient {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0) :
    AdicCompletion I M →ₗ[R] N :=
  (((I ^ n • ⊤ : Submodule S M).restrictScalars R).liftQ f (fun _ hx ↦ hf _ hx)) ∘ₗ
    (eval I M n).restrictScalars R

@[simp] theorem coefficient_of {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0) (x : M) :
    coefficient f n hf (of I M x) = f x := by rfl

/-- A representative at any sufficiently high order computes the coefficient. -/
theorem coefficient_eq_of_eval_eq {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {n m : ℕ} (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0)
    {x : AdicCompletion I M} {y : M} (h : n ≤ m)
    (hy : x.val m = Submodule.Quotient.mk y) :
    coefficient f n hf x = f y := by
  have he : x.val n = Submodule.Quotient.mk y := by
    rw [← transitionMap_comp_eval_apply I M h x, hy]
    rfl
  exact congrArg (((I ^ n • ⊤ : Submodule S M).restrictScalars R).liftQ f
    (fun _ hx ↦ hf _ hx)) he

/-- A coefficient computed at two different levels gives the same linear map. -/
theorem coefficient_eq {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {n m : ℕ} (hf : ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x = 0)
    (hg : ∀ x ∈ (I ^ m • ⊤ : Submodule S M), f x = 0) :
    coefficient f n hf = coefficient f m hg := by
  ext x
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
    have hc {m n : ℕ} (hmn : m ≤ n) :
        transitionMap I M hmn (Submodule.Quotient.mk (y n)) = Submodule.Quotient.mk (y m) := by
      change Submodule.Quotient.mk (y n) = _
      rw [Submodule.Quotient.eq, hk]
      intro i hi
      rw [map_sub, hy n i (hm hmn hi), hy m i hi, sub_self]
    let x : AdicCompletion I M := ⟨fun n ↦ Submodule.Quotient.mk (y n), hc⟩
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

/-- The order-`n` quotient already has the indicated product coordinates,
without hypotheses at any other precision. -/
def quotientCoefficientsEquiv {W : Set ι} (n : ℕ)
    (hk : ∀ x, x ∈ (I ^ n • ⊤ : Submodule S M) ↔ ∀ i ∈ W, c i x = 0)
    (hs : ∀ v : ∀ i, V i, ∃ x, ∀ i ∈ W, c i x = v i) :
    (M ⧸ (I ^ n • ⊤ : Submodule S M)) ≃ₗ[R] ∀ i : W, V i.val := by
  classical
  let f := LinearMap.pi fun i : W ↦ c i.val
  have he : LinearMap.ker f = (I ^ n • ⊤ : Submodule S M).restrictScalars R := by
    ext x
    simp [f, funext_iff, Subtype.forall, hk]
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨x, hx⟩ := hs fun i ↦ if hi : i ∈ W then v ⟨i, hi⟩ else 0
    exact ⟨x, funext fun i ↦ by simpa [f, i.property] using hx i.val i.property⟩
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans (f.quotKerEquivOfSurjective hf)

@[simp] theorem quotientCoefficientsEquiv_mk {W : Set ι} (n : ℕ)
    (hk : ∀ x, x ∈ (I ^ n • ⊤ : Submodule S M) ↔ ∀ i ∈ W, c i x = 0)
    (hs : ∀ v : ∀ i, V i, ∃ x, ∀ i ∈ W, c i x = v i) (x : M) (i : W) :
    quotientCoefficientsEquiv n hk hs (Submodule.Quotient.mk x) i = c i.val x := by
  rfl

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
