/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic completion of semilinear maps

A map of pairs induces a semilinear map on module completions by
applying it to the quotients at the same precision. The construction
does not require the ideals to be finitely generated.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module T P]
    {I : Ideal R} {J : Ideal S} {K : Ideal T} {σ : R →+* S}
    (h : I.map σ ≤ J) (f : M →ₛₗ[σ] N)

local notation "φ(" n ")" =>
  Submodule.mapQ _ _ f (pow_smul_top_le_comap_pow_smul_topₛₗ h f n)

/-- Complete a semilinear map along a homomorphism carrying the source ideal
into the target ideal. -/
def mapₛₗ : AdicCompletion I M →ₛₗ[σ] AdicCompletion J N where
  toFun x := ⟨fun n ↦ φ(n) (x.val n), by
    intro m n hmn
    change transitionMap J N hmn (φ(n) (x.val n)) = φ(m) (x.val m)
    rw [← transitionMap_comp_eval_apply I M hmn x]
    induction x.val n using Quotient.inductionOn with
    | _ y => rfl⟩
  map_add' x y := AdicCompletion.ext fun n ↦ map_add (φ(n)) _ _
  map_smul' r x := AdicCompletion.ext fun n ↦ map_smulₛₗ (φ(n)) _ _

/-- At each precision, completion acts by the induced map of quotients. -/
@[simp] theorem mapₛₗ_val_apply (x : AdicCompletion I M) (n : ℕ) :
    (mapₛₗ h f x).val n = φ(n) (x.val n) := by rfl

@[simp] theorem mapₛₗ_of (x : M) :
    mapₛₗ h f (of I M x) = of J N (f x) := by rfl

/-- Completing over the identity agrees with ordinary linear completion. -/
@[simp] theorem mapₛₗ_eq_map {U : Type*} [AddCommGroup U] [Module R U]
    (g : M →ₗ[R] U) (I : Ideal R) :
    mapₛₗ (show I.map (RingHom.id R) ≤ I by simp) g = map I g := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext
  intro n
  rw [mapₛₗ_val_apply, LinearMap.restrictScalars_apply, map_val_apply]
  induction x.val n using Quotient.inductionOn with
  | _ y => rfl

/-- Semilinear completion respects composition. -/
theorem mapₛₗ_comp {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (k : J.map τ ≤ K) (g : N →ₛₗ[τ] P) :
    (mapₛₗ k g).comp (mapₛₗ h f) =
      mapₛₗ (show I.map ρ ≤ K by
        rw [← show τ.comp σ = ρ from RingHomCompTriple.comp_eq, ← Ideal.map_map]
        exact (Ideal.map_mono h).trans k) (g.comp f) := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext
  intro n
  simp only [LinearMap.comp_apply, mapₛₗ_val_apply]
  exact LinearMap.congr_fun (Submodule.mapQ_comp _ _ _ f g
    (pow_smul_top_le_comap_pow_smul_topₛₗ h f n)
    (pow_smul_top_le_comap_pow_smul_topₛₗ k g n)).symm (x.val n)

/-- A left inverse respecting the ideals remains a left inverse after completion. -/
theorem leftInverse_mapₛₗ {τ : S →+* R}
    (k : J.map τ ≤ I) {g : N →ₛₗ[τ] M} (hf : Function.LeftInverse g f) :
    Function.LeftInverse (mapₛₗ k g) (mapₛₗ h f) := by
  intro x
  apply AdicCompletion.ext
  intro n
  rw [mapₛₗ_val_apply, mapₛₗ_val_apply]
  induction x.val n using Quotient.inductionOn with
  | _ y => exact congrArg Submodule.Quotient.mk (hf y)

/-- A semilinear bijection induces a bijection on completions if both
scalar maps preserve the corresponding ideals. -/
theorem bijective_mapₛₗ {τ : S →+* R} [RingHomInvPair σ τ]
    (k : J.map τ ≤ I) (hf : Function.Bijective f) :
    Function.Bijective (mapₛₗ h f) := by
  let := RingHomInvPair.symm σ τ
  let e := LinearEquiv.ofBijective f hf
  have hl : Function.LeftInverse e.symm.toLinearMap f := e.left_inv
  have hr : Function.LeftInverse f e.symm.toLinearMap := e.right_inv
  exact ⟨(leftInverse_mapₛₗ h f k hl).injective,
    (leftInverse_mapₛₗ k e.symm.toLinearMap h hr).surjective⟩

include h in
/-- For a finitely generated source ideal, a semilinear map from the completion
into a separated module is determined by the original vectors. -/
theorem semilinearMap_ext (hI : I.FG) [IsHausdorff J N]
    {u v : AdicCompletion I M →ₛₗ[σ] N} (he : ∀ x, u (of I M x) = v (of I M x)) : u = v := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply]
  apply IsHausdorff.haus' (I := J)
  intro n
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (eval I M n x)
  have hc := (hI.smodEq_of_eval_eq M hm.symm)
  rw [SModEq.sub_mem] at hc
  have hx := pow_smul_top_le_comap_pow_smul_topₛₗ h (u - v) n hc
  rw [Submodule.mem_comap, map_sub, LinearMap.sub_apply _ _ (of I M m), he,
    sub_self, sub_zero] at hx
  exact SModEq.zero.mpr hx

end AdicCompletion
