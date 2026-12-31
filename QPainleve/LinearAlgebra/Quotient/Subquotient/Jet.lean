/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Vanishing
public import QPainleve.Algebra.Module.Submodule.Pointwise.Transport
import TauCeti.Algebra.Group.Action.Pow

/-!
# Testing lattice inclusions on a finite jet

If multiplication by the target parameter to order `b` clears the poles
of a map on the source lattice, precision `b + 1` suffices to test
inclusions into any stage containing one parameter times the target lattice.
The test uses the same map of subquotients over every test algebra.
-/

public noncomputable section

open scoped Pointwise
open Submodule

namespace LinearMap

section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {z : M ≃ₗ[R] M} {w : N ≃ₗ[R] N} {L C : Submodule R M} {P D : Submodule R N}
  {f : M →ₗ[R] N} (hf : Function.Semiconj f z w) {b : ℕ}
  (hb : L ≤ P.comap ((w ^ b).toLinearMap ∘ₗ f)) (hc : C ≤ L) (hd : w • P ≤ D)

include hf hb hd in
private theorem le_comap_pow_smul :
    z ^ (b + 1) • L ≤ (w ^ b • D).comap ((w ^ b).toLinearMap ∘ₗ f) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ L).mp hx
  have he : f ((z ^ (b + 1)) • y) = (w ^ (b + 1)) • f y := by
    simpa only [zpow_natCast] using
      TauCeti.apply_zpow_smul (a := z) (b := w) (f := f) hf (↑(b + 1 : ℕ) : ℤ) y
  change w ^ b • f ((z ^ (b + 1)) • y) ∈ w ^ b • D
  apply smul_mem_pointwise_smul _ _ D
  rw [he, pow_succ' w, mul_smul]
  exact hd (smul_mem_pointwise_smul _ _ P (hb hy))

/-- The order-`b + 1` map induced by `w ^ b ∘ f`, with the required
target stage absorbed in its denominator. -/
def clearedJetMap :
    C.Subquotient (z ^ (b + 1) • L) →ₗ[R] P.Subquotient (w ^ b • D) :=
  Subquotient.map ((w ^ b).toLinearMap ∘ₗ f) (hc.trans hb) (le_comap_pow_smul hf hb hd)

/-- The cleared jet is the subquotient map of the pole-cleared linear map. -/
theorem clearedJetMap_def :
    clearedJetMap hf hb hc hd =
      Subquotient.map ((w ^ b).toLinearMap ∘ₗ f) (hc.trans hb)
        (by exact le_comap_pow_smul hf hb hd) := by
  rfl

@[simp] theorem clearedJetMap_mk (x : C) :
    clearedJetMap hf hb hc hd (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(w ^ b) (f x), hb (hc x.property)⟩ : P) :=
  Subquotient.map_mk ..

/-- The cleared jet vanishes exactly when the original map preserves
the specified stages. -/
theorem clearedJetMap_eq_zero_iff :
    clearedJetMap hf hb hc hd = 0 ↔ C.map f ≤ D := by
  rw [clearedJetMap_def, Subquotient.map_eq_zero_iff, Submodule.map_comp]
  exact map_le_map_iff_of_injective (w ^ b).injective _ _

end

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {z : M ≃ₗ[R] M} {w : N ≃ₗ[R] N} {L C : Submodule R M} {P D : Submodule R N}
  {f : M →ₗ[R] N} (hf : Function.Semiconj f z w) {b : ℕ}
  (hb : L ≤ P.comap ((w ^ b).toLinearMap ∘ₗ f)) (hc : C ≤ L) (hd : w • P ≤ D)

/-- Only the target lattice has to stay embedded for the jet test to
hold after base change. -/
theorem baseChange_clearedJetMap_eq_zero_iff (hd' : D ≤ P)
    {S : Type*} [Ring S] [Algebra R S] (hi : Function.Injective (P.subtype.lTensor S)) :
    (clearedJetMap hf hb hc hd).baseChange S = 0 ↔
      (C.baseChange S).map (f.baseChange S) ≤ D.baseChange S := by
  have hle : w ^ b • D ≤ P := (smul_mono_right _ hd').trans (pow_smul_le (hd.trans hd') b)
  rw [clearedJetMap_def, Subquotient.baseChange_map_eq_zero_iff _ _ _ hi (.inl hle),
    baseChange_linearEquiv_smul, LinearMap.baseChange_comp, Submodule.map_comp]
  exact map_le_map_iff_of_injective (LinearEquiv.baseChange R S N N (w ^ b)).injective _ _

end LinearMap
