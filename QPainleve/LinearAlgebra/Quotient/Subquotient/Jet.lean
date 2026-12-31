/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Naturality
public import QPainleve.Algebra.Module.Submodule.Pointwise.Transport
import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow
import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Image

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
  have he : (z ^ (b + 1) • L).map f = w ^ (b + 1) • L.map f := by
    refine (smul_map_restrictScalars_of_forall f (w ^ (b + 1)) (z ^ (b + 1)) ?_ L).symm
    intro x
    simpa only [zpow_natCast] using
      (TauCeti.apply_zpow_smul (a := z) (b := w) (f := f) hf (↑(b + 1 : ℕ)) x).symm
  rw [← map_le_iff_le_comap, Submodule.map_comp, he, pow_succ' w, mul_smul]
  rw [← map_le_iff_le_comap, Submodule.map_comp] at hb
  change w ^ b • L.map f ≤ P at hb
  exact smul_mono_right (w ^ b) ((smul_mono_right w hb).trans hd)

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
@[simp] theorem clearedJetMap_eq_zero_iff :
    clearedJetMap hf hb hc hd = 0 ↔ C.map f ≤ D := by
  rw [clearedJetMap_def, Subquotient.map_eq_zero_iff, Submodule.map_comp]
  exact map_le_map_iff_of_injective (w ^ b).injective _ _

end

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {z : M ≃ₗ[R] M} {w : N ≃ₗ[R] N} {L C : Submodule R M} {P D : Submodule R N}
  {f : M →ₗ[R] N} (hf : Function.Semiconj f z w) {b : ℕ}
  (hb : L ≤ P.comap ((w ^ b).toLinearMap ∘ₗ f)) (hc : C ≤ L) (hd : w • P ≤ D)

/-- The jet test survives base change when the target lattice stays embedded
and its intersection with the cleared denominator is preserved. -/
theorem baseChange_clearedJetMap_eq_zero_iff
    {S : Type*} [Ring S] [Algebra R S] (hi : Function.Injective (P.subtype.lTensor S))
    (h : (P ⊓ w ^ b • D).baseChange S = P.baseChange S ⊓ (w ^ b • D).baseChange S) :
    (clearedJetMap hf hb hc hd).baseChange S = 0 ↔
      (C.baseChange S).map (f.baseChange S) ≤ D.baseChange S := by
  rw [clearedJetMap_def, Subquotient.baseChange_map_eq_zero_iff _ _ _ hi h,
    baseChange_linearEquiv_smul, LinearMap.baseChange_comp, Submodule.map_comp]
  exact map_le_map_iff_of_injective (LinearEquiv.baseChange R S N N (w ^ b)).injective _ _

end LinearMap
