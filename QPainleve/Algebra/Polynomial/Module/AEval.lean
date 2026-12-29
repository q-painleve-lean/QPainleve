/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Maps between polynomial evaluation modules

An intertwiner of endomorphisms induces a polynomial-linear map with the
same underlying function.
-/

public section

open Polynomial Module Function

namespace LinearMap

variable {R L M N : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Regard an intertwiner as a linear map over the polynomial ring. -/
noncomputable def mapAEval (f : L →ₗ[R] M) {s : End R L} {t : End R M}
    (hf : f ∘ₗ s = t ∘ₗ f) :
    AEval' s →ₗ[R[X]] AEval' t :=
  LinearMap.ofAEval s ((AEval'.of t).toLinearMap ∘ₗ f) fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AEval'.X_smul_of]
    exact congrArg (AEval'.of t) (DFunLike.congr_fun hf x)

@[simp] theorem mapAEval_apply_of (f : L →ₗ[R] M) {s : End R L} {t : End R M}
    (hf : f ∘ₗ s = t ∘ₗ f) (x : L) :
    f.mapAEval hf (AEval'.of s x) = AEval'.of t (f x) := (rfl)

@[simp] theorem mapAEval_id (s : End R L) :
    mapAEval (s := s) (t := s) LinearMap.id (by rw [LinearMap.id_comp, LinearMap.comp_id]) =
      LinearMap.id := (rfl)

theorem mapAEval_comp (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    {s : End R L} {t : End R M} {u : End R N}
    (hf : f ∘ₗ s = t ∘ₗ f) (hg : g ∘ₗ t = u ∘ₗ g) :
    mapAEval (s := s) (t := u) (g ∘ₗ f)
      (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      g.mapAEval hg ∘ₗ f.mapAEval hf := (rfl)

@[simp] theorem mapAEval_zero (s : End R L) (t : End R M) :
    mapAEval (0 : L →ₗ[R] M) (s := s) (t := t) (by rw [zero_comp, comp_zero]) = 0 := (rfl)

variable (f : L →ₗ[R] M) {s : End R L} {t : End R M}
    (hf : f ∘ₗ s = t ∘ₗ f)

@[simp] theorem mapAEval_add (g : L →ₗ[R] M) (hg : g ∘ₗ s = t ∘ₗ g) :
    (f + g).mapAEval (s := s) (t := t) (by rw [add_comp, comp_add, hf, hg]) =
      f.mapAEval hf + g.mapAEval hg := (rfl)

@[simp] theorem mapAEval_smul (c : R) :
    (c • f).mapAEval (s := s) (t := t) (by rw [smul_comp, comp_smul, hf]) =
      C c • f.mapAEval hf := by
  ext x
  rw [LinearMap.smul_apply, AEval.C_smul]
  rfl

@[simp] theorem mapAEval_injective_iff : Injective (f.mapAEval hf) ↔ Injective f := (Iff.rfl)

@[simp] theorem mapAEval_surjective_iff : Surjective (f.mapAEval hf) ↔ Surjective f := (Iff.rfl)

@[simp] theorem mapAEval_exact_iff (g : M →ₗ[R] N) {u : End R N}
    (hg : g ∘ₗ t = u ∘ₗ g) :
    Exact (f.mapAEval hf) (g.mapAEval hg) ↔ Exact f g := (Iff.rfl)

@[simp↓] theorem of_mem_ker_mapAEval_iff (x : L) :
    AEval'.of s x ∈ ker (f.mapAEval hf) ↔ x ∈ ker f := (Iff.rfl)

@[simp↓] theorem of_mem_range_mapAEval_iff (y : M) :
    AEval'.of t y ∈ range (f.mapAEval hf) ↔ y ∈ range f := (Iff.rfl)

end LinearMap

variable {K R M : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    [AddCommMonoid M] [Module K M] [Module R M] [IsScalarTower K R M]

/-- Forgetting the polynomial module structure is semilinear over evaluation
when the endomorphism is multiplication by a scalar. -/
noncomputable def Module.AEval'.ofSymmSemilinear (r : R) {s : End K M}
    (hs : s = Algebra.lsmul K K M r) :
    AEval' s →ₛₗ[(aeval (R := K) r).toRingHom] M where
  toAddHom := (AEval'.of s).symm.toLinearMap.toAddHom
  map_smul' p x := by
    change (AEval'.of s).symm (p • x) = aeval r p • _
    rw [AEval'.of, AEval.of_symm_smul, hs, aeval_algHom_apply]
    rfl

@[simp] theorem Module.AEval'.ofSymmSemilinear_apply (r : R) {s : End K M}
    (hs : s = Algebra.lsmul K K M r) (x : AEval' s) :
    ofSymmSemilinear r hs x = (AEval'.of s).symm x := (rfl)

theorem Module.AEval'.ofSymmSemilinear_bijective (r : R) {s : End K M}
    (hs : s = Algebra.lsmul K K M r) : Bijective (ofSymmSemilinear r hs) := by
  simpa only [Function.Bijective, Function.Injective, Function.Surjective,
    ofSymmSemilinear_apply] using (AEval'.of s).symm.bijective
