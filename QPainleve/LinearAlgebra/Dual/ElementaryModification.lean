/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.PrincipalDivisor
public import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Duality of elementary modifications

The cokernel of the transposed inclusion is the dual, over the divisor,
of the original cokernel. This description uses no choice of normal form.
-/

public noncomputable section

open Module

namespace LinearMap

variable {R S U M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup U] [AddCommGroup M] [Module S U] [Module S M]
  [Module R M] [IsScalarTower R S M] [Module.Projective S M]
  (ε : S →ₐ[R] R) {x : S} (hdiv : ∀ s, x ∣ s ↔ ε s = 0) (hr : IsLeftRegular x)
  {f : U →ₗ[S] M} {g : M →ₗ[S] U} (hf : ∀ y, f (g y) = x • y)
  (hg : ∀ z, g (f z) = x • z)

/-- The cokernel of the transpose is the dual on the section. The identification
depends on the chosen equation x of the divisor. -/
def dualCokernelEquiv (hdiv : ∀ s, x ∣ s ↔ ε s = 0) (hr : IsLeftRegular x)
    (hf : ∀ y, f (g y) = x • y) (hg : ∀ z, g (f z) = x • z) :
    (Dual S U ⧸ range f.dualMap) ≃ₗ[R] Dual R (M ⧸ range f) :=
  let hx := (hdiv x).mp (dvd_refl x)
  let q := (range f.dualMap).mkQ.restrictScalars R
  q.equivOfSurjectiveOfKerEq (divisorPairing ε hx hg) (range f.dualMap).mkQ_surjective
    (surjective_divisorPairing ε hx hg hdiv hr hf) (by
      ext l
      rw [mem_ker, mem_ker, divisorPairing_eq_zero_iff ε hx hg hdiv hr hf]
      exact Submodule.Quotient.mk_eq_zero _)

@[simp] theorem dualCokernelEquiv_apply_mk (l : Dual S U) (m : M) :
    dualCokernelEquiv ε hdiv hr hf hg (Submodule.Quotient.mk l) (Submodule.Quotient.mk m) =
      ε (l (g m)) := by
  let hx := (hdiv x).mp (dvd_refl x)
  have he : dualCokernelEquiv ε hdiv hr hf hg ((range f.dualMap).mkQ l) =
      divisorPairing ε hx hg l :=
    LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ l
  rw [Submodule.mkQ_apply] at he
  rw [he, divisorPairing_apply_mk]

include hdiv hr in
/-- Duality reverses the inclusion of an elementary modification, preserving
its multiplicity. Neither the base nor the ambient ring needs to be local. -/
theorem dualMap_elementary_of_section (hi : Function.Injective f)
    (h : ∀ y, x • y ∈ range f) {J : Type*} [Finite J]
    (e : Basis J R (M ⧸ range f)) :
    Function.Injective f.dualMap ∧ (∀ l, x • l ∈ range f.dualMap) ∧
      Nonempty (Basis J R (Dual S U ⧸ range f.dualMap)) := by
  classical
  obtain ⟨g, hf, hg⟩ := exists_mul_factor_of_injective hi h
  refine ⟨?_, fun l ↦ ⟨l.comp g, ?_⟩,
    ⟨e.dualBasis.map (dualCokernelEquiv ε hdiv hr hf hg).symm⟩⟩
  · exact (LinearMap.dualMap_injective_of_surjective f.surjective_rangeRestrict).comp
      ((range f).dualRestrict_injective_of_forall_exists_smul_mem fun y ↦ ⟨x, hr, h y⟩)
  ext z
  simp only [dualMap_apply, comp_apply, hg, map_smul]
  rfl

end LinearMap
