/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Algebra.Hom

/-! # Descent of a point defined by an extended ideal -/

public section

open TensorProduct Function

namespace AlgHom

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

variable [Module.FaithfullyFlat R S]

/-- If the ideal of a point after faithfully flat extension is extended,
then the original quotient is already the base ring. -/
theorem bijective_algebraMap_quotient_of_ker_liftEquiv (p : A →ₐ[R] S) (I : Ideal A)
    (h : RingHom.ker (liftEquiv R S A S p).toRingHom =
      I.map (Algebra.TensorProduct.includeRightRingHom (R := R) (A := S))) :
    Bijective (algebraMap R (A ⧸ I)) := by
  apply Module.FaithfullyFlat.bijective_of_tensorProduct (S := S)
  apply bijective_algebraMap_of_linearEquiv
  refine ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) S A S I).toLinearEquiv.trans
    (show _ ≃ₗ[S] S from ?_)).symm
  rw [← h]
  exact (Ideal.quotientKerAlgEquivOfSurjective (f := liftEquiv R S A S p)
    (liftEquiv R S A S p).augmentation_surjective).toLinearEquiv

/-- A point with an extended defining ideal descends uniquely. -/
theorem existsUnique_of_ker_liftEquiv (p : A →ₐ[R] S) (I : Ideal A)
    (h : RingHom.ker (liftEquiv R S A S p).toRingHom =
      I.map (Algebra.TensorProduct.includeRightRingHom (R := R) (A := S))) :
    ∃! q : A →ₐ[R] R, (Algebra.ofId R S).comp q = p := by
  let e := AlgEquiv.ofBijective (Algebra.ofId R (A ⧸ I))
    (p.bijective_algebraMap_quotient_of_ker_liftEquiv I h)
  let q := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R I)
  have he : (Algebra.ofId R S).comp q = p := by
    ext a
    have ha : a - algebraMap R A (q a) ∈ I := by
      rw [← Ideal.Quotient.eq, ← Ideal.Quotient.algebraMap_eq]
      exact (e.apply_symm_apply _).symm
    have hm := Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRightRingHom (R := R) (A := S)) ha
    rw [← h, RingHom.mem_ker] at hm
    change liftEquiv R S A S p (1 ⊗ₜ[R] (a - algebraMap R A (q a))) = 0 at hm
    rw [liftEquiv_tmul, one_smul, map_sub, p.commutes, sub_eq_zero] at hm
    exact hm.symm
  refine ⟨q, he, fun r hr ↦ ?_⟩
  ext a
  exact FaithfulSMul.algebraMap_injective R S (DFunLike.congr_fun (hr.trans he.symm) a)

end AlgHom
