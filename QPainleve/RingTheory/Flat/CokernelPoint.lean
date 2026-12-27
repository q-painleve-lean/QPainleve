/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.PointDescent
public import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Recovering coordinates from a finite cokernel -/

public section

open TensorProduct Function Module LinearMap
attribute [local instance low] Algebra.TensorProduct.rightAlgebra

namespace AlgHom

variable {R S A M N : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]

/-- If a point is cut out by the annihilator of a base changed finite
cokernel, then its coordinates descend simultaneously. Only the cokernel
has to be finite. -/
theorem existsUnique_of_cokernel_annihilator (p : A →ₐ[R] S)
    (f : M →ₗ[A] N) [Module.Finite A (N ⧸ range f)]
    (h : RingHom.ker (liftEquiv R S A S p).toRingHom =
      Module.annihilator (S ⊗[R] A) (((S ⊗[R] A) ⊗[A] N) ⧸ range (f.baseChange (S ⊗[R] A)))) :
    ∃! q : A →ₐ[R] R, (Algebra.ofId R S).comp q = p := by
  have : Module.Flat A (S ⊗[R] A) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight R A S).symm.toLinearEquiv
  rw [cokernel_annihilator_flat_baseChange] at h
  exact p.existsUnique_of_ker_liftEquiv (Module.annihilator A (N ⧸ range f)) h

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K A]

/-- If the recovered coordinates generate the extension as a field, there
is no residual extension, including in positive characteristic. -/
theorem bijective_algebraMap_of_cokernel_annihilator (p : A →ₐ[K] L)
    (f : M →ₗ[A] N) [Module.Finite A (N ⧸ range f)]
    (h : RingHom.ker (liftEquiv K L A L p).toRingHom =
      Module.annihilator (L ⊗[K] A) (((L ⊗[K] A) ⊗[A] N) ⧸ range (f.baseChange (L ⊗[K] A))))
    (hg : IntermediateField.adjoin K (Set.range p) = ⊤) :
    Bijective (algebraMap K L) := by
  obtain ⟨q, hq, _⟩ := p.existsUnique_of_cokernel_annihilator f h
  have he : IntermediateField.adjoin K (Set.range p) ≤ ⊥ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact IntermediateField.mem_bot.mpr ⟨q a, DFunLike.congr_fun hq a⟩
  rw [hg] at he
  exact ⟨(algebraMap K L).injective, fun x ↦
    IntermediateField.mem_bot.mp (he (show x ∈ ⊤ from trivial))⟩

section

variable {B F C Q : Type*} [CommRing B] [Field F] [CommRing C] [Algebra B C] [Algebra B F]
    [AddCommMonoid Q] [Module (F ⊗[B] C) Q] [Nontrivial Q]

/-- It suffices to check scalar action on algebra generators. The nonzero
module need not be finite or cyclic. -/
theorem ker_liftEquiv_eq_annihilator_of_smul (p : C →ₐ[B] F)
    {s : Set C} (hs : Algebra.adjoin B s = ⊤)
    (h : ∀ a ∈ s, ∀ z : Q, (1 ⊗ₜ[B] a : F ⊗[B] C) • z = (p a ⊗ₜ[B] (1 : C)) • z) :
    RingHom.ker (liftEquiv B F C F p).toRingHom = Module.annihilator (F ⊗[B] C) Q := by
  let f := liftEquiv B F C F p
  have hf : Surjective f := fun t ↦ ⟨algebraMap F _ t, f.commutes t⟩
  apply (RingHom.ker_isMaximal_of_surjective f.toRingHom hf).eq_of_le
  · rw [Ne, Module.annihilator_eq_top_iff]
    exact not_subsingleton _
  refine (p.ker_liftEquiv_eq_span_of_adjoin_eq_top hs).le.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, ha, rfl⟩
  let := Module.addCommMonoidToAddCommGroup (F ⊗[B] C) (M := Q)
  exact Module.mem_annihilator.mpr fun z ↦ by simp only [sub_smul, h a ha, sub_self]

end

end AlgHom
