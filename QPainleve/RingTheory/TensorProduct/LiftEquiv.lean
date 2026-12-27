/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-! # The annihilator of a module acted on through a point -/

public section

open TensorProduct

namespace AlgHom

variable {B F C Q : Type*} [CommSemiring B] [CommRing F] [CommSemiring C]
    [Algebra B C] [Algebra B F] [AddCommMonoid Q] [Module (F ⊗[B] C) Q]

/-- It suffices to check scalar action on algebra generators. The module, faithful over `F`,
need not be finite or cyclic. -/
theorem ker_liftEquiv_eq_annihilator_of_smul_of_faithful (p : C →ₐ[B] F)
    (hQ : ∀ r : F, (∀ z : Q, (r ⊗ₜ[B] (1 : C)) • z = 0) → r = 0)
    {s : Set C} (hs : Algebra.adjoin B s = ⊤)
    (h : ∀ a ∈ s, ∀ z : Q, (1 ⊗ₜ[B] a : F ⊗[B] C) • z = (p a ⊗ₜ[B] (1 : C)) • z) :
    RingHom.ker (liftEquiv B F C F p).toRingHom = Module.annihilator (F ⊗[B] C) Q := by
  let f := liftEquiv B F C F p
  have hi : RingHom.ker f.toRingHom ≤ Module.annihilator (F ⊗[B] C) Q := by
    refine (p.ker_liftEquiv_eq_span_of_adjoin_eq_top hs).le.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    let := Module.addCommMonoidToAddCommGroup (F ⊗[B] C) (M := Q)
    exact Module.mem_annihilator.mpr fun z ↦ by simp only [sub_smul, h a ha, sub_self]
  refine le_antisymm hi fun x hx ↦ hQ (f x) ?_
  have he : x - algebraMap F (F ⊗[B] C) (f x) ∈ RingHom.ker f.toRingHom := by
    rw [RingHom.mem_ker]
    change f _ = 0
    rw [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hm := (Module.annihilator (F ⊗[B] C) Q).sub_mem hx (hi he)
  rw [sub_sub_cancel] at hm
  exact Module.mem_annihilator.mp hm

variable {B F C Q : Type*} [CommSemiring B] [Field F] [CommSemiring C]
    [Algebra B C] [Algebra B F] [AddCommMonoid Q] [Module (F ⊗[B] C) Q] [Nontrivial Q]

/-- It suffices to check scalar action on algebra generators. The nonzero
need not be finite or cyclic. -/
theorem ker_liftEquiv_eq_annihilator_of_smul (p : C →ₐ[B] F)
    {s : Set C} (hs : Algebra.adjoin B s = ⊤)
    (h : ∀ a ∈ s, ∀ z : Q, (1 ⊗ₜ[B] a : F ⊗[B] C) • z = (p a ⊗ₜ[B] (1 : C)) • z) :
    RingHom.ker (liftEquiv B F C F p).toRingHom = Module.annihilator (F ⊗[B] C) Q := by
  refine p.ker_liftEquiv_eq_annihilator_of_smul_of_faithful ?_ hs h
  intro r hr
  by_contra hn
  have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap F (F ⊗[B] C))
  obtain ⟨z, hz⟩ := exists_ne (0 : Q)
  exact hz (hu.smul_left_cancel.mp ((hr z).trans (smul_zero _).symm))

end AlgHom
