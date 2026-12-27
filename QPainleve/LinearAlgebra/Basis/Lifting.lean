/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Projection

/-!
# Lifting a basis along a surjection over a local ring
-/

public section

open Module

namespace LinearMap

variable {R S M ι J : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module R M]
  [Finite ι]

variable {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- Over a local ring a surjection from a finite projective module onto a based free module
has a basis lifting the specified basis and completed by vectors in the kernel. -/
theorem exists_basis_lifting [IsLocalRing R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (q : Basis J R Q)
    (f : P →ₗ[R] Q) (hf : Function.Surjective f) :
    ∃ (k : ℕ) (b : Basis (J ⊕ Fin k) R P),
      (∀ j, f (b (.inl j)) = q j) ∧ ∀ i, f (b (.inr i)) = 0 := by
  have := Module.Free.of_basis q
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hr : Function.RightInverse s f := fun y ↦ DFunLike.congr_fun hs y
  let e := f.equivProdKerOfRightInverse s hr
  let π := (LinearMap.snd R Q (LinearMap.ker f)) ∘ₗ e.toLinearMap
  have hπ : π ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
    ext x
    simp [π, e]
  have := Module.Projective.of_split _ _ hπ
  have := Module.Finite.of_surjective π (fun x ↦ ⟨x.val, DFunLike.congr_fun hπ x⟩)
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨_, (q.prod (Module.finBasis R (LinearMap.ker f))).map e.symm, ?_, ?_⟩
  · intro j
    simp [e, Basis.prod_apply, hr _]
  · intro i
    simp [e, Basis.prod_apply]

variable (ε : S →ₐ[R] R) (b : Basis ι S M)

include b in
/-- For a surjection supported on the section, the lifting basis over the base ring
extends to an ambient basis with the same images. -/
theorem exists_basis_lifting_section [IsLocalRing R] (q : Basis J R Q)
    (f : M →ₗ[R] Q) (hf : Function.Surjective f)
    (hε : ∀ (s : S) (y : M), f (s • y) = ε s • f y) :
    ∃ (k : ℕ) (c : Basis (J ⊕ Fin k) S M),
      (∀ j, f (c (.inl j)) = q j) ∧ ∀ i, f (c (.inr i)) = 0 := by
  classical
  let := Fintype.ofFinite ι
  let g : (ι → R) →ₗ[R] Q := ∑ i, (LinearMap.proj i).smulRight (f (b i))
  have hg (x : ι → R) : g x = ∑ i, x i • f (b i) := by
    simp [g, LinearMap.sum_apply]
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨fun i ↦ ε (b.repr y i), ?_⟩
    rw [hg]
    simpa only [map_sum, hε] using congrArg f (b.sum_repr y)
  obtain ⟨k, d, hd, hd'⟩ := exists_basis_lifting q g hsurj
  let c := (d.baseChange S).map ((TensorProduct.piScalarRight R S S ι).trans b.equivFun.symm)
  have hc (j) : f (c j) = g (d j) := by
    rw [hg]
    simp only [c, Basis.map_apply, Basis.baseChange_apply, LinearEquiv.trans_apply,
      Basis.equivFun_symm_apply, map_sum, hε]
    simp
  exact ⟨k, c, fun j ↦ (hc _).trans (hd j), fun i ↦ (hc _).trans (hd' i)⟩

end LinearMap
