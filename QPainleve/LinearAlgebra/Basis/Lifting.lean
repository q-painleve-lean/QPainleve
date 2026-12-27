/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Module.Projective.Schanuel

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
  have := Module.Finite.of_surjective f hf
  have := Module.finitePresentation_of_projective R Q
  have := Module.Finite.of_fg (Module.FinitePresentation.fg_ker f hf)
  have := f.projective_ker_of_surjective hf
  have : Module.Free R (ker f) := Module.free_of_flat_of_isLocalRing
  let d := Basis.ofExactLift (ker f).injective_subtype f.exact_subtype_ker_map
    (Module.finBasis R (ker f)) q (Function.surjInv hf ∘ q) (fun _ ↦ Function.surjInv_eq hf _)
  refine ⟨_, d.reindex (Equiv.sumComm _ _), ?_, ?_⟩
  · intro j
    simp [d, Function.surjInv_eq hf]
  · intro i
    simp [d]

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
  let g := Fintype.linearCombination R fun i ↦ f (b i)
  have hsurj : Function.Surjective g := by
    let F : M →ₛₗ[ε.toRingHom] Q := { f.toAddMonoidHom with map_smul' := hε }
    let : RingHomSurjective ε.toRingHom := ⟨ε.augmentation_surjective⟩
    unfold g
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact (b.range_eq_span_comp F).symm.trans (LinearMap.range_eq_top.mpr hf)
  obtain ⟨k, d, hd, hd'⟩ := exists_basis_lifting q g hsurj
  let c := (d.baseChange S).map ((TensorProduct.piScalarRight R S S ι).trans b.equivFun.symm)
  have hc (j) : f (c j) = g (d j) := by
    rw [Fintype.linearCombination_apply]
    simp only [c, Basis.map_apply, Basis.baseChange_apply, LinearEquiv.trans_apply,
      Basis.equivFun_symm_apply, map_sum, hε]
    simp
  exact ⟨k, c, fun j ↦ (hc _).trans (hd j), fun i ↦ (hc _).trans (hd' i)⟩

end LinearMap
