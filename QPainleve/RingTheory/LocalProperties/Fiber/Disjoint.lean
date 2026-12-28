/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Coprod
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import QPainleve.LinearAlgebra.Prod.Disjoint
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import Mathlib.RingTheory.Finiteness.Prod

/-! # Testing disjointness of submodules on closed fibres -/

public section

namespace LinearMap

variable {R A B M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] (f : A →ₗ[R] M) (g : B →ₗ[R] M)

/-- It suffices to test disjointness and injectivity in any ambient module on
closed fibres, provided the common projective target still embeds in that
module after tensoring with the chosen test module. -/
theorem disjoint_range_lTensor_of_residueField [Module.Finite R A] [Module.Finite R B]
    [Module.Projective R M] {N : Type*} [AddCommGroup N] [Module R N] (i : M →ₗ[R] N)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      Function.Injective ((i ∘ₗ f).lTensor p.ResidueField) ∧
      Function.Injective ((i ∘ₗ g).lTensor p.ResidueField) ∧
      Disjoint (range ((i ∘ₗ f).lTensor p.ResidueField))
        (range ((i ∘ₗ g).lTensor p.ResidueField)))
    {T : Type*} [AddCommMonoid T] [Module R T] (hi : Function.Injective (i.lTensor T)) :
    Disjoint (range ((i ∘ₗ f).lTensor T)) (range ((i ∘ₗ g).lTensor T)) := by
  have hs : ∃ r, r ∘ₗ f.coprod g = LinearMap.id := by
    apply (f.coprod g).exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr
    intro p _
    apply Function.Injective.of_comp (f := i.lTensor p.ResidueField)
    rw [← coe_comp, ← lTensor_comp, comp_coprod, injective_lTensor_coprod_iff]
    obtain ⟨hf, hg, hd⟩ := h p
    rw [← ker_eq_bot, ker_coprod_of_disjoint_range _ _ hd, ker_eq_bot.mpr hf, ker_eq_bot.mpr hg,
      Submodule.prod_bot]
  obtain ⟨r, hr⟩ := hs
  apply disjoint_range_of_injective_coprod
  rw [← injective_lTensor_coprod_iff, ← comp_coprod, lTensor_comp]
  have hl : Function.LeftInverse (r.lTensor T) ((f.coprod g).lTensor T) := by
    intro x
    rw [← comp_apply, ← lTensor_comp, hr, lTensor_id, id_apply]
  exact hi.comp hl.injective

end LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {P Q N : Submodule R M}

/-- Two finite submodules of a common projective submodule remain disjoint
after base change if the common submodule stays embedded and the two
inclusions have disjoint embedded images in all closed fibres. -/
theorem inf_baseChange_eq_bot_of_residueField (hp : P ≤ N) (hq : Q ≤ N)
    [Module.Finite R P] [Module.Finite R Q] [Module.Projective R N]
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      Function.Injective (P.subtype.lTensor p.ResidueField) ∧
      Function.Injective (Q.subtype.lTensor p.ResidueField) ∧
      P.baseChange p.ResidueField ⊓ Q.baseChange p.ResidueField = ⊥)
    {S : Type*} [Semiring S] [Algebra R S] (hi : Function.Injective (N.subtype.lTensor S)) :
    P.baseChange S ⊓ Q.baseChange S = ⊥ := by
  apply Submodule.restrictScalars_injective R _ _
  rw [restrictScalars_bot]
  have H := LinearMap.disjoint_range_lTensor_of_residueField (inclusion hp) (inclusion hq)
    N.subtype
  rw [subtype_comp_inclusion, subtype_comp_inclusion] at H
  refine (H (fun p _ ↦ ?_) hi).eq_bot
  obtain ⟨hl, hr, he⟩ := h p
  refine ⟨hl, hr, disjoint_iff.mpr ?_⟩
  have hc := congrArg (Submodule.restrictScalars R) he
  rw [restrictScalars_bot] at hc
  exact hc

end Submodule
