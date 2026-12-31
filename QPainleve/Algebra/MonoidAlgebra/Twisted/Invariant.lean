/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # Invariant submodules of twisted monoid algebra representations -/

public section

namespace TauCeti.TwistedMonoidAlgebra

variable {R G M : Type*} [CommSemiring R] [Monoid G] {α : G → G → Rˣ} [IsFactorSet α]
    [AddCommMonoid M] [Module R M] {ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M}
    {S : Submodule R M}

/-- A submodule is invariant under the whole algebra exactly when it is
invariant under the operators of the monoid elements. -/
theorem forall_mem_invtSubmodule_iff_of :
    (∀ l, S ∈ (ρ l).invtSubmodule) ↔ ∀ g, S ∈ (ρ (of g)).invtSubmodule := by
  refine ⟨fun h g ↦ h (of g), fun hs l x hx ↦ ?_⟩
  have he : S.comap (ρ.toLinearMap.flip x) = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem (basis R G α)).mpr fun g ↦ ?_
    rw [basis_apply]
    exact hs g hx
  change l ∈ S.comap (ρ.toLinearMap.flip x)
  rw [he]
  exact Submodule.mem_top

open scoped Pointwise in
/-- In a twisted group algebra representation, the inverse group element
undoes the action on submodules since the twisting scalar is a unit. -/
@[simp] theorem map_character_map_inv_character
    {K H V : Type*} [CommSemiring K] [Group H] {β : H → H → Kˣ} [IsFactorSet β]
    [AddCommMonoid V] [Module K V] (a : twistedMonoidAlgebra K H β →ₐ[K] Module.End K V)
    (m : H) (S : Submodule K V) :
    (S.map (a (of m))).map (a (of m⁻¹)) = S := by
  change a (of m⁻¹) • a (of m) • S = S
  rw [← mul_smul, ← map_mul, TwistedMonoidAlgebra.of_mul_of, inv_mul_cancel,
    TwistedMonoidAlgebra.of_one, map_smul, map_one,
    Algebra.smul_def, mul_smul, one_smul]
  exact Submodule.units_map_algebraMap_smul (A := Module.End K V) _ S

end TauCeti.TwistedMonoidAlgebra
