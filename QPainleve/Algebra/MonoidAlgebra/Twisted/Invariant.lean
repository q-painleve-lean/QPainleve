/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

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

end TauCeti.TwistedMonoidAlgebra
