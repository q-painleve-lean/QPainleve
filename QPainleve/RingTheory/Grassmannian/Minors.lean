/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
public import QPainleve.RingTheory.FittingIdeal.Rank
import TauCeti.Algebra.Module.Projective.Complement

/-! # Minors of a point of the Grassmannian -/

public section

open LinearMap Submodule
open scoped Module.Grassmannian

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace Grassmannian

variable {r s : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

include hd

/-- A direct summand of rank r has unit r-minors in the ambient module. -/
theorem minorsIdeal_toSubmodule (P : G(s, M; R)) :
    P.toSubmodule.minorsIdeal r = ⊤ := by
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  have he := minorsIdeal_map_of_leftInverse (φ := P.toSubmodule.subtype)
    (ψ := P.toSubmodule.projectionOnto Q hQ) (projectionOnto_apply_left hQ) ⊤ r
  rw [← range_eq_map, range_subtype] at he
  rw [he, minorsIdeal_top_eq_top_iff_forall_rankAtStalk_le]
  exact fun p ↦ (P.rankAtStalk_toSubmodule hd p).ge

end Grassmannian

end Module
