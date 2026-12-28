/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Criterion
import TauCeti.Algebra.Module.Projective.Complement

/-! # The exchanged step in terms of the two shifted operators -/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r s : ℕ}
    {T : End R M} {a b : R} [Module.Finite R M] [Projective R M]
    (hd : ∀ x, rankAtStalk (R := R) M x = s + r)

include hd in
/-- When the lower factor has smaller rank, exchange is equivalent
to the shifted image filling that factor, over the whole base. -/
theorem HasScalarSteps.canExchange_iff_range_eq {P : G(s, M; R)}
    (h : P.HasScalarSteps T a b) (hrs : r ≤ s) :
    CanExchange T a b r s ↔ range (T - b • 1) = P.toSubmodule := by
  refine ⟨fun hx ↦ ?_, CanExchange.of_range_eq⟩
  let f := (T - b • 1).codRestrict P.toSubmodule
    (fun x ↦ (HasScalarSteps.iff_range_ker.mp h).1 (mem_range_self _ x))
  obtain ⟨Q, hQ⟩ := P.toSubmodule.isComplemented_of_projective_quotient
  have hl : Function.LeftInverse (P.toSubmodule.projectionOnto Q hQ) P.toSubmodule.subtype :=
    Submodule.projectionOnto_apply_left hQ
  have he : T - b • 1 = P.toSubmodule.subtype ∘ₗ f := rfl
  rw [h.canExchange_iff_minorsIdeal_eq_top hd, h.minorsIdeal_sub_eq hd le_rfl,
    min_eq_left hrs, he, range_comp, Submodule.minorsIdeal_map_of_leftInverse hl,
    minorsIdeal_range_eq_top_iff_surjective f (P.rankAtStalk_toSubmodule hd)] at hx
  rw [he, range_comp, range_eq_top.mpr hx, Submodule.map_top, Submodule.range_subtype]

namespace CanExchange

variable (h : CanExchange T a b r s) (P : {P : G(s, M; R) // P.HasScalarSteps T a b})

/-- The second factor moving down is the whole kernel if its rank
is at least the rank of the first factor. -/
theorem exchange_eq_ker (hrs : r ≤ s) :
    (h.exchange hd P).val.toSubmodule = ker (T - b • 1) :=
  h.exchange_eq_ker_of_range_eq hd P ((P.property.canExchange_iff_range_eq hd hrs).mp h)

/-- The second factor moving down is the shifted image if its rank
is at most the rank of the first factor. -/
theorem exchange_eq_range (hsr : s ≤ r) :
    (h.exchange hd P).val.toSubmodule = range (T - a • 1) :=
  (((h.exchange hd P).property.canExchange_iff_range_eq
    (by simpa only [add_comm r s] using hd) hsr).mp h.symm).symm

/-- An admissible exchange of two equal labels of equal rank fixes
the middle step. The labels can still be permuted. -/
@[simp] theorem exchange_self (h : CanExchange T a a s s)
    (hd : ∀ x, rankAtStalk (R := R) M x = s + s)
    (P : {P : G(s, M; R) // P.HasScalarSteps T a a}) :
    h.exchange hd P = P :=
  Subtype.ext ((h.exchange_eq_iff hd P).mpr P.property)

end CanExchange

end Module.Grassmannian
