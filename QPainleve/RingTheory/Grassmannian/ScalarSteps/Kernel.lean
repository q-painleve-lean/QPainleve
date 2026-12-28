/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Basic
public import QPainleve.RingTheory.Grassmannian.Split

/-! # Uniqueness of both orders from the image of one shifted endomorphism -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {P : G(s, M; R)} {T : End R M} {a b : R}

namespace HasScalarSteps

/-- If the lower step is the full image, it is the only one of this corank. -/
theorem eq_of_range (he : range (T - b • 1) = P.toSubmodule)
    {P' : G(s, M; R)} (hp : P'.HasScalarSteps T a b) : P = P' :=
  eq_of_le (he ▸ (iff_range_ker.mp hp).1)

/-- The dual uniqueness test uses the full kernel. -/
theorem eq_of_ker (he : ker (T - a • 1) = P.toSubmodule)
    {P' : G(s, M; R)} (hp : P'.HasScalarSteps T a b) : P' = P :=
  eq_of_le ((iff_range_ker.mp hp).2.trans_eq he)

variable [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

theorem ofRangeEq_hasScalarSteps (hp : P.HasScalarSteps T a b)
    (he : range (T - b • 1) = P.toSubmodule) : (ofRangeEq hd _ he).HasScalarSteps T b a := by
  rw [iff_range_ker, toSubmodule_ofRangeEq]
  exact ⟨hp.range_le_ker, le_rfl⟩

include hd in
/-- The order b,a has a unique solution, namely the b-eigenspace. -/
theorem existsUnique_of_range (hp : P.HasScalarSteps T a b)
    (he : range (T - b • 1) = P.toSubmodule) : ∃! Q : G(r, M; R), Q.HasScalarSteps T b a :=
  ⟨ofRangeEq hd _ he, ofRangeEq_hasScalarSteps hd hp he,
    fun _ hq ↦ eq_of_ker (toSubmodule_ofRangeEq hd _ he).symm hq⟩

include hd in
theorem existsUnique_of_isUnit (hp : P.HasScalarSteps T a b) (hab : IsUnit (a - b)) :
    ∃! Q : G(r, M; R), Q.HasScalarSteps T b a :=
  hp.existsUnique_of_range hd (hp.range_eq_of_isUnit hab)

end HasScalarSteps

end Module.Grassmannian
