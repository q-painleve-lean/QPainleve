/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Restricting a cartesian square to a pair of open charts -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- On the inverse images of base charts the vertical maps are the usual
restrictions, even when V is smaller than the full inverse image of U. -/
theorem IsPullback.morphismRestrict_resLE (H : IsPullback p q f g)
    {U : S.Opens} {V : T.Opens} (e : V ≤ g ⁻¹ᵁ U) :
    IsPullback (p.resLE _ _ (H.toCommSq.preimage_le_preimage_of_le e))
      (q ∣_ V) (f ∣_ U) (g.resLE U V e) := by
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
    Scheme.Hom.isPullback_resLE H e (le_refl (f ⁻¹ᵁ U))
      (Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w e)

end CategoryTheory
