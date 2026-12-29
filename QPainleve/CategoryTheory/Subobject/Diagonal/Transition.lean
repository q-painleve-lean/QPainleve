/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Naturality
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import QPainleve.CategoryTheory.Subobject.Diagonal.Ambient
import QPainleve.CategoryTheory.Subobject.Diagonal.Sequence
import QPainleve.CategoryTheory.Abelian.Pushout

/-! # Comparing two interval computations at the same cut

Enlarging the auxiliary family from V to W adds the diagonal on W/V.
The comparison square always preserves the kernel. The obstruction to a
pushout is precisely failure of surjectivity on this added interval.
-/

public noncomputable section

open CategoryTheory.Limits

universe w

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] [HasCoproducts.{w} C] {M : C}

variable {I : Type*} [HasProductsOfShape I C]
    {U V W : I → Subobject M} (h : U ≤ V) (k : V ≤ W)

local notation "a" => intervalProductMap h (le_trans h k) le_rfl k
local notation "b" => intervalProductMap (le_trans h k) k h le_rfl

/-- The transition along a fixed lower subobject is always cartesian. -/
theorem isPullback_intervalRestriction :
    IsPullback (ofLE _ _ (iInf_mono k)) (intervalRestriction h)
      (intervalRestriction (h.trans k)) (a) := by
  refine IsPullback.of_right ?_ (intervalRestriction_naturality h _ le_rfl k)
    (isPullback_quotientDiagonal (h.trans k))
  simpa using isPullback_quotientDiagonal h

/-- For finite products, or whenever projection onto the added interval is
epic, the square is a pushout iff the added interval differential is epic. -/
theorem isPushout_intervalRestriction_iff [Epi (b)] :
    IsPushout (ofLE _ _ (iInf_mono k)) (intervalRestriction h)
      (intervalRestriction (h.trans k)) (a) ↔ Epi (intervalRestriction k) := by
  rw [(isPullback_intervalRestriction h k).isPushout_iff_epi_of_kernel _ _
    (intervalProductMapIsKernel h k), ← intervalRestriction_naturality (h.trans k) k h le_rfl]
  simp

/-- An epic differential on the added interval makes the transition
bicartesian, with no finiteness assumption on the product. -/
theorem bicartesianSq_intervalRestriction [Epi (intervalRestriction k)] :
    BicartesianSq (ofLE _ _ (iInf_mono k)) (intervalRestriction h)
      (intervalRestriction (h.trans k)) (a) := by
  have he : intervalRestriction (h.trans k) ≫ (b) = intervalRestriction k := by
    simpa using (intervalRestriction_naturality (h.trans k) k h le_rfl).symm
  have hb : Epi (b) := epi_of_epi_fac he
  exact BicartesianSq.of_isPullback_isPushout (isPullback_intervalRestriction h k)
    ((isPushout_intervalRestriction_iff h k).mpr inferInstance)

end CategoryTheory.Subobject
