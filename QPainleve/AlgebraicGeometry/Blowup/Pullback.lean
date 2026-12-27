/-
Copyright (c) 2026 Yuma Mizuno and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno, The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import QPainleve.AlgebraicGeometry.Morphisms.Pullback.IsoLocus

/-!
# Base change of a blowup near its center

The base-change comparison is cartesian if the pulled-back center is already an
effective Cartier divisor on the fiber product. In particular, it is cartesian when
the base change is an isomorphism over the support of the center.
This uses Tau Ceti's universal property of blowups and its closed immersion into the fiber
product. See the Stacks Project, [Tag 0806](https://stacks.math.columbia.edu/tag/0806).
-/

public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- The comparison to the base-changed blowup is an isomorphism exactly when
the square of the two blowup projections is cartesian. -/
theorem isIso_blowupBaseChangeHom_iff_isPullback (I : X.IdealSheafData) (g : Y ⟶ X) :
    IsIso (I.blowupBaseChangeHom g) ↔
      IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase := by
  constructor
  · intro h
    exact I.isPullback_blowupMap_of_isIso g
  · intro h
    have he : I.blowupBaseChangeHom g = h.isoPullback.hom := by
      apply pullback.hom_ext <;> simp
    rw [he]
    infer_instance

/-- The blowup comparison is cartesian exactly when the center pulls back to an
effective Cartier divisor on the fiber product. -/
theorem isPullback_blowupMap_iff (I : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase ↔
      ((I.comap g).comap (pullback.fst g I.blowupToBase)).IsEffectiveCartier := by
  constructor
  · intro h
    rw [← h.isoPullback_inv_fst, comap_comp]
    exact (I.comap g).isEffectiveCartier_comap_blowupToBase.comap _
  · intro h
    let lift := (I.comap g).blowupLift (pullback.fst g I.blowupToBase) h
    have hfst : lift ≫ (I.comap g).blowupToBase = pullback.fst g I.blowupToBase :=
      blowupLift_blowupToBase _ _ _
    have hcomp : lift ≫ I.blowupBaseChangeHom g = 𝟙 _ := by
      apply I.pullback_blowupToBase_hom_ext g
      · simp [hfst]
      · rwa [Category.assoc, blowupBaseChangeHom_fst_assoc, reassoc_of% hfst, comap_comp]
    have hIso : IsIso (I.blowupBaseChangeHom g) :=
      ⟨lift, (cancel_mono (I.blowupBaseChangeHom g)).mp (by simp [Category.assoc, hcomp]), hcomp⟩
    exact (I.isIso_blowupBaseChangeHom_iff_isPullback g).mp hIso

/-- A flat morphism along which the center is already Cartier identifies its source
with the base change of the blowup. -/
theorem isPullback_blowupLift (I : X.IdealSheafData) (g : Y ⟶ X) [Flat g]
    (hg : (I.comap g).IsEffectiveCartier) :
    IsPullback (𝟙 Y) (I.blowupLift g hg) g I.blowupToBase := by
  have : IsIso (I.comap g).blowupToBase := (isIso_blowupToBase_iff _).mpr hg
  let e := asIso (I.comap g).blowupToBase
  have hlift : e.inv ≫ I.blowupMap g = I.blowupLift g hg :=
    I.eq_blowupLift hg (by simp [e, Category.assoc])
  exact (I.isPullback_blowupMap_of_flat g).of_iso' e.symm (.refl _) (.refl _) (.refl _)
    (by simp [e]) (by simpa using hlift) (by simp) (by simp)

/-- A blowup commutes with base change by a morphism which is an isomorphism over the
support of its center. -/
theorem isPullback_blowupMap_of_support_subset_isoLocus (I : X.IdealSheafData) (g : Y ⟶ X)
    (h : (I.support : Set X) ⊆ g.isoLocus) :
    IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase := by
  rw [isPullback_blowupMap_iff, ← comap_comp, pullback.condition, comap_comp]
  refine I.isEffectiveCartier_comap_blowupToBase.comap_of_support_subset_isoLocus _ ?_
  refine Set.Subset.trans ?_
    (Scheme.Hom.preimage_isoLocus_le_of_isPullback _
      ((IsPullback.of_hasPullback g I.blowupToBase).flip))
  rw [support_comap, TopologicalSpace.Closeds.coe_preimage, Scheme.Hom.coe_preimage]
  exact Set.preimage_mono h

end AlgebraicGeometry.Scheme.IdealSheafData
