/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Shift
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Orthogonal
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import QPainleve.AlgebraicGeometry.Scheme.ClosedPoint

/-! # The shifted Hom spaces between points on a curve

The calculation is local at the source. It allows a singular ambient curve away
from that point and keeps track of nonrational residue fields.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u w

namespace AlgebraicGeometry.Scheme.Modules

open DerivedCategory

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (p : X)

local notation "A" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField A)
local notation "P" => (skyscraperResidueField p)

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "D" => (Functor.obj F P)

local notation "E" q => (Functor.obj F (skyscraperResidueField q))

open TauCeti.AlgebraicGeometry

/-- Away from the two possible degrees of self-maps, the Hom space vanishes
without a ground field or a residue finiteness hypothesis. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_dim_le_one
    [IsRegularLocalRing A] (hd : ringKrullDim A ≤ 1) (q : X) (i : ℤ)
    (h : ¬ (p = q ∧ (i = 0 ∨ i = 1))) : Subsingleton (D ⟶ (E q)⟦i⟧) := by
  by_cases he : p = q
  · subst q
    apply subsingleton_hom_skyscraperResidueField_shift_of_outside
    refine or_iff_not_imp_left.mpr fun hi ↦ hd.trans_lt ?_
    exact_mod_cast (show 1 < i.toNat by simp at h; lia)
  · exact subsingleton_hom_skyscraperResidueField_shift_of_ne he i

section

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- At a regular point of local dimension at most one with module-finite residue field,
all shifted Hom spaces to another point are finite. -/
theorem moduleFinite_hom_skyscraperResidueField_shift_of_dim_le_one
    [IsRegularLocalRing A] (hd : ringKrullDim A ≤ 1) [Module.Finite k κ]
    (q : X) (i : ℤ) : Module.Finite k (D ⟶ (E q)⟦i⟧) := by
  by_cases h : p = q ∧ (i = 0 ∨ i = 1)
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · have := moduleFinite_ext_zero_skyscraperResidueField p k
      exact Module.Finite.equiv (Ext.homLinearEquiv.{w, u} (n := 0))
    · have := moduleFinite_ext_one_skyscraperResidueField p k
      exact Module.Finite.equiv (Ext.homLinearEquiv.{w, u} (n := 1))
  · have := subsingleton_hom_skyscraperResidueField_shift_of_dim_le_one p hd q i h
    infer_instance

end

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "d" => (Scheme.Hom.residueDegree (X ↘ Spec (CommRingCat.of k)) p)

/-- This finrank table computes dimensions when the residue extension at the
regular source point is finite. For an infinite extension and coincident points,
the zero finrank in degrees zero and one represents infinite-dimensional spaces.
For distinct points or any other degree the Hom space vanishes. -/
theorem finrank_hom_skyscraperResidueField_shift_of_dim_one
    [IsRegularLocalRing A] (hd : ringKrullDim A = 1) (q : X) [Decidable (p = q)] (i : ℤ) :
    Module.finrank k (D ⟶ (E q)⟦i⟧) =
      if p = q ∧ (i = 0 ∨ i = 1) then d else 0 := by
  split
  next h =>
    obtain ⟨rfl, rfl | rfl⟩ := h
    · exact (Ext.homLinearEquiv.{w, u} (R := k) (X := P) (Y := P) (n := 0)).finrank_eq.symm.trans
        (finrank_ext_zero_skyscraperResidueField p k)
    · refine (Ext.homLinearEquiv.{w, u} (R := k) (X := P) (Y := P)
        (n := 1)).finrank_eq.symm.trans ?_
      simpa using finrank_ext_one_skyscraperResidueField_of_regular p k
        (n := 1) (by simpa using hd)
  next h =>
    have := subsingleton_hom_skyscraperResidueField_shift_of_dim_le_one p hd.le q i h
    exact Module.finrank_zero_of_subsingleton

/-- On a smooth curve the complete dimension table applies at every closed point,
including those of higher residue degree. -/
theorem moduleFinite_and_finrank_hom_skyscraperResidueField_shift_of_smooth_curve
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] (hp : IsClosed {p})
    (q : X) [Decidable (p = q)] (i : ℤ) :
    Module.Finite k (D ⟶ (E q)⟦i⟧) ∧
      Module.finrank k (D ⟶ (E q)⟦i⟧) =
        if p = q ∧ (i = 0 ∨ i = 1) then d else 0 := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 1).mp inferInstance
  have := isRegularLocalRing_stalk_of_smooth f p
  have : Module.Finite k κ := X.moduleFinite_residueField_of_isClosed hp
  have h : ringKrullDim A = 1 := by simpa using hd p hp
  exact ⟨moduleFinite_hom_skyscraperResidueField_shift_of_dim_le_one p k h.le q i,
    finrank_hom_skyscraperResidueField_shift_of_dim_one p k h q i⟩

/-- For a rational regular point on a curve, exactly the two indicated shifts
give a copy of the ground field. A basis of the tangent line is not specified. -/
theorem nonempty_linearEquiv_hom_skyscraperResidueField_shift_iff
    [IsRegularLocalRing A] (hd : ringKrullDim A = 1) (hr : d = 1) (q : X) (i : ℤ) :
    Nonempty (k ≃ₗ[k] (D ⟶ (E q)⟦i⟧)) ↔ p = q ∧ (i = 0 ∨ i = 1) := by
  classical
  rw [Module.nonempty_linearEquiv_iff_finrank_eq_one,
    finrank_hom_skyscraperResidueField_shift_of_dim_one p k hd, hr]
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false zero_ne_one h

end AlgebraicGeometry.Scheme.Modules
