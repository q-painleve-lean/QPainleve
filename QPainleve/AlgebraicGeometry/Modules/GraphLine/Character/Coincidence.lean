/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Character.Basic
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Coincidence
public import QPainleve.AlgebraicGeometry.IdealSheaf.OfIdealSpec
import QPainleve.RingTheory.Ideal.Section

/-! # The affine coincidence ideal in terms of the two characters -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.IdealSheafData

variable {A R : CommRingCat.{u}} (f : Spec A ⟶ Spec R)
    (M N : f.graphLineProperty.FullSubcategory)

local notation "s(" M ")" => Discrete.as (Prod.fst (f.graphLineEquiv.inverse.obj M))

/-- To intersect the two affine graphs and project back to the base,
evaluate the ideal of the first along the second. -/
theorem graphCoincidenceIdeal_eq_ofIdealSpec_map_ker :
    f.graphCoincidenceIdeal M N = ofIdealSpec
      (Ideal.map (f.graphLineCharacter N) (RingHom.ker (f.graphLineCharacter M))) := by
  have := (s(N)).section_.isClosedImmersion_of_comp_eq_id (s(N)).id
  rw [graphCoincidenceIdeal_def, ← graphLineEquiv_inverse_ker f N, SplitEpi.map_sup_ker,
    graphLineIdeal_eq_ofIdealSpec_ker, ← specMap_graphLineCharacter, comap_ofIdealSpec]
  rfl

section Algebra

variable {B S : Type u} [CommRing B] [CommRing S] [Algebra S B]

local notation "π" => Spec.algebraMap S B

/-- The character of a graph on an affine algebra respects the base. -/
@[simp] theorem graphLineCharacter_algebraMap
    (P : (π).graphLineProperty.FullSubcategory) (r : S) :
    (π).graphLineCharacter P (algebraMap S B r) = r := by
  simpa only [Spec.preimage_map, CommRingCat.hom_ofHom] using
    (π).graphLineCharacter_preimage P r

/-- It suffices to compare the actions of any family of algebra generators. -/
theorem graphCoincidenceIdeal_eq_of_adjoin_eq_top
    (P Q : (π).graphLineProperty.FullSubcategory)
    {t : Set B} (ht : Algebra.adjoin S t = ⊤) :
    (π).graphCoincidenceIdeal P Q = ofIdealSpec
      (Ideal.span ((fun x ↦ (π).graphLineCharacter Q x - (π).graphLineCharacter P x) '' t)) := by
  let χ (L : (π).graphLineProperty.FullSubcategory) : B →ₐ[S] S :=
    { (π).graphLineCharacter L with commutes' := graphLineCharacter_algebraMap L }
  rw [graphCoincidenceIdeal_eq_ofIdealSpec_map_ker]
  exact congrArg (ofIdealSpec (R := .of S))
    ((χ P).map_ker_eq_span_sub (χ Q) ht)

end Algebra

/-- On an affine scheme over an affine base the projected intersection
is cut out by differences of the two actions of functions. -/
theorem graphCoincidenceIdeal_eq_ofIdealSpec_span_range_sub :
    f.graphCoincidenceIdeal M N =
      ofIdealSpec (Ideal.span (Set.range fun x ↦ f.graphLineCharacter N x -
        f.graphLineCharacter M x)) := by
  obtain ⟨i, rfl⟩ : ∃ i : R ⟶ A, Spec.map i = f := ⟨_, Spec.map_preimage f⟩
  let : Algebra R A := i.hom.toAlgebra
  rw [← Set.image_univ]
  exact graphCoincidenceIdeal_eq_of_adjoin_eq_top (S := R) (B := A) M N
    (Algebra.adjoin_univ R A)

/-- A map from an affine test scheme factors through the coincidence
locus precisely when the characters become equal in its coordinate ring. -/
theorem graphCoincidenceIdeal_le_ker_specMap_iff {T : CommRingCat.{u}} (g : R ⟶ T) :
    f.graphCoincidenceIdeal M N ≤ (Spec.map g).ker ↔
      g.hom.comp (f.graphLineCharacter M) = g.hom.comp (f.graphLineCharacter N) := by
  rw [graphCoincidenceIdeal_eq_ofIdealSpec_span_range_sub, ofIdealSpec,
    Ideal.ofIdealTop_le_ker_Spec_map_iff,
    Ideal.span_le, Set.range_subset_iff]
  rw [eq_comm]
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, DFunLike.ext_iff,
    RingHom.comp_apply]

/-- Equality of annihilator ideals is equality of the two characters. -/
theorem graphLineIdeal_eq_iff_graphLineCharacter_eq :
    f.graphLineIdeal M = f.graphLineIdeal N ↔
      f.graphLineCharacter M = f.graphLineCharacter N := by
  rw [← graphCoincidenceIdeal_eq_bot_iff, graphCoincidenceIdeal_eq_ofIdealSpec_span_range_sub,
    ofIdealSpec_eq_bot_iff, ← le_bot_iff, Ideal.span_le, Set.range_subset_iff, eq_comm]
  simp only [SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero, DFunLike.ext_iff]

/-- Topological equality only sees the two characters modulo nilpotents. -/
theorem support_graphLineIdeal_eq_iff_isNilpotent :
    (f.graphLineIdeal M).support = (f.graphLineIdeal N).support ↔
      ∀ a : A, IsNilpotent (f.graphLineCharacter N a - f.graphLineCharacter M a) := by
  rw [← support_graphCoincidenceIdeal_eq_top_iff,
    graphCoincidenceIdeal_eq_ofIdealSpec_span_range_sub,
    support_ofIdealSpec_eq_top_iff, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, mem_nilradical]

end AlgebraicGeometry.Scheme.Hom
