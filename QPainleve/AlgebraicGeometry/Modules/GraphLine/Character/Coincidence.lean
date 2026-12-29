/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Character.Basic
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Coincidence
public import QPainleve.AlgebraicGeometry.IdealSheaf.OfIdealSpec
import QPainleve.AlgebraicGeometry.IdealSheaf.SectionIntersection.Affine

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

/-- It suffices to compare the actions of any family of algebra generators. -/
theorem graphCoincidenceIdeal_eq_of_adjoin_eq_top
    (P Q : (π).graphLineProperty.FullSubcategory)
    {t : Set B} (ht : Algebra.adjoin S t = ⊤) :
    (π).graphCoincidenceIdeal P Q = ofIdealSpec
      (Ideal.span ((fun x ↦ (π).graphLineCharacter Q x - (π).graphLineCharacter P x) '' t)) := by
  let χ (L : (π).graphLineProperty.FullSubcategory) : B →ₐ[S] S :=
    { (π).graphLineCharacter L with commutes' := graphLineCharacter_algebraMap L }
  rw [graphCoincidenceIdeal_def, ← graphLineEquiv_inverse_ker _ P,
    ← graphLineEquiv_inverse_ker _ Q, ← specMap_graphLineCharacter,
    ← specMap_graphLineCharacter]
  have h := map_sup_ker_specOverMap (χ P) (χ Q) ht
  rw [specOverMap_left, specOverMap_left] at h
  exact h

variable (P Q : (Spec.algebraMap S B).graphLineProperty.FullSubcategory) {t : Set B}

/-- Coincidence after specialization can be tested on algebra generators. -/
theorem graphCoincidenceIdeal_le_ker_specMap_iff_of_adjoin_eq_top
    (ht : Algebra.adjoin S t = ⊤) {T : Type u} [CommRing T] (g : S →+* T) :
    (π).graphCoincidenceIdeal P Q ≤ (Spec.map (CommRingCat.ofHom g)).ker ↔
      ∀ x ∈ t, g ((π).graphLineCharacter P x) = g ((π).graphLineCharacter Q x) := by
  rw [graphCoincidenceIdeal_eq_of_adjoin_eq_top P Q ht, ofIdealSpec,
    Ideal.ofIdealTop_le_ker_Spec_map_iff, Ideal.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, CommRingCat.hom_ofHom,
    RingHom.sub_mem_ker_iff, eq_comm]

/-- The character values on generators determine the graph ideal. -/
theorem graphLineIdeal_eq_iff_of_adjoin_eq_top (ht : Algebra.adjoin S t = ⊤) :
    (π).graphLineIdeal P = (π).graphLineIdeal Q ↔
      ∀ x ∈ t, (π).graphLineCharacter P x = (π).graphLineCharacter Q x := by
  rw [← graphCoincidenceIdeal_eq_bot_iff, graphCoincidenceIdeal_eq_of_adjoin_eq_top P Q ht,
    Ideal.ofIdealSpec_eq_bot_iff, ← le_bot_iff, Ideal.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_bot,
    sub_eq_zero]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- Closed supports agree when the actions of generators agree modulo nilpotents. -/
theorem support_graphLineIdeal_eq_iff_of_adjoin_eq_top (ht : Algebra.adjoin S t = ⊤) :
    ((π).graphLineIdeal P).support = ((π).graphLineIdeal Q).support ↔
      ∀ x ∈ t, IsNilpotent ((π).graphLineCharacter Q x - (π).graphLineCharacter P x) := by
  rw [← support_graphCoincidenceIdeal_eq_top_iff,
    graphCoincidenceIdeal_eq_of_adjoin_eq_top P Q ht,
    Ideal.support_ofIdealSpec_eq_top_iff, Ideal.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, mem_nilradical]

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
  obtain ⟨i, rfl⟩ : ∃ i : R ⟶ A, Spec.map i = f := ⟨_, Spec.map_preimage f⟩
  let : Algebra R A := i.hom.toAlgebra
  simpa only [Set.mem_univ, forall_const, DFunLike.ext_iff, RingHom.comp_apply] using!
    graphCoincidenceIdeal_le_ker_specMap_iff_of_adjoin_eq_top (S := R) (B := A) M N
      (Algebra.adjoin_univ R A) g.hom

/-- Equality of annihilator ideals is equality of the two characters. -/
theorem graphLineIdeal_eq_iff_graphLineCharacter_eq :
    f.graphLineIdeal M = f.graphLineIdeal N ↔
      f.graphLineCharacter M = f.graphLineCharacter N := by
  obtain ⟨i, rfl⟩ : ∃ i : R ⟶ A, Spec.map i = f := ⟨_, Spec.map_preimage f⟩
  let : Algebra R A := i.hom.toAlgebra
  simpa only [Set.mem_univ, forall_const, DFunLike.ext_iff] using!
    graphLineIdeal_eq_iff_of_adjoin_eq_top (S := R) (B := A) M N
      (Algebra.adjoin_univ R A)

/-- Topological equality only sees the two characters modulo nilpotents. -/
theorem support_graphLineIdeal_eq_iff_isNilpotent :
    (f.graphLineIdeal M).support = (f.graphLineIdeal N).support ↔
      ∀ a : A, IsNilpotent (f.graphLineCharacter N a - f.graphLineCharacter M a) := by
  obtain ⟨i, rfl⟩ : ∃ i : R ⟶ A, Spec.map i = f := ⟨_, Spec.map_preimage f⟩
  let : Algebra R A := i.hom.toAlgebra
  simpa only [Set.mem_univ, forall_const] using!
    support_graphLineIdeal_eq_iff_of_adjoin_eq_top (S := R) (B := A) M N
      (Algebra.adjoin_univ R A)

end AlgebraicGeometry.Scheme.Hom
