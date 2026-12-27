/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Detecting the splitting type by cohomology on the projective line

The second finite difference of the number of sections of successive twists
counts the summands of any prescribed degree.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Module

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- Write the standard rank-n bundle as a sum of degree-zero twists. -/
noncomputable def freeIsoBiproductZero (R : Type u) [CommRing R] (n : ℕ) :
    (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine R) n).obj.obj ≅
      ⨁ fun _ : Fin n ↦
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 0 :=
  biproduct.uniqueUpToIso _
    (FiniteLocallyFreeSheaf.isBilimitFreeBicone (projectiveLine R) (ULift.{u} (Fin n))) ≪≫
      biproduct.whiskerEquiv Equiv.ulift fun _ ↦ (Proj.unitIsoTwistingSheafZero _).symm

section

variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin n)
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

@[reassoc (attr := simp)]
theorem freeIsoBiproductZero_hom_π :
    (freeIsoBiproductZero R n).hom ≫ biproduct.π _ i =
      (FiniteLocallyFreeSheaf.freeBicone (projectiveLine R) (ULift.{u} (Fin n))).π ⟨i⟩ ≫
        (Proj.unitIsoTwistingSheafZero 𝒜).hom := by
  unfold freeIsoBiproductZero
  erw [Iso.trans_hom, Category.assoc, biproduct.whiskerEquiv_hom_eq_lift,
    biproduct.lift_π, biproduct.uniqueUpToIso_hom, biproduct.lift_π_assoc]
  rfl

@[reassoc (attr := simp)]
theorem ι_freeIsoBiproductZero_inv :
    biproduct.ι _ i ≫ (freeIsoBiproductZero R n).inv =
      (Proj.unitIsoTwistingSheafZero 𝒜).inv ≫
        (FiniteLocallyFreeSheaf.freeBicone (projectiveLine R) (ULift.{u} (Fin n))).ι ⟨i⟩ := by
  unfold freeIsoBiproductZero
  erw [Iso.trans_inv, biproduct.whiskerEquiv_inv, biproduct.ι_desc_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc, biproduct.uniqueUpToIso_inv,
    biproduct.ι_desc]
  rfl

end

variable {R : Type*} [CommRing R] {J : Type*}
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- All cohomology ranks of a split bundle after an arbitrary twist. -/
theorem finrank_cohomology_tensor_of_split [Fintype J] [Nontrivial R]
    {E : (projectiveLine R).Modules} (d : J → ℤ)
    (e : E ≅ ⨁ fun j ↦ 𝒪(d j)) (t : ℤ) (q : ℕ) :
    finrank R (Cohomology (E ⊗ 𝒪(t)) q) =
      ∑ j, twistingSheafCohomologyRankFormula (d j + t) q := by
  let T := tensorRight (𝒪(t))
  let F := fun j ↦ 𝒪(d j)
  let G := fun j ↦ 𝒪(d j + t)
  let a : E ⊗ 𝒪(t) ≅ ⨁ G := T.mapIso e ≪≫ T.mapBiproduct F ≪≫
    biproduct.mapIso (fun j ↦ Proj.twistingSheaf.tensorObjIso
      (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) (d j) t)
  rw [(cohomologyBaseLinearEquivOfIso R a q).finrank_eq,
    (cohomologyBiproductLinearEquiv R G q).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ finrank_cohomology_twistingSheaf R _ _

variable [Nontrivial R] {E : (projectiveLine R).Modules}

/-- The second difference of the ranks of global sections recovers the
multiplicity of the summand of degree `a`. -/
theorem card_degree_eq_of_split [Fintype J] (d : J → ℤ) (e : E ≅ ⨁ fun j ↦ 𝒪(d j)) (a : ℤ) :
    Fintype.card {j // d j = a} =
      finrank R (Cohomology (E ⊗ 𝒪(-a)) 0) +
      finrank R (Cohomology (E ⊗ 𝒪(-a - 2)) 0) -
      2 * finrank R (Cohomology (E ⊗ 𝒪(-a - 1)) 0) := by
  simp only [finrank_cohomology_tensor_of_split d e, twistingSheafCohomologyRankFormula_zero]
  have h : (∑ j, (d j + -a + 1).toNat) + (∑ j, (d j + (-a - 2) + 1).toNat) =
      Fintype.card {j // d j = a} + 2 * ∑ j, (d j + (-a - 1) + 1).toNat := by
    have hb := Finset.sum_boole (R := ℕ) (fun j ↦ d j = a) Finset.univ
    rw [Nat.cast_id] at hb
    rw [Fintype.card_subtype, ← hb, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split <;> omega
  omega

variable {K : Type*} [Finite J] [Finite K]

/-- On split bundles, the section ranks of all twists determine the degrees
up to a reindexing, including when the base ring has nilpotents. -/
theorem exists_equiv_of_finrank_twists_eq {E' : (projectiveLine R).Modules}
    {d : J → ℤ} {d' : K → ℤ} (e : E ≅ ⨁ fun j ↦ 𝒪(d j)) (e' : E' ≅ ⨁ fun j ↦ 𝒪(d' j))
    (h : ∀ t : ℤ, finrank R (Cohomology (E ⊗ 𝒪(t)) 0) =
      finrank R (Cohomology (E' ⊗ 𝒪(t)) 0)) :
    ∃ σ : J ≃ K, ∀ j, d' (σ j) = d j := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_occCount_eq (u := d) (v := d') (by
    intro a
    rw [Function.occCount_def, Function.occCount_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, card_degree_eq_of_split d e, card_degree_eq_of_split d' e',
      h, h, h])
  exact ⟨σ, congrFun hσ⟩

variable (R) in
/-- Two direct sums of twists are isomorphic exactly when their degree
families agree up to permutation. -/
theorem nonempty_iso_biproduct_twistingSheaf_iff
    (d : J → ℤ) (d' : K → ℤ) :
    Nonempty ((⨁ fun j ↦ 𝒪(d j)) ≅ ⨁ fun j ↦ 𝒪(d' j)) ↔
      ∃ σ : J ≃ K, ∀ j, d' (σ j) = d j := by
  constructor
  · rintro ⟨e⟩
    exact exists_equiv_of_finrank_twists_eq (d := d) (d' := d') (Iso.refl _) e fun _ ↦ rfl
  · rintro ⟨σ, h⟩
    exact ⟨biproduct.whiskerEquiv σ (fun j ↦ eqToIso (congrArg (fun n ↦ 𝒪(n)) (h j)))⟩

/-- If the twist by `-1` has cohomology ranks `(1, 0)`, the only nontrivial
summand has degree one. The index type need not be ordered. -/
theorem exists_degree_one_of_split (d : J → ℤ) (e : E ≅ ⨁ fun j ↦ 𝒪(d j))
    (h₀ : finrank R (Cohomology (E ⊗ 𝒪(-1)) 0) = 1)
    (h₁ : finrank R (Cohomology (E ⊗ 𝒪(-1)) 1) = 0) :
    ∃ j, d j = 1 ∧ ∀ i, i ≠ j → d i = 0 := by
  classical
  let := Fintype.ofFinite J
  rw [finrank_cohomology_tensor_of_split d e] at h₀ h₁
  simp only [twistingSheafCohomologyRankFormula_zero, neg_add_cancel_right] at h₀
  simp only [twistingSheafCohomologyRankFormula_one, Finset.sum_eq_zero_iff,
    Finset.mem_univ, forall_const] at h₁
  obtain ⟨j, hj⟩ := Fintype.exists_eq_ite_of_sum_eq_one h₀
  refine ⟨j, ?_, fun i hi ↦ ?_⟩
  · have h := hj j
    rw [ite_eq_left rfl] at h
    omega
  · have h := hj i
    rw [ite_eq_right hi] at h
    have := h₁ i
    omega

end TauCeti.AlgebraicGeometry.projectiveLine
