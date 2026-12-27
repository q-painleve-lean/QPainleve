/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Noncollision
public import QPainleve.Geometry.Toric.CharacterTorus.RootPowers
public import QPainleve.Geometry.Toric.CharacterTorus.TorusLocalization
import QPainleve.Algebra.Ring.Units

/-!
# Separation of the admissible center families

The signed inverse period sends a same-ray root to a ratio. When the exponent
difference is arbitrary this separates translates of different centers. The normal
period condition separates translates of a single center. Both arguments yield
unit differences over arbitrary rings and so give separation in every fiber.

This is the distinct-center step of ToricQConnection §§1.1 and 1.3. We also identify
the nonzero isotropic marking hypothesis that ensures the localized center ring
is a normal domain over every normal domain.
-/

public noncomputable section

open AlgebraicGeometry TauCeti TauCeti.SplitTorus Multiplicative
open QPainleve.CharacterTorus QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

universe u

variable {N : Type*} {ι : Type u} [AddCommGroup N] [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)
local notation "L" => Fintype.linearCombination ℤ v
local notation "roots" => Set.ofPred (fun x : (L).ker ↦ relationNorm b v x = 2)

variable (d : (Fintype.linearCombination ℤ v).ker)

/-- With the marked radical as normal exponent, admissibility represents the two
geometric period conditions using the signed inverse convention. -/
theorem admissible_periodMap_iff {R : Type*} [CommRing R] (t : ι → Rˣ) :
    Admissible d roots (periodMap v t) ↔
      (∀ n : ℕ, 0 < n → IsUnit ((periodMap v t (ofAdd d) : R) ^ n - 1)) ∧
        AvoidsRootPowers b v t (periodMap v t (ofAdd d)) := by
  rw [admissible_iff_isUnit_sub, avoidsRootPowers_iff]
  rfl

variable {b v d}
variable {R : Type*} [CommRing R] {t : ι → Rˣ}
local notation "q" => periodMap v t (ofAdd d)

/-- Distinct labels and integral translates on a common ray remain apart over
every base ring. This includes two different translates of the same label. -/
theorem isUnit_sub_translates (h : Admissible d roots (periodMap v t))
    {i j : ι} (hv : v i = v j) {m n : ℤ} (hne : (i, m) ≠ (j, n)) :
    IsUnit ((↑(t i * q ^ m) : R) - ↑(t j * q ^ n)) := by
  obtain ⟨hq, hr⟩ := (admissible_periodMap_iff b v d t).mp h
  by_cases hij : i = j
  · subst j
    have hmn : m ≠ n := fun he ↦ hne (he ▸ rfl)
    rw [Units.val_mul, Units.val_mul, ← mul_sub]
    apply (t i).isUnit.mul
    rcases hmn.lt_or_gt with hlt | hgt
    · simpa only [neg_sub] using (Units.isUnit_zpow_sub_zpow_of_lt hq n m hlt).neg
    exact Units.isUnit_zpow_sub_zpow_of_lt hq m n hgt
  exact Units.isUnit_mul_zpow_sub_mul_zpow
    (hr.isUnit_div_sub_zpow (Ne.symm hij) hv.symm (n - m))

/-- Inverting the coordinate on an opposite ray also separates all translates. -/
theorem isUnit_sub_translates_inv (h : Admissible d roots (periodMap v t))
    {i j : ι} (hij : i ≠ j) (hv : v i = -v j) (m n : ℤ) :
    IsUnit ((↑(t i * q ^ m) : R) - ↑((t j)⁻¹ * q ^ n)) := by
  have hr := ((admissible_periodMap_iff b v d t).mp h).2
  apply Units.isUnit_mul_zpow_sub_mul_zpow
  rw [div_inv_eq_mul]
  exact hr.isUnit_mul_sub_zpow hij hv (n - m)

section Families

variable {J : Type u} [Finite J] [DecidableEq J] {B : Type u} [CommRing B]
  {c : ι → Bˣ}

local notation "Q" => periodMap v c (ofAdd d)

/-- Any finite injective selection of label and exponent pairs defines a family of
centers in the distinct-center open, even on a nonreduced base. -/
theorem range_translatedCenters_subset_distinctCentersOpen
    (hc : Admissible d roots (periodMap v c)) (a : J → ι × ℤ)
    (ha : Function.Injective a) :
    let t (j : J) := c (a j).1 * Q ^ (a j).2
    let pt := (pointsEquiv B (J → ℤ)).symm (freeAbelianPiCharEquiv.symm t)
    Set.range pt.val ⊆ distinctCentersOpen B (fun j ↦ v (a j).1) := by
  intro t pt
  rw [Set.range_subset_iff]
  intro y
  rw [SetLike.mem_coe, mem_distinctCentersOpen_iff]
  intro i j hij hs
  have hh : IsUnit ((t i : B) - t j) := isUnit_sub_translates hc hs
    (ha.ne hij)
  dsimp only [pt]
  rw [pointsEquiv_symm_apply_val]
  let f := (DiagonalizableGroup.point (R := B) (freeAbelianPiCharEquiv.symm t)).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv B B (J → ℤ)).toAlgHom
  have hs' (j : J) : f (AddMonoidAlgebra.single (Pi.single j 1) 1) = t j := by
    simp [f, DiagonalizableGroup.point_single, ← freeAbelianPiCharEquiv_apply]
  change f (AddMonoidAlgebra.single (Pi.single i 1) 1 -
    AddMonoidAlgebra.single (Pi.single j 1) 1) ∉ y.asIdeal
  rw [map_sub, hs', hs']
  exact fun hmem ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hh)

end Families

section Universal

variable (b v d) (k : Type u) [CommRing k]

/-- Every nonzero isotropic marking gives a normal domain of admissible centers. -/
theorem centerRing_normal_of_relationNorm (hd : d ≠ 0) (hD : relationNorm b v d = 0)
    [IsDomain k] [IsIntegrallyClosed k] :
    IsDomain (CenterRing k v d roots) ∧ IsIntegrallyClosed (CenterRing k v d roots) := by
  apply centerRing_normal
  apply zero_notMem_excluded hd (relationNorm b v) hD
  intro x hx
  exact (show relationNorm b v x = 2 from hx).trans_ne (by decide)

variable [DecidableEq ι]

local notation "C" => CenterRing k v d roots

/-- The universal admissible center family takes values in the noncollision open. -/
theorem range_centerRing_subset_distinctCentersOpen :
    Set.range (Spec.algebraMap (AddMonoidAlgebra k (ι → ℤ)) C) ⊆ distinctCentersOpen k v := by
  let p := centerPointsEquiv k v d roots (AlgHom.id k C)
  rw [Set.range_subset_iff]
  intro y
  rw [SetLike.mem_coe, mem_distinctCentersOpen_iff]
  intro i j hij hs
  have hh : IsUnit ((p.val i : C) - p.val j) := by
    simpa using isUnit_sub_translates p.property hs
      (show (i, (0 : ℤ)) ≠ (j, 0) from fun he ↦ hij (congrArg Prod.fst he))
  have hs' (j : ι) : (p.val j : C) =
      algebraMap (AddMonoidAlgebra k (ι → ℤ)) C (AddMonoidAlgebra.single (Pi.single j 1) 1) := by
    simp [p]
  rw [hs', hs', ← map_sub] at hh
  exact fun hmem ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hh)

end Universal

end QPainleve.Toric
