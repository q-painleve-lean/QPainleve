/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import QPainleve.Geometry.Toric.CharacterTorus.TorusLocalization
import Mathlib.Algebra.Ring.GeomSum
import QPainleve.Geometry.Toric.CharacterTorus.Period.Map
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.Localization.TensorProduct

/-!
# Admissible tori after arbitrary coefficient change

The binomials inverted for a period character stay regular over every coefficient
ring when the indicated exponents have infinite order. On the center torus the square
of a signed character is an ordinary monomial. The corresponding difference of squares
is regular, so its original linear factor is regular as well.

Both localizations commute with all changes of the coefficient ring. Their spectra
map scheme-theoretically dominantly to the ambient tori after every such change,
including nonflat ones.
-/

public noncomputable section

open scoped TensorProduct AlgebraMonoidAlgebra
open AlgebraicGeometry TauCeti TauCeti.SplitTorus Multiplicative

namespace QPainleve.CharacterTorus.Period

universe u

section Regular

variable {K : Type*} [AddCommGroup K] {d : K} {roots : Set K}
  (k : Type u) [CommRing k]

/-- All excluded binomials are regular if each character value has a power that is a
monomial of infinite order. The coefficient ring may have zero divisors. -/
theorem denominators_le_nonZeroDivisors_of_pow_eq_groupAlgebraUnit
    {L : Type*} [AddCommGroup L] (a : Multiplicative K →* (AddMonoidAlgebra k L)ˣ)
    (hs : ∀ x ∈ excluded d roots, ∃ (m : ℕ) (y : L), ¬IsOfFinAddOrder y ∧
      a (ofAdd x) ^ m = groupAlgebraUnit k y) :
    denominators d roots a ≤ nonZeroDivisors (AddMonoidAlgebra k L) := by
  rw [denominators_def]
  apply Submonoid.closure_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨m, y, hy, he⟩ := hs x hx
  have hr := isRegular_single_sub_one_of_not_isOfFinAddOrder (R := k) hy
  obtain ⟨z, hz⟩ := sub_one_dvd_pow_sub_one (↑(a (ofAdd x)) : AddMonoidAlgebra k L) m
  rw [← val_groupAlgebraUnit, ← he, Units.val_pow_eq_pow_val, hz] at hr
  rw [SetLike.mem_coe, binomial_def]
  exact isRegular_iff_mem_nonZeroDivisors.mp hr.of_mul_left

/-- Only infinite-order exponents are needed for the ordinary period character. -/
theorem periodRing_denominators_le_nonZeroDivisors [Module.IsTorsionFree ℕ K]
    (h : 0 ∉ excluded d roots) :
    denominators d roots (AddMonoidAlgebra.of k K).toHomUnits ≤
      nonZeroDivisors (AddMonoidAlgebra k K) := by
  refine denominators_le_nonZeroDivisors_of_pow_eq_groupAlgebraUnit k _ ?_
  intro x hx
  have hne : x ≠ 0 := fun he ↦ h (he ▸ hx)
  refine ⟨1, x, ?_, ?_⟩
  · intro hxfin
    obtain ⟨n, hn, hnx⟩ := hxfin.exists_nsmul_eq_zero
    exact smul_ne_zero hn.ne' hne hnx
  rw [pow_one, groupAlgebraUnit_def]

variable {N ι : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N)
local notation "expSpace" => (ι → ℤ)
local notation "L" => Fintype.linearCombination ℤ v

/-- The signed inverse period binomials are regular over any base ring. Squaring the
character removes the sign, also in characteristic two. -/
theorem centerRing_denominators_le_nonZeroDivisors
    {d : (L).ker} {roots : Set (L).ker} (h : 0 ∉ excluded d roots) :
    denominators d roots (periodMap v (centers k ι)) ≤
      nonZeroDivisors (AddMonoidAlgebra k expSpace) := by
  refine denominators_le_nonZeroDivisors_of_pow_eq_groupAlgebraUnit k _ ?_
  intro x hx
  have hne : (x.val : expSpace) ≠ 0 := fun he ↦ h ((Subtype.ext he : x = 0) ▸ hx)
  refine ⟨2, -(x.val + x.val), ?_, ?_⟩
  · rw [← two_nsmul, isOfFinAddOrder_iff_eq_zero, neg_eq_zero]
    exact smul_ne_zero (show (2 : ℕ) ≠ 0 by decide) hne
  have hs : (signChar v (A := AddMonoidAlgebra k expSpace) (ofAdd x)) ^ 2 = 1 := by
    rw [signChar_apply, sq, ← torusCharacter_mul]
    have hh : ((fun _ : ι ↦ (-1 : (AddMonoidAlgebra k expSpace)ˣ)) * fun _ ↦ -1) = 1 := by
      ext
      simp
    rw [hh, torusCharacter_one]
  rw [periodMap_centers_apply, mul_pow, hs, one_mul, groupAlgebraUnit_neg,
    groupAlgebraUnit_add, sq, mul_inv]
  rfl

end Regular

section BaseChange

variable {K L : Type*} [AddCommGroup K] [AddCommGroup L]
  (k : Type u) (B : Type*) [CommRing k] [CommRing B] [Algebra k B]
  (d : K) (roots : Set K) (a : Multiplicative K →* (AddMonoidAlgebra k L)ˣ)

local notation "A" t:arg => AddMonoidAlgebra t L
local notation "den" => denominators d roots a
local notation "C" => Coord d roots a
local notation "changeA" => MonoidHom.comp (Units.map ((algebraMap (A k) (A B)) : A k →* A B)) a

/-- Base extension of a period localization along the coefficient map. The target
character can be given independently, subject to the coefficient compatibility `ha`. -/
def coordTensorEquiv {a₁ : Multiplicative K →* (A B)ˣ} (ha : changeA = a₁) :
    C ⊗[k] B ≃ₐ[k] Coord d roots a₁ := by
  let : Algebra (A k ⊗[k] B) (C ⊗[k] B) := Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k (A k) C) (AlgHom.id k B) |>.toAlgebra
  have := TauCeti.IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq k B den C rfl
  refine IsLocalization.algEquivOfAlgEquiv (M := Algebra.algebraMapSubmonoid (A k ⊗[k] B) den)
    (T := denominators d roots a₁) (C ⊗[k] B) (Coord d roots a₁)
    (AddMonoidAlgebra.tensorAlgEquiv k B L) ?_
  rw [← ha, ← denominators_map d roots a (algebraMap (A k) (A B))]
  ext x
  simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
  simp [AddMonoidAlgebra.algebraMap_def]
  rfl

/-- The comparison extends the coefficient map on all ambient tensors. -/
@[simp]
theorem coordTensorEquiv_map {a₁ : Multiplicative K →* (A B)ˣ}
    (ha : changeA = a₁) (x : A k ⊗[k] B) :
    coordTensorEquiv k B d roots a ha
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (A k) C) (AlgHom.id k B) x) =
        algebraMap (A B) (Coord d roots a₁) (AddMonoidAlgebra.tensorAlgEquiv k B L x) := by
  let : Algebra (A k ⊗[k] B) (C ⊗[k] B) := Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k (A k) C) (AlgHom.id k B) |>.toAlgebra
  have := TauCeti.IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq k B den C rfl
  unfold coordTensorEquiv
  exact IsLocalization.algEquivOfAlgEquiv_eq _ x

/-- The inverse comparison lifts an ambient element through the tensor equivalence. -/
@[simp]
theorem coordTensorEquiv_symm_algebraMap {a₁ : Multiplicative K →* (A B)ˣ}
    (ha : changeA = a₁) (x : A B) :
    (coordTensorEquiv k B d roots a ha).symm (algebraMap (A B) (Coord d roots a₁) x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (A k) C) (AlgHom.id k B)
        ((AddMonoidAlgebra.tensorAlgEquiv k B L).symm x) := by
  apply (coordTensorEquiv k B d roots a ha).injective
  simp

/-- On a tensor from the ambient character algebra, the comparison extends coefficients
and multiplies by the new scalar. -/
@[simp]
theorem coordTensorEquiv_algebraMap_tmul {a₁ : Multiplicative K →* (A B)ˣ}
    (ha : changeA = a₁) (x : A k) (s : B) :
    coordTensorEquiv k B d roots a ha (algebraMap (A k) C x ⊗ₜ[k] s) =
      algebraMap (A B) (Coord d roots a₁) (s • algebraMap (A k) (A B) x) := by
  simpa only [Algebra.TensorProduct.map_tmul, AddMonoidAlgebra.tensorAlgEquiv_tmul] using!
    coordTensorEquiv_map k B d roots a ha (x ⊗ₜ[k] s)

/-- The universal period character is compatible with every change of coefficients. -/
theorem map_periodCharacter (k B : Type*) [CommSemiring k] [CommSemiring B] [Algebra k B] :
    (Units.map ((algebraMap (AddMonoidAlgebra k K) (AddMonoidAlgebra B K)) :
      AddMonoidAlgebra k K →* AddMonoidAlgebra B K)).comp
      (AddMonoidAlgebra.of k K).toHomUnits = (AddMonoidAlgebra.of B K).toHomUnits := by
  ext x
  simp [AddMonoidAlgebra.algebraMap_def, AddMonoidAlgebra.of_apply]

/-- The signed center character is compatible with every change of coefficients. -/
theorem map_periodMap_centers {N ι : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N) :
    (Units.map ((algebraMap (AddMonoidAlgebra k (ι → ℤ)) (AddMonoidAlgebra B (ι → ℤ))) :
      AddMonoidAlgebra k (ι → ℤ) →* AddMonoidAlgebra B (ι → ℤ))).comp
      (periodMap v (centers k ι)) = periodMap v (centers B ι) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, map_periodMap]
  congr 2
  funext j
  classical
  apply Units.ext
  simp [AddMonoidAlgebra.algebraMap_def]

/-- The admissible period ring commutes with arbitrary coefficient changes. -/
def periodRingTensorEquiv :
    PeriodRing k d roots ⊗[k] B ≃ₐ[k] PeriodRing B d roots :=
  coordTensorEquiv k B d roots _ (map_periodCharacter k B)

/-- Pure tensors of period polynomials map to their scalar multiples over the new base. -/
@[simp]
theorem periodRingTensorEquiv_tmul (x : AddMonoidAlgebra k K) (s : B) :
    periodRingTensorEquiv k B d roots
      (algebraMap _ (PeriodRing k d roots) x ⊗ₜ[k] s) =
      algebraMap _ (PeriodRing B d roots) (s • algebraMap _ (AddMonoidAlgebra B K) x) :=
  coordTensorEquiv_algebraMap_tmul k B d roots _ (map_periodCharacter k B) x s

/-- The period comparison carries the ambient localization map to the new base. -/
@[simp]
theorem periodRingTensorEquiv_map (x : AddMonoidAlgebra k K ⊗[k] B) :
    periodRingTensorEquiv k B d roots
      (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k K) (PeriodRing k d roots))
        (AlgHom.id k B) x) =
      algebraMap _ (PeriodRing B d roots) (AddMonoidAlgebra.tensorAlgEquiv k B K x) :=
  coordTensorEquiv_map k B d roots _ (map_periodCharacter k B) x

/-- Compute the inverse period comparison on ambient polynomials. -/
@[simp]
theorem periodRingTensorEquiv_symm_algebraMap (x : AddMonoidAlgebra B K) :
    (periodRingTensorEquiv k B d roots).symm (algebraMap _ (PeriodRing B d roots) x) =
      Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k K) (PeriodRing k d roots))
        (AlgHom.id k B)
        ((AddMonoidAlgebra.tensorAlgEquiv k B K).symm x) :=
  coordTensorEquiv_symm_algebraMap k B d roots _ (map_periodCharacter k B) x

variable {N ι : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

/-- The admissible center ring commutes with arbitrary coefficient changes. -/
def centerRingTensorEquiv :
    CenterRing k v d roots ⊗[k] B ≃ₐ[k] CenterRing B v d roots :=
  coordTensorEquiv k B d roots _ (map_periodMap_centers k B v)

/-- Pure tensors of center polynomials map to their scalar multiples over the new base. -/
@[simp]
theorem centerRingTensorEquiv_tmul (x : AddMonoidAlgebra k (ι → ℤ)) (s : B) :
    centerRingTensorEquiv k B v d roots
      (algebraMap _ (CenterRing k v d roots) x ⊗ₜ[k] s) =
      algebraMap _ (CenterRing B v d roots)
        (s • algebraMap _ (AddMonoidAlgebra B (ι → ℤ)) x) :=
  coordTensorEquiv_algebraMap_tmul k B d roots _ (map_periodMap_centers k B v) x s

/-- The center comparison carries the ambient localization map to the new base. -/
@[simp]
theorem centerRingTensorEquiv_map (x : AddMonoidAlgebra k (ι → ℤ) ⊗[k] B) :
    centerRingTensorEquiv k B v d roots
      (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots))
        (AlgHom.id k B) x) =
      algebraMap _ (CenterRing B v d roots) (AddMonoidAlgebra.tensorAlgEquiv k B (ι → ℤ) x) :=
  coordTensorEquiv_map k B d roots _ (map_periodMap_centers k B v) x

/-- Compute the inverse center comparison on ambient polynomials. -/
@[simp]
theorem centerRingTensorEquiv_symm_algebraMap (x : AddMonoidAlgebra B (ι → ℤ)) :
    (centerRingTensorEquiv k B v d roots).symm (algebraMap _ (CenterRing B v d roots) x) =
      Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots))
        (AlgHom.id k B)
        ((AddMonoidAlgebra.tensorAlgEquiv k B (ι → ℤ)).symm x) :=
  coordTensorEquiv_symm_algebraMap k B d roots _ (map_periodMap_centers k B v) x

end BaseChange

variable {K L : Type*} [AddCommGroup K] [AddCommGroup L]
  (k B : Type*) [CommRing k] [CommRing B] [Algebra k B]
  (d : K) (roots : Set K) (a : Multiplicative K →* (AddMonoidAlgebra k L)ˣ)

local notation "A" t:arg => AddMonoidAlgebra t L
local notation "D" => Coord d roots a
local notation "changeA" => MonoidHom.comp (Units.map ((algebraMap (A k) (A B)) : A k →* A B)) a

/-- A coefficient base change of the localization map is schematically dominant when
the target character has regular denominators. -/
theorem isSchemeTheoreticallyDominant_SpecMap_tensorCoord
    {a₁ : Multiplicative K →* (A B)ˣ} (ha : changeA = a₁)
    (h : denominators d roots a₁ ≤ nonZeroDivisors (A B)) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (A k) D)
        (AlgHom.id k B)).toRingHom)) := by
  apply (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr
  let e := coordTensorEquiv k B d roots a ha
  intro x y heq
  apply (AddMonoidAlgebra.tensorAlgEquiv k B L).injective
  apply IsLocalization.injective (Coord d roots a₁) h
  rw [← coordTensorEquiv_map k B d roots a ha, ← coordTensorEquiv_map k B d roots a ha]
  exact congrArg e heq

/-- The admissible period locus remains schematically dense in its torus under arbitrary
coefficient change. -/
theorem isSchemeTheoreticallyDominant_periodRing_tensor [Module.IsTorsionFree ℕ K]
    (h : 0 ∉ excluded d roots) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k K) (PeriodRing k d roots))
        (AlgHom.id k B)).toRingHom)) :=
  isSchemeTheoreticallyDominant_SpecMap_tensorCoord k B d roots _ (map_periodCharacter k B)
    (periodRing_denominators_le_nonZeroDivisors B h)

variable {N ι : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

/-- The admissible center locus remains schematically dense in its torus under arbitrary
coefficient change. -/
theorem isSchemeTheoreticallyDominant_centerRing_tensor (h : 0 ∉ excluded d roots) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots))
        (AlgHom.id k B)).toRingHom)) :=
  isSchemeTheoreticallyDominant_SpecMap_tensorCoord k B d roots _ (map_periodMap_centers k B v)
    (centerRing_denominators_le_nonZeroDivisors B v h)

end QPainleve.CharacterTorus.Period
