/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Scheme

import QPainleve.AlgebraicGeometry.Scheme.BasicOpen
import QPainleve.Data.Set.Image
import QPainleve.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Distinct center parameters on each boundary component

Given a finite set of center labels assigned to boundary components, the parameter space
where same-component centers are distinct is open. Its complement is the union of
the same-component coordinate diagonals. The open is affine and dense over any ring. For a charge
map it is pulled back from a principal open on the period torus, so the variable
torus action preserves it.
-/

public noncomputable section

open AlgebraicGeometry Multiplicative TopologicalSpace
open TauCeti

namespace QPainleve.CharacterTorus

universe u

variable (k : Type u) [CommRing k] {ι : Type u} [Finite ι] [DecidableEq ι] {R : Type*}

local notation "A" => (ι → ℤ)
local notation "X" j:arg => (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) : A) (1 : k))

/-- The center parameters on any one component must be pairwise different. -/
def distinctCentersOpen (s : ι → R) : (scheme k A).Opens :=
  ⨅ p : {p : ι × ι // p.1 ≠ p.2 ∧ s p.1 = s p.2},
    PrimeSpectrum.basicOpen (X p.val.1 - X p.val.2)

/-- A center parameter lies in the open if each same-component difference avoids its prime ideal. -/
theorem mem_distinctCentersOpen_iff (s : ι → R) (x : scheme k A) :
    x ∈ distinctCentersOpen k s ↔
      ∀ i j : ι, i ≠ j → s i = s j → X i - X j ∉ x.asIdeal := by
  let y : PrimeSpectrum (AddMonoidAlgebra k A) := x
  let U (p : {p : ι × ι // p.1 ≠ p.2 ∧ s p.1 = s p.2}) :
      Opens (PrimeSpectrum (AddMonoidAlgebra k A)) :=
    PrimeSpectrum.basicOpen (X p.val.1 - X p.val.2)
  -- The scheme is affine, so compute the finite intersection in the prime spectrum.
  change y ∈ ((⨅ p, U p : Opens (PrimeSpectrum (AddMonoidAlgebra k A))) : Set _) ↔ _
  rw [Opens.coe_iInf]
  simp only [Set.mem_iInter, U, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    Subtype.forall, Prod.forall, and_imp]
  rfl

/-- An affine family lands in the distinct-center locus if each same-ray
coordinate difference becomes a unit. -/
theorem range_map_subset_distinctCentersOpen_of_isUnit_sub
    {B : Type u} [CommRing B] (s : ι → R)
    (f : AddMonoidAlgebra k (ι → ℤ) →+* B)
    (h : ∀ i j, i ≠ j → s i = s j → IsUnit (f (X i - X j))) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆ distinctCentersOpen k s := by
  rw [Set.range_subset_iff]
  intro y
  rw [SetLike.mem_coe, mem_distinctCentersOpen_iff]
  intro i j hij hs
  have := y.isPrime
  exact Ideal.notMem_of_isUnit y.asIdeal (h i j hij hs)

/-- Injectively changing the component labels preserves the distinct-center open. -/
theorem distinctCentersOpen_comp_of_injective {S : Type*} (s : ι → R) {f : R → S}
    (hf : Function.Injective f) : distinctCentersOpen k (f ∘ s) = distinctCentersOpen k s := by
  apply SetLike.ext
  intro x
  simp only [mem_distinctCentersOpen_iff, Function.comp_apply, hf.eq_iff]

local notation "e" j:arg => (Pi.single j (1 : ℤ) : A)

omit [Finite ι] in
private theorem isUnit_centerCoordinate (j : ι) : IsUnit (X j) :=
  AddMonoidAlgebra.isUnit_single (AddGroup.isAddUnit _) isUnit_one

omit [Finite ι] in
private theorem centerExponent_sub_ne_zero {i j : ι} (hij : i ≠ j) : e i - e j ≠ 0 :=
  sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne hij)

/-- The noncollision locus has a single equation for its complement, regular over
every coefficient ring. -/
theorem exists_regular_distinctCentersOpen (s : ι → R) :
    ∃ f : AddMonoidAlgebra k A, IsRegular f ∧
      distinctCentersOpen k s = PrimeSpectrum.basicOpen f := by
  apply PrimeSpectrum.exists_regular_basicOpen_iInf
  rintro ⟨⟨i, j⟩, hij, _⟩
  have hr := TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder (R := k)
    (g := e i - e j) ((isOfFinAddOrder_iff_eq_zero _).not.mpr (centerExponent_sub_ne_zero hij))
  have hprod := hr.mul (isUnit_centerCoordinate k j).isRegular
  rw [sub_mul, one_mul, AddMonoidAlgebra.single_mul_single, sub_add_cancel, one_mul] at hprod
  exact hprod

/-- Over any base, including a nonreduced one, the distinct-centers locus is dense. -/
theorem dense_distinctCentersOpen (s : ι → R) :
    Dense (distinctCentersOpen k s : Set (scheme k A)) := by
  obtain ⟨f, hf, he⟩ := exists_regular_distinctCentersOpen k s
  rw [he]
  exact PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
    (isRegular_iff_mem_nonZeroDivisors.mp hf)

/-- The distinct-centers open is affine. -/
theorem isAffineOpen_distinctCentersOpen (s : ι → R) :
    IsAffineOpen (distinctCentersOpen k s) := by
  obtain ⟨f, _, he⟩ := exists_regular_distinctCentersOpen k s
  rw [he]
  exact IsAffineOpen.Spec_basicOpen (R := .of (AddMonoidAlgebra k A)) f

/-- A family takes values in the distinct-center open exactly when the parameter
differences on each ray are units on the base. -/
theorem range_subset_distinctCentersOpen_iff (s : ι → R)
    {Y : Scheme.{u}} (f : Y ⟶ scheme k A) :
    Set.range f ⊆ distinctCentersOpen k s ↔
      ∀ i j : ι, i ≠ j → s i = s j →
        IsUnit (f.appTop.hom ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k A))).inv (X i - X j))) := by
  erw [distinctCentersOpen, Scheme.Hom.range_subset_iInf_basicOpen_iff]
  simp only [Subtype.forall, Prod.forall, forall_and_index]

/-- For an affine base the unit test is computed directly in its ring. -/
theorem range_SpecMap_subset_distinctCentersOpen_iff (s : ι → R)
    {B : Type u} [CommRing B] (f : AddMonoidAlgebra k A →+* B) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆ distinctCentersOpen k s ↔
      ∀ i j : ι, i ≠ j → s i = s j → IsUnit (f (X i) - f (X j)) := by
  erw [distinctCentersOpen, PrimeSpectrum.range_comap_subset_iInf_basicOpen_iff]
  simp only [Subtype.forall, Prod.forall, forall_and_index, map_sub]
  exact Iff.rfl

/-- At a point over a field, the center differences are tested on the coordinate units. -/
@[simp]
theorem point_mem_distinctCentersOpen_iff {K : Type u} [Field K] (s : ι → R)
    (c : Multiplicative A →* Kˣ) (x : Spec (.of K)) :
    ((pointsEquiv K A).symm c).val x ∈ distinctCentersOpen K s ↔
      ∀ i j : ι, i ≠ j → s i = s j →
        c (ofAdd (Pi.single i 1)) ≠ c (ofAdd (Pi.single j 1)) := by
  refine (Set.range_subset_iff_of_subsingleton ((pointsEquiv K A).symm c).val x
    (distinctCentersOpen K s : Set _)).symm.trans ?_
  rw [pointsEquiv_symm_apply_val]
  let f := (DiagonalizableGroup.point c).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K A).toAlgHom
  rw [range_SpecMap_subset_distinctCentersOpen_iff K s f.toRingHom]
  simp [f, isUnit_iff_ne_zero, sub_eq_zero, ← Units.ext_iff, DiagonalizableGroup.point_single]

/-- A nontrivial coefficient ring admits a point of the distinct-center open. -/
theorem nonempty_distinctCentersOpen {K : Type u} [CommRing K] [Nontrivial K] (s : ι → R) :
    (distinctCentersOpen K s : Set (scheme K A)).Nonempty :=
  (dense_distinctCentersOpen K s).nonempty

section Charges

variable {N : Type u} [AddCommGroup N] (v : (ι → ℤ) →+ N)

/-- The ratio of two center coordinates of the same charge is a period character. -/
def centerDifference (i j : ι) (h : v (e i) = v (e j)) : v.ker :=
  ⟨e i - e j, v.sub_mem_ker_iff.mpr h⟩

omit [Finite ι] in
@[simp]
theorem coe_centerDifference (i j : ι) (h : v (e i) = v (e j)) :
    (centerDifference v i j h : A) = e i - e j := (rfl)

/-- The collision equations on the period torus use only differences of labels
of equal charge. Diagonal pairs are excluded. -/
def distinctPeriodsOpen : (scheme k v.ker).Opens :=
  ⨅ p : {p : ι × ι // p.1 ≠ p.2 ∧ v (e p.1) = v (e p.2)},
    PrimeSpectrum.basicOpen
      (AddMonoidAlgebra.single (centerDifference v p.val.1 p.val.2 p.property.2) (1 : k) - 1)

omit [Finite ι] in
/-- The distinct-period locus is the intersection of the individual ratio opens. -/
theorem distinctPeriodsOpen_def :
    distinctPeriodsOpen k v =
      ⨅ p : {p : ι × ι // p.1 ≠ p.2 ∧ v (e p.1) = v (e p.2)},
        PrimeSpectrum.basicOpen
          (AddMonoidAlgebra.single (centerDifference v p.val.1 p.val.2 p.property.2) (1 : k) - 1) :=
  (rfl)

/-- A period lies in the separation open exactly when none of the relevant ratios
specialize to one. -/
theorem mem_distinctPeriodsOpen_iff (x : scheme k v.ker) :
    x ∈ distinctPeriodsOpen k v ↔
      ∀ i j : ι, i ≠ j → ∀ h : v (e i) = v (e j),
        AddMonoidAlgebra.single (centerDifference v i j h) (1 : k) - 1 ∉ x.asIdeal := by
  let y : PrimeSpectrum (AddMonoidAlgebra k v.ker) := x
  let U (p : {p : ι × ι // p.1 ≠ p.2 ∧ v (e p.1) = v (e p.2)}) :=
    PrimeSpectrum.basicOpen
      (AddMonoidAlgebra.single (centerDifference v p.val.1 p.val.2 p.property.2) (1 : k) - 1)
  change y ∈ ((⨅ p, U p : TopologicalSpace.Opens _) : Set _) ↔ _
  rw [TopologicalSpace.Opens.coe_iInf]
  simp only [Set.mem_iInter, U, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    Subtype.forall, Prod.forall]
  simp [y, forall_and_index]

/-- A regular equation cuts out the complement of the distinct-center period locus. -/
theorem exists_regular_distinctPeriodsOpen :
    ∃ f : AddMonoidAlgebra k v.ker, IsRegular f ∧
      distinctPeriodsOpen k v = PrimeSpectrum.basicOpen f := by
  apply PrimeSpectrum.exists_regular_basicOpen_iInf
  rintro ⟨⟨i, j⟩, hij, h⟩
  apply TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder (R := k)
    (g := centerDifference v i j h)
  rw [isOfFinAddOrder_iff_eq_zero]
  exact fun he ↦ centerExponent_sub_ne_zero hij (congrArg Subtype.val he)

/-- The distinct-period open is dense over any base ring. -/
theorem dense_distinctPeriodsOpen :
    Dense (distinctPeriodsOpen k v : Set (scheme k v.ker)) := by
  obtain ⟨f, hf, he⟩ := exists_regular_distinctPeriodsOpen k v
  rw [he]
  exact PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
    (isRegular_iff_mem_nonZeroDivisors.mp hf)

/-- The distinct-period open is affine. -/
theorem isAffineOpen_distinctPeriodsOpen : IsAffineOpen (distinctPeriodsOpen k v) := by
  obtain ⟨f, _, he⟩ := exists_regular_distinctPeriodsOpen k v
  rw [he]
  exact IsAffineOpen.Spec_basicOpen (R := .of (AddMonoidAlgebra k v.ker)) f

/-- A family of periods avoids collisions exactly when each relevant ratio minus one
pulls back to a unit. -/
theorem range_subset_distinctPeriodsOpen_iff
    {Y : Scheme.{u}} (f : Y ⟶ scheme k v.ker) :
    Set.range f ⊆ distinctPeriodsOpen k v ↔
      ∀ i j : ι, i ≠ j → ∀ h : v (e i) = v (e j),
        IsUnit (f.appTop.hom ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k v.ker))).inv
          (AddMonoidAlgebra.single (centerDifference v i j h) (1 : k) - 1))) := by
  erw [distinctPeriodsOpen_def, Scheme.Hom.range_subset_iInf_basicOpen_iff]
  simp only [Subtype.forall, Prod.forall, forall_and_index]

/-- On an affine base the period test uses the images of the period characters. -/
theorem range_SpecMap_subset_distinctPeriodsOpen_iff
    {B : Type u} [CommRing B] (f : AddMonoidAlgebra k v.ker →+* B) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆ distinctPeriodsOpen k v ↔
      ∀ i j : ι, i ≠ j → ∀ h : v (e i) = v (e j),
        IsUnit (f (AddMonoidAlgebra.single (centerDifference v i j h) 1) - 1) := by
  erw [distinctPeriodsOpen_def, PrimeSpectrum.range_comap_subset_iInf_basicOpen_iff]
  simp only [Subtype.forall, Prod.forall, forall_and_index, map_sub, map_one]
  exact Iff.rfl

/-- At a field point, the period character of each difference of equally charged
labels must be distinct from one. -/
@[simp]
theorem point_mem_distinctPeriodsOpen_iff {K : Type u} [Field K]
    (c : Multiplicative v.ker →* Kˣ) (x : Spec (.of K)) :
    ((pointsEquiv K v.ker).symm c).val x ∈ distinctPeriodsOpen K v ↔
      ∀ i j : ι, i ≠ j → ∀ h : v (e i) = v (e j),
        c (ofAdd (centerDifference v i j h)) ≠ 1 := by
  refine (Set.range_subset_iff_of_subsingleton ((pointsEquiv K v.ker).symm c).val x
    (distinctPeriodsOpen K v : Set _)).symm.trans ?_
  rw [pointsEquiv_symm_apply_val]
  let f := (DiagonalizableGroup.point c).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K v.ker).toAlgHom
  rw [range_SpecMap_subset_distinctPeriodsOpen_iff K v f.toRingHom]
  simp [f, isUnit_iff_ne_zero, sub_eq_zero, DiagonalizableGroup.point_single]

/-- The pairwise-distinct locus descends to the period torus over an arbitrary ring. -/
@[simp]
theorem preimage_distinctPeriodsOpen :
    map k v.ker.subtype ⁻¹ᵁ distinctPeriodsOpen k v =
      distinctCentersOpen k (fun i ↦ v (e i)) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage, mem_distinctCentersOpen_iff]
  rw [mem_distinctPeriodsOpen_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun hij ↦ ?_
  rw [← Spec.map_preimage (map k v.ker.subtype)]
  let a := centerDifference v i j hij
  change (Spec.preimage (map k v.ker.subtype)).hom (AddMonoidAlgebra.single a 1 - 1) ∉
    x.asIdeal ↔ _
  rw [preimage_map, map_sub, map_one]
  rw [← Ideal.mul_unit_mem_iff_mem x.asIdeal (isUnit_centerCoordinate k j)]
  simp [a, AddMonoidAlgebra.mapDomainAlgHom, sub_mul, AddMonoidAlgebra.single_mul_single]


end Charges

end QPainleve.CharacterTorus
