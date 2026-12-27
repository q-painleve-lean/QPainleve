/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Scheme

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

/-- Injectively changing the component labels preserves the distinct-center open. -/
theorem distinctCentersOpen_comp_of_injective {S : Type*} (s : ι → R) {f : R → S}
    (hf : Function.Injective f) : distinctCentersOpen k (f ∘ s) = distinctCentersOpen k s := by
  apply SetLike.ext
  intro x
  simp only [mem_distinctCentersOpen_iff, Function.comp_apply, hf.eq_iff]

/-- At a point over a field, the center differences are tested on the coordinate units. -/
@[simp]
theorem point_mem_distinctCentersOpen_iff {K : Type u} [Field K] (s : ι → R)
    (c : Multiplicative A →* Kˣ) (x : Spec (.of K)) :
    ((pointsEquiv K A).symm c).val x ∈ distinctCentersOpen K s ↔
      ∀ i j : ι, i ≠ j → s i = s j →
        c (ofAdd (Pi.single i 1)) ≠ c (ofAdd (Pi.single j 1)) := by
  rw [mem_distinctCentersOpen_iff, pointsEquiv_symm_apply_val]
  let f := (DiagonalizableGroup.point c).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K A).toAlgHom
  let y : PrimeSpectrum K := x
  let := y.isPrime
  have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
  -- On the affine presentation the image point is the inverse image of the zero ideal.
  change (∀ i j : ι, i ≠ j → s i = s j →
    f (AddMonoidAlgebra.single (Pi.single i 1) 1 - AddMonoidAlgebra.single (Pi.single j 1) 1)
      ∉ y.asIdeal) ↔ _
  simp [f, hy, sub_eq_zero, ← Units.ext_iff, DiagonalizableGroup.point_single]

local notation "e" j:arg => (Pi.single j (1 : ℤ) : A)

omit [Finite ι] in
private theorem isUnit_centerCoordinate (j : ι) : IsUnit (X j) :=
  AddMonoidAlgebra.isUnit_single
    (isAddUnit_iff_exists.mpr ⟨-e j, by simp, by simp⟩) isUnit_one

omit [Finite ι] in
private theorem centerExponent_sub_ne_zero {i j : ι} (hij : i ≠ j) : e i - e j ≠ 0 := by
  rw [sub_ne_zero]
  intro he
  have hh := congrFun he i
  simp [Pi.single_eq_of_ne hij] at hh

private theorem exists_regular_basicOpen {B : Type u} [AddCommGroup B] {P : Type*} [Finite P]
    (U : (scheme k B).Opens) (g : P → AddMonoidAlgebra k B)
    (hg : ∀ p, IsRegular (g p)) (hU : ∀ x : scheme k B, x ∈ U ↔ ∀ p, g p ∉ x.asIdeal) :
    ∃ f : AddMonoidAlgebra k B, IsRegular f ∧ U = PrimeSpectrum.basicOpen f := by
  let : Fintype P := Fintype.ofFinite P
  refine ⟨∏ p, g p, isRegular_iff_mem_nonZeroDivisors.mpr
    (prod_mem fun p _ ↦ isRegular_iff_mem_nonZeroDivisors.mp (hg p)), ?_⟩
  ext x
  rw [SetLike.mem_coe, hU]
  change _ ↔ (∏ p, g p) ∉ x.asIdeal
  let : x.asIdeal.IsPrime := x.isPrime
  rw [Ideal.IsPrime.prod_mem_iff]
  simp

/-- The noncollision locus has a single equation for its complement, regular over
every coefficient ring. -/
theorem exists_regular_distinctCentersOpen (s : ι → R) :
    ∃ f : AddMonoidAlgebra k A, IsRegular f ∧
      distinctCentersOpen k s = PrimeSpectrum.basicOpen f := by
  let P := {p : ι × ι // p.1 ≠ p.2 ∧ s p.1 = s p.2}
  let g (p : P) := X p.val.1 - X p.val.2
  refine exists_regular_basicOpen k _ g ?_ ?_
  · rintro ⟨⟨i, j⟩, hij, _⟩
    have h := centerExponent_sub_ne_zero hij
    have hr := TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder (R := k)
      (g := e i - e j) ((isOfFinAddOrder_iff_eq_zero _).not.mpr h)
    have hprod := mul_mem (isRegular_iff_mem_nonZeroDivisors.mp hr)
      (isUnit_centerCoordinate k j).mem_nonZeroDivisors
    rw [sub_mul, one_mul, AddMonoidAlgebra.single_mul_single, sub_add_cancel, one_mul] at hprod
    exact isRegular_iff_mem_nonZeroDivisors.mpr hprod
  intro x
  rw [mem_distinctCentersOpen_iff]
  simp [g, P]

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
  rw [Set.range_subset_iff]
  simp only [SetLike.mem_coe, mem_distinctCentersOpen_iff]
  constructor
  · intro h i j hij hs
    apply Y.toRingedSpace.isUnit_of_isUnit_germ ⊤ _
    intro y _
    rw [← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
    exact h y i j hij hs
  intro h y i j hij hs
  have he := Y.basicOpen_of_isUnit (h i j hij hs)
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine] at he
  exact he.ge (show y ∈ (⊤ : Y.Opens) by trivial)

/-- For an affine base the unit test is computed directly in its ring. -/
theorem range_SpecMap_subset_distinctCentersOpen_iff (s : ι → R)
    {B : Type u} [CommRing B] (f : AddMonoidAlgebra k A →+* B) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆ distinctCentersOpen k s ↔
      ∀ i j : ι, i ≠ j → s i = s j → IsUnit (f (X i) - f (X j)) := by
  rw [range_subset_distinctCentersOpen_iff]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have he := CategoryTheory.ConcreteCategory.congr_hom h (X i - X j)
  change (Scheme.ΓSpecIso (.of B)).inv.hom (f (X i - X j)) =
    (Spec.map (CommRingCat.ofHom f)).appTop.hom
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k A))).inv (X i - X j)) at he
  rw [← he, map_sub]
  refine ⟨fun hunit ↦ ?_, fun hunit ↦ hunit.map _⟩
  simpa only [CategoryTheory.Iso.inv_hom_id_apply] using hunit.map (Scheme.ΓSpecIso (.of B)).hom.hom
/-- A nontrivial coefficient ring admits a point of the distinct-center open. -/
theorem nonempty_distinctCentersOpen {K : Type u} [CommRing K] [Nontrivial K] (s : ι → R) :
    (distinctCentersOpen K s : Set (scheme K A)).Nonempty :=
  (dense_distinctCentersOpen K s).nonempty

section Charges

variable {N : Type u} [AddCommGroup N] (v : (ι → ℤ) →+ N)

/-- The ratio of two center coordinates of the same charge is a period character. -/
@[expose]
def centerDifference (i j : ι) (h : v (e i) = v (e j)) : v.ker :=
  ⟨e i - e j, by rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, h]⟩

omit [Finite ι] in
@[simp]
theorem coe_centerDifference (i j : ι) (h : v (e i) = v (e j)) :
    (centerDifference v i j h : A) = e i - e j := rfl
/-- The collision equations on the period torus use only differences of labels
of equal charge. Diagonal pairs are excluded. -/
def distinctPeriodsOpen : (scheme k v.ker).Opens :=
  ⨅ p : {p : ι × ι // p.1 ≠ p.2 ∧ v (e p.1) = v (e p.2)},
    PrimeSpectrum.basicOpen
      (AddMonoidAlgebra.single (centerDifference v p.val.1 p.val.2 p.property.2) (1 : k) - 1)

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
  let P := {p : ι × ι // p.1 ≠ p.2 ∧ v (e p.1) = v (e p.2)}
  let g (p : P) := AddMonoidAlgebra.single
    (centerDifference v p.val.1 p.val.2 p.property.2) (1 : k) - 1
  refine exists_regular_basicOpen k _ g ?_ ?_
  · rintro ⟨⟨i, j⟩, hij, h⟩
    apply TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder (R := k)
      (g := centerDifference v i j h)
    rw [isOfFinAddOrder_iff_eq_zero]
    exact fun he ↦ centerExponent_sub_ne_zero hij (congrArg Subtype.val he)
  intro x
  rw [mem_distinctPeriodsOpen_iff]
  simp [g, P, forall_and_index]

/-- The pairwise-distinct locus descends to the period torus over an arbitrary ring. -/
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
