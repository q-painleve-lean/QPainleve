/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Coordinates
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.Algebra.Regular.SMul
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Polynomial charts on the projective line

Homogeneous linear forms define basic opens on the projective line. In the
standard polynomial charts they are computed by dehomogenization. A point
with a unit coordinate can be read in the opposite chart with the inverse coordinate.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.projectiveLine

open HomogeneousLocalization Polynomial

universe u

variable {R : Type u} [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

section PolynomialChart

variable (R)

/-- The two coordinate opens, indexed in the universe of the scheme. -/
noncomputable abbrev coordinateOpens (i : ULift.{u} (Fin 2)) : (projectiveLine R).Opens :=
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i.down)

/-- The two coordinate opens cover the relative line. -/
theorem iSup_coordinateOpens_eq_top : ⨆ i, coordinateOpens R i = ⊤ := by
  simpa only [coordinateOpens, iSup_ulift] using iSup_basicOpen_coord_eq_top R

/-- All nonempty finite intersections of the coordinate opens are affine. -/
theorem isAffineOpen_finset_inf_coordinateOpens :
    ∀ s : Finset (ULift.{u} (Fin 2)), s.Nonempty → IsAffineOpen (s.inf (coordinateOpens R)) := by
  simpa only [← coord_eq_ι_basisFun] using
    TauCeti.SymmetricAlgebra.isAffineOpen_finset_inf_basicOpen_ι R (Fin 2 → R)
      (fun i : ULift.{u} (Fin 2) ↦ Pi.basisFun R (Fin 2) i.down)

local notation "P" => projectiveLine R
local notation "U[" i "]" => Proj.basicOpen 𝒜 (coord R i)
local notation "j[" i "]" => polynomialChartι R i

section

attribute [local instance] Scheme.algebraOfOver

/-- Polynomial functions on the standard basic open, as an algebra over the base. -/
noncomputable def affineCoordinateAlgEquiv (i : Fin 2) : R[X] ≃ₐ[R] Γ(P, U[i]) := by
  let a := (P).presheaf.mapIso (eqToIso (image_awayι_top R i)).op
  refine (AlgEquiv.ofCommutes (R := R)
    (a.commRingCatIsoToRingEquiv.trans (chartSectionsEquiv R i)) ?_).symm
  intro x
  change chartSectionsEquiv R i
    ((P).presheaf.map (eqToHom (image_awayι_top R i)).op (algebraMap R Γ(P, U[i]) x)) = _
  rw [Scheme.presheaf_map_algebraMap, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  change chartSectionsEquiv R i ((P ↘ Spec (.of R)).appLE ⊤ _ le_top
    ((Scheme.ΓSpecIso (.of R)).inv x)) = _
  rw [chartSectionsEquiv_appLE]
  simp

/-- The inverse reads a section as a polynomial after transport to the chart image. -/
theorem affineCoordinateAlgEquiv_symm_apply (i : Fin 2) (s : Γ(P, U[i])) :
    (affineCoordinateAlgEquiv R i).symm s =
      chartSectionsEquiv R i ((P).presheaf.map (eqToHom (image_awayι_top R i)).op s) :=
  (rfl)

/-- Transport to the chart image recovers the inverse chart sections map. -/
theorem map_affineCoordinateAlgEquiv (i : Fin 2) (p : R[X]) :
    (P).presheaf.map (eqToHom (image_awayι_top R i)).op (affineCoordinateAlgEquiv R i p) =
      (chartSectionsEquiv R i).symm p := by
  apply (chartSectionsEquiv R i).injective
  rw [RingEquiv.apply_symm_apply]
  exact (affineCoordinateAlgEquiv R i).symm_apply_apply p

/-- The polynomial variable gives the affine coordinate. -/
@[simp] theorem affineCoordinateAlgEquiv_X (i : Fin 2) :
    affineCoordinateAlgEquiv R i X = affineCoordinate R i := by
  apply ((P).presheaf.mapIso (eqToIso (image_awayι_top R i)).op).commRingCatIsoToRingEquiv.injective
  exact (map_affineCoordinateAlgEquiv R i X).trans
    (chartSectionsEquiv_symm_X_eq_affineCoordinate R i)

/-- The inverse sends the affine coordinate to the polynomial variable. -/
@[simp] theorem affineCoordinateAlgEquiv_symm_affineCoordinate (i : Fin 2) :
    (affineCoordinateAlgEquiv R i).symm (affineCoordinate R i) = X := by
  rw [← affineCoordinateAlgEquiv_X, AlgEquiv.symm_apply_apply]

/-- The affine coordinate is regular over any base ring. -/
@[simp] theorem isRegular_affineCoordinate (i : Fin 2) : IsRegular (affineCoordinate R i) := by
  rw [← affineCoordinateAlgEquiv_X, TauCeti.isRegular_map_iff]
  exact isRegular_X

end

/-- The defining coordinate of a standard chart is nonvanishing throughout the chart. -/
@[simp]
theorem preimage_polynomialChartι_basicOpen_self (i : Fin 2) :
    j[i] ⁻¹ᵁ U[i] = ⊤ := by
  rw [← opensRange_polynomialChartι, Scheme.Hom.preimage_opensRange]

/-- The polynomial chart pulls a function represented by a homogeneous fraction back
to its dehomogenization. -/
theorem appLE_polynomialChartι_awayToSection (i : Fin 2)
    (a : Away 𝒜 (coord R i)) :
    (Scheme.ΓSpecIso (.of R[X])).hom
        (j[i].appLE U[i] ⊤ (preimage_polynomialChartι_basicOpen_self R i).ge
          (Proj.awayToSection 𝒜 (coord R i) a)) =
      awayEquivPolynomial R i a := by
  let q := Spec.map (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom
  let g := awayι R i
  have hg : ⊤ ≤ g ⁻¹ᵁ U[i] := by
    rw [← image_awayι_top, Scheme.Hom.preimage_image_eq]
  have hq := (Scheme.Hom.preimage_top q).ge
  have hj := j[i].congr_appLE (polynomialChartι_def R i) U[i] ⊤
    (preimage_polynomialChartι_basicOpen_self R i).ge
    (hq.trans ((TopologicalSpace.Opens.map q.base).map (homOfLE hg)).le)
  have hΓ : q.appLE ⊤ ⊤ hq ≫ (Scheme.ΓSpecIso (.of R[X])).hom =
      (Scheme.ΓSpecIso (.of (Away 𝒜 (coord R i)))).hom ≫
        (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom :=
    (congrArg (· ≫ (Scheme.ΓSpecIso (.of R[X])).hom)
      (Scheme.Hom.appLE_eq_app q (U := ⊤))).trans (Scheme.ΓSpecIso_naturality _)
  rw [hj, ← Scheme.Hom.appLE_comp_appLE q g U[i] ⊤ ⊤ hg hq, ← CommRingCat.comp_apply,
    Category.assoc, hΓ]
  have h := chartSectionsEquiv_awayToSection R i a
  rw [chartSectionsEquiv_apply, Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE'] at h
  exact h

attribute [local instance] Scheme.algebraOfOver in
/-- The polynomial point chart realizes the usual dehomogenization isomorphism. -/
theorem chartAlgEquivOfEq_polynomialChartι (i : Fin 2) :
    (polynomialChartι R i).chartAlgEquivOfEq (polynomialChartι_over R i)
      (by rw [Scheme.Hom.image_top_eq_opensRange, opensRange_polynomialChartι]) =
        affineCoordinateAlgEquiv R i := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, affineCoordinateAlgEquiv_X]
  rw [← AlgEquiv.eq_symm_apply]
  rw [Scheme.Hom.chartAlgEquivOfEq_symm_apply, affineCoordinate_def,
    appLE_polynomialChartι_awayToSection, AlgEquiv.apply_symm_apply]

variable {A : Type u} [CommRing A] (f : R →+* A) (i : Fin 2) (a : A)

local notation "p" => polynomialPoint R f i a

/-- A point given in a standard chart factors through that chart. -/
@[simp]
theorem preimage_polynomialPoint_basicOpen_self :
    p ⁻¹ᵁ U[i] = ⊤ := by
  rw [polynomialPoint_def, Scheme.Hom.comp_preimage, preimage_polynomialChartι_basicOpen_self,
    Scheme.Hom.preimage_top]

/-- Pullback of a function along a polynomial chart point evaluates the chart polynomial. -/
theorem appLE_polynomialPoint (b : Γ(P, U[i])) :
    (Scheme.ΓSpecIso (.of A)).hom
      ((p).appLE U[i] ⊤ (preimage_polynomialPoint_basicOpen_self R f i a).ge b) =
    eval₂ f a ((Scheme.ΓSpecIso (.of R[X])).hom
      (j[i].appLE U[i] ⊤ (preimage_polynomialChartι_basicOpen_self R i).ge b)) := by
  let q := Spec.map (CommRingCat.ofHom (eval₂RingHom f a))
  have hp : p = q ≫ j[i] := polynomialPoint_def R f i a
  have h := (p).congr_appLE hp U[i] ⊤ (preimage_polynomialPoint_basicOpen_self R f i a).ge
    ((Scheme.Hom.preimage_top q).ge.trans ((TopologicalSpace.Opens.map q.base).map
      (homOfLE (preimage_polynomialChartι_basicOpen_self R i).ge)).le)
  have hq : q.appLE ⊤ ⊤ (Scheme.Hom.preimage_top q).ge ≫
      (Scheme.ΓSpecIso (.of A)).hom =
        (Scheme.ΓSpecIso (.of R[X])).hom ≫ CommRingCat.ofHom (eval₂RingHom f a) :=
    (congrArg (· ≫ (Scheme.ΓSpecIso (.of A)).hom)
      (Scheme.Hom.appLE_eq_app q (U := ⊤))).trans (Scheme.ΓSpecIso_naturality _)
  rw [h, ← Scheme.Hom.appLE_comp_appLE q j[i] U[i] ⊤ ⊤
      (preimage_polynomialChartι_basicOpen_self R i).ge (Scheme.Hom.preimage_top q).ge,
    ← CommRingCat.comp_apply, Category.assoc, hq]
  rfl

end PolynomialChart

/-- The inverse image of a linear form's nonvanishing locus in a polynomial chart
is the basic open of its dehomogenization. -/
theorem polynomialChartι_preimage_basicOpen_of_mem {p : SymmetricAlgebra R (Fin 2 → R)}
    (hp : p ∈ 𝒜 1) (j : Fin 2) :
    polynomialChartι R j ⁻¹ᵁ Proj.basicOpen 𝒜 p =
      PrimeSpectrum.basicOpen (dehomogenize R j p) := by
  rw [polynomialChartι_def, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen 𝒜 (coord_mem R j) one_pos hp one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  simp only [Away.isLocalizationElem, pow_one]
  exact awayEquivPolynomial_mk R j (n := 1) (a := p) (by simpa only [one_nsmul] using hp)

/-- On the first affine chart the form `X₀ + c X₁` becomes `1 + cX`. -/
theorem dehomogenize_coord_zero_add_smul (c : R) :
    dehomogenize R 0 (coord R 0 + c • coord R 1) = 1 + C c * X := by
  have h₁ : dehomogenize R 0 (coord R 1) = X := dehomogenize_coord_rev R 0
  simp [h₁, Algebra.smul_def]

/-- On the second affine chart the form `X₀ + c X₁` becomes `X + c`. -/
theorem dehomogenize_coord_one_add_smul (c : R) :
    dehomogenize R 1 (coord R 0 + c • coord R 1) = X + C c := by
  have h₀ : dehomogenize R 1 (coord R 0) = X := dehomogenize_coord_rev R 1
  simp [h₀, Algebra.smul_def]

/-- A polynomial chart point with a unit coordinate can be read on the opposite
chart with the inverse unit as coordinate. -/
theorem polynomialPoint_rev {A : Type u} [CommRing A] (f : R →+* A) (i : Fin 2) (a : Aˣ) :
    polynomialPoint R f i (a : A) = polynomialPoint R f i.rev (↑a⁻¹ : A) := by
  let e := awayEquivPolynomial R i.rev
  let φ := pointCoordinates R f i (a : A)
  have hu : IsUnit (φ (coord R i.rev)) := by
    rw [pointCoordinates_coord_rev]
    exact a.isUnit
  let eval := Away.lift 𝒜 φ hu
  have he : eval.comp e.symm.toRingHom = eval₂RingHom f (↑a⁻¹ : A) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, ← Polynomial.algebraMap_eq,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, e.symm.commutes,
        HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        ← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
      exact pointCoordinates_algebraMap R f i _ r
    · simp [eval, e, φ]
  rw [polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_Spec_eq_awayLift φ (pointCoordinates_irrelevant R f i _)
      one_pos (coord_mem R i.rev) hu, polynomialPoint_def, polynomialChartι_def,
    ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  -- The chart isomorphism identifies the comparison with the polynomial evaluation above.
  change eval = (eval₂RingHom f (↑a⁻¹ : A)).comp e.toRingHom
  rw [← he]
  exact RingHom.ext fun x ↦ congrArg eval (e.symm_apply_apply x).symm

/-- Over a field, a polynomial point has singleton support. -/
theorem support_ker_polynomialPoint (K : Type u) [Field K] (j : Fin 2) (a : K) :
    ((polynomialPoint K (RingHom.id K) j a).ker.support : Set (projectiveLine K)) =
      {polynomialPoint K (RingHom.id K) j a (IsLocalRing.closedPoint K)} := by
  let p := polynomialPoint K (RingHom.id K) j a
  have hP := (polynomialPoint_over K (RingHom.id K) j a).trans (Spec.map_id (CommRingCat.of K))
  have : IsClosedImmersion p :=
    isClosedImmersion_of_comp_eq_id (projectiveLine K ↘ Spec (.of K)) p hP
  exact p.support_ker.trans (p.isClosedEmbedding.isClosed_range.closure_eq.trans
    (Set.range_eq_singleton (fun y ↦ congrArg (⇑p) (Subsingleton.elim y _))))

/-- Over a field, the support of the inverse-image ideal of a polynomial point
is the fiber over that point. -/
theorem mem_support_comap_ker_polynomialPoint_iff (K : Type u) [Field K]
    {X : Scheme.{u}} (q : X ⟶ projectiveLine K) (x : X) (j : Fin 2) (a : K) :
    x ∈ ((polynomialPoint K (RingHom.id K) j a).ker.comap q).support ↔
      q x = polynomialPoint K (RingHom.id K) j a (IsLocalRing.closedPoint K) := by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage, support_ker_polynomialPoint, Set.mem_singleton_iff]

section Field

variable {K : Type*} [Field K]

/-- A rational point of the projective line can be given by a coordinate in one of the
two standard affine charts. -/
theorem exists_eq_polynomialPoint (p : Spec (.of K) ⟶ projectiveLine K)
    (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) :
    ∃ (i : Fin 2) (a : K), p = polynomialPoint K (RingHom.id K) i a := by
  have hx : p (IsLocalRing.closedPoint K) ∈
      Set.range (polynomialChartι K 0) ∪ Set.range (polynomialChartι K 1) := by
    rw [range_polynomialChartι_union_range_polynomialChartι]
    trivial
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, p (IsLocalRing.closedPoint K) ∈
      Set.range (polynomialChartι K i) :=
    hx.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  have hr : Set.range p ⊆ Set.range (polynomialChartι K i) := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  let q := IsOpenImmersion.lift (polynomialChartι K i) p hr
  have hq : q ≫ polynomialChartι K i = p := IsOpenImmersion.lift_fac _ _ _
  have hbase : q ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = 𝟙 _ := by
    rw [← polynomialChartι_over, ← Category.assoc, hq, hp]
  let f := (Spec.preimage q).hom
  refine ⟨i, f X, ?_⟩
  rw [← hq, polynomialPoint_def]
  congr 1
  apply Spec.preimage_injective
  rw [Spec.preimage_map]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    have h := congrArg (fun g : Spec (.of K) ⟶ Spec (.of K) ↦ (Spec.preimage g).hom a) hbase
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      CommRingCat.hom_id, RingHom.id_apply, Polynomial.algebraMap_eq, coe_eval₂RingHom,
      eval₂_C] using h
  · simp [f]

end Field

section UnitCoordinate

variable {K : Type u} [CommRing K]

local notation "𝒜K" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

private theorem dehomogenize_coord_zero_add_smul_unit (c : Kˣ) :
    dehomogenize K 0 (coord K 0 + (c : K) • coord K 1) =
      C (c : K) * (X - C (-(↑c⁻¹ : K))) := by
  rw [dehomogenize_coord_zero_add_smul, mul_sub, ← map_mul]
  simp [add_comm]

private theorem mem_basicOpen_coord_add_smul_of_notMem_chart_zero (c : Kˣ)
    {x : projectiveLine K} (hx : x ∉ Set.range (polynomialChartι K 0)) :
    x ∈ Proj.basicOpen 𝒜K (coord K 0 + (c : K) • coord K 1) := by
  have hx₁ : x ∈ Set.range (polynomialChartι K 1) := by
    apply Or.resolve_left _ hx
    rw [← Set.mem_union, range_polynomialChartι_union_range_polynomialChartι]
    trivial
  obtain ⟨y, rfl⟩ := hx₁
  have hy : (X : K[X]) ∈ y.asIdeal := by
    by_contra hy
    exact hx ((polynomialChartι_mem_range_iff K 1 y).2 hy)
  have hs := (𝒜K 1).add_mem (coord_mem K 0)
    ((𝒜K 1).smul_mem (c : K) (coord_mem K 1))
  rw [← Scheme.Hom.mem_preimage, polynomialChartι_preimage_basicOpen_of_mem hs,
    dehomogenize_coord_one_add_smul]
  exact (PrimeSpectrum.mem_basicOpen _ _).2 fun he ↦ y.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ ((y.asIdeal.add_mem_iff_right hy).mp he) (c.isUnit.map C))

/-- The complement of the point with affine coordinate `-c⁻¹` is the
nonvanishing locus of the homogeneous form `X₀ + c X₁`. -/
theorem basicOpen_coord_add_smul_eq_compl_support (c : Kˣ) :
    Proj.basicOpen 𝒜K (coord K 0 + (c : K) • coord K 1) =
      (polynomialPoint K (RingHom.id K) 0 (-(↑c⁻¹ : K))).ker.support.compl := by
  let a : K := -(↑c⁻¹ : K)
  let p := polynomialPoint K (RingHom.id K) 0 a
  let f := Spec.map (CommRingCat.ofHom (evalRingHom a))
  let s := coord K 0 + (c : K) • coord K 1
  have hs : s ∈ 𝒜K 1 :=
    (𝒜K 1).add_mem (coord_mem K 0) ((𝒜K 1).smul_mem _ (coord_mem K 1))
  have hp : p = f ≫ polynomialChartι K 0 := polynomialPoint_def K (RingHom.id K) 0 a
  have : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id
    ((polynomialPoint_over K (RingHom.id K) 0 a).trans (Spec.map_id (CommRingCat.of K)))
  have hpr : (p.ker.support : Set (projectiveLine K)) = Set.range p :=
    p.support_ker.trans p.isClosedEmbedding.isClosed_range.closure_eq
  have hfr : Set.range f = PrimeSpectrum.zeroLocus {X - C a} := by
    -- The affine evaluation map on spectra is prime ideal contraction.
    change Set.range (PrimeSpectrum.comap (evalRingHom a)) = _
    rw [range_comap_of_surjective _ (evalRingHom a) (fun k ↦ ⟨C k, eval_C⟩),
      ker_evalRingHom, PrimeSpectrum.zeroLocus_span]
  have hpRange : Set.range p = polynomialChartι K 0 '' Set.range f := by
    rw [hp, ← Set.range_comp]
    exact congrArg Set.range (funext (Scheme.Hom.comp_apply _ _))
  ext x
  -- Express membership in the open complement by nonmembership in the support.
  change x ∈ Proj.basicOpen 𝒜K s ↔ x ∉ (p.ker.support : Set (projectiveLine K))
  rw [hpr]
  by_cases hx : x ∈ Set.range (polynomialChartι K 0)
  · obtain ⟨y, rfl⟩ := hx
    have hm : polynomialChartι K 0 y ∈ Set.range p ↔ y ∈ Set.range f := by
      rw [hpRange, Set.mem_image]
      exact ⟨fun ⟨z, hz, he⟩ ↦ (polynomialChartι K 0).isOpenEmbedding.injective he ▸ hz,
        fun hy ↦ ⟨y, hy, rfl⟩⟩
    rw [hm, hfr, ← Scheme.Hom.mem_preimage, polynomialChartι_preimage_basicOpen_of_mem hs,
      dehomogenize_coord_zero_add_smul_unit, PrimeSpectrum.basicOpen_mul]
    have hu : C (c : K) ∉ y.asIdeal := fun h ↦
      y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (c.isUnit.map C))
    -- Read the intersection in the prime spectrum of the polynomial chart.
    change ((y : PrimeSpectrum K[X]) ∈ PrimeSpectrum.basicOpen (C (c : K)) ∧
      (y : PrimeSpectrum K[X]) ∈ PrimeSpectrum.basicOpen (X - C a)) ↔ _
    refine (and_iff_right ((PrimeSpectrum.mem_basicOpen _ _).mpr hu)).trans ?_
    exact Set.ext_iff.mp (PrimeSpectrum.basicOpen_eq_zeroLocus_compl (X - C a)) y
  · have hp' : x ∉ Set.range p := fun hx' ↦ by
      rw [hpRange] at hx'
      exact hx (Set.image_subset_range _ _ hx')
    exact iff_of_true (mem_basicOpen_coord_add_smul_of_notMem_chart_zero c hx) hp'

end UnitCoordinate

end TauCeti.AlgebraicGeometry.projectiveLine
