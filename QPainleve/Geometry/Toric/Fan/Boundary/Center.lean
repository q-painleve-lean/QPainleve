/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.Boundary.Ray.Scheme
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import QPainleve.Algebra.MonoidAlgebra.Smooth
import QPainleve.Algebra.Polynomial.Laurent
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Affine
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.BaseChange.Subfan
import QPainleve.Geometry.Toric.RegularChart
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.MonoidAlgebra.Face
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.ClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Binomial centers on toric boundary rays

In a rank-two fan, the boundary in a ray's affine chart is the one-dimensional torus.
A primitive character annihilating the ray gives a Laurent coordinate on this torus.
For a nonzero parameter `c` in the coefficient field, the equation `1 + c * z^m = 0` cuts
out a reduced point. Its ideal in the ray chart includes the ray ideal and the binomial.

This uses the affine orbit description in Fulton, *Introduction to Toric Varieties*, §3.1,
for the smooth boundary centers of Gross, Hacking and Keel, *Moduli of surfaces with an
anti-canonical cycle*, Definition 1.2. The scheme structure comes from Tau Ceti's
`AddSubmonoid.faceRestriction` and `ker_laurentEval_neg_inv`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial TopologicalSpace
open _root_.AddMonoidAlgebra

namespace TauCeti.Toric.Fan.Ray

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (ρ : Φ.Ray)
  (k : Type u) [Field k]

local notation "R" => affineChartRing k Φ.lattice ρ.toCone.val
local notation "v" => ρ.primitiveGenerator

variable {m : N →+ ℤ}

variable {k}

/-- The boundary point with parameter `c`, included into the entire fan scheme. -/
def binomialCenter (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    Spec (.of k) ⟶ (Φ.finiteFanScheme k) :=
  ρ.binomialCenterToRayChart hdim hm hprim c ≫ Φ.affineChartι k ρ.toCone

/-- The center is the point of the ray chart defined by the binomial evaluation map. -/
theorem binomialCenter_def (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenter hdim hm hprim c =
      Spec.map (CommRingCat.ofHom (ρ.binomialCenterEval k hdim hm hprim c).toRingHom) ≫
        Φ.affineChartι k ρ.toCone := by
  rw [binomialCenter, binomialCenterToRayChart_def]

/-- Negating the primitive orbit character inverts the center parameter. The resulting
sections coincide as morphisms from the coefficient field. -/
theorem binomialCenter_neg_inv (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hs : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenter hdim (m := -m) (by simp [hm])
        (neg_involutive.surjective.comp hs) c⁻¹ =
      ρ.binomialCenter hdim hm hs c := by
  have h := ρ.binomialCenterToRayChart_neg_inv hdim hm hs c
  simp only [binomialCenter, h]

/-- A binomial center is a section of the structural morphism. -/
@[reassoc, simp]
theorem binomialCenter_comp_structureMap (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenter hdim hm hprim c ≫ Φ.finiteFanSchemeToSpec k = 𝟙 _ := by
  rw [binomialCenter, Category.assoc, Φ.affineChartι_finiteFanSchemeToSpec k,
    binomialCenterToRayChart_comp_specAlgebraMap]

/-- A binomial center is a reduced closed point over the coefficient field of the fan scheme. -/
instance isClosedImmersion_binomialCenter (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    IsClosedImmersion (ρ.binomialCenter hdim hm hprim c) :=
  isClosedImmersion_of_comp_eq_id _ _ (ρ.binomialCenter_comp_structureMap hdim hm hprim c)

open Scheme.IdealSheafData in
/-- The ideal sheaf of the ambient center restricts to the binomial and ray equations. -/
theorem comap_ker_binomialCenter_rayChart (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    (ρ.binomialCenter hdim hm hprim c).ker.comap (Φ.affineChartι k ρ.toCone) =
      ofIdealTop ((
        rayChartIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property)
          (Ray.toToricRay Φ ρ ρ.toCone le_rfl) k ⊔
        Ideal.span {1 + algebraMap k R (c : k) * single (ρ.chartCharacter hm) 1}).map
          (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let j := Φ.affineChartι k ρ.toCone
  let t := Spec.map (CommRingCat.ofHom (ρ.binomialCenterEval k hdim hm hprim c).toRingHom)
  let s := ρ.binomialCenter hdim hm hprim c
  have hcomp : t ≫ j = s := (ρ.binomialCenter_def hdim hm hprim c).symm
  have hrange : Set.range s ⊆ Set.range j := by
    rw [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have H : IsPullback t (𝟙 _) j s := by
    rw [IsOpenImmersion.lift_uniq j s hrange t hcomp]
    exact IsOpenImmersion.isPullback_lift_id s j hrange
  rw [← ker_eq_comap_of_isPullback_of_isOpenImmersion j H]
  exact (Scheme.Hom.ker_Spec_map _).trans (congrArg
    (fun I : Ideal R ↦ ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom))
    (ρ.ker_binomialCenterEval k hdim hm hprim c))

variable (k)
/-- Two parameters give the same center on a fixed ray exactly when they are equal. -/
theorem binomialCenter_injective (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    Function.Injective (ρ.binomialCenter (k := k) hdim hm hprim) := by
  intro c d h
  apply ρ.binomialCenterToRayChart_injective (k := k) hdim hm hprim
  simpa only [binomialCenter, cancel_mono] using h

open Scheme.IdealSheafData in
private theorem boundaryIdeal_comap_rayChart (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).comap (Φ.affineChartι k ρ.toCone) =
      (ρ.orbitToRayChart (k := k) hdim hm hprim).ker := by
  let f := ρ.orbitToRayChart (k := k) hdim hm hprim
  rw [toricBoundaryIdeal_def k, comap_vanishingIdeal_of_isOpenImmersion]
  let j := Φ.affineChartι k ⟨⊥, Φ.bot_mem ρ.toCone.property⟩
  have hclosed := j.isOpenEmbedding.isOpen_range.isClosed_compl.preimage
    (Φ.affineChartι k ρ.toCone).continuous
  have hZ : (⟨Φ.affineChartι k ρ.toCone ⁻¹'
      (Set.range j)ᶜ, hclosed⟩ : Closeds (affineChart k Φ.lattice ρ.toCone.val)) =
      f.ker.support := by
    ext1
    rw [f.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq,
      ρ.range_orbitToRayChart (k := k) hdim hm hprim]
    rfl
  exact (congrArg vanishingIdeal hZ).trans f.ker_eq_vanishingIdeal_support.symm

private theorem boundaryIdeal_le_ker_orbit_comp (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩ ≤
      (ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone).ker := by
  rw [toricBoundaryIdeal_def k]
  apply Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    ρ.range_orbitToRayChart (k := k) hdim hm hprim]
  exact Set.image_preimage_subset _ _

/-- The orbit is a chart of the reduced boundary, obtained by restricting the affine ray chart. -/
def orbitToBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    Spec (.of (LaurentPolynomial k)) ⟶ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme :=
  IsClosedImmersion.lift (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι
    (ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone)
    (by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact boundaryIdeal_le_ker_orbit_comp ρ k hdim hm hprim)

/-- The ray orbit in the boundary has its original inclusion into the fan scheme. -/
@[reassoc, simp]
theorem orbitToBoundary_comp_subschemeι (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    ρ.orbitToBoundary k hdim hm hprim ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι =
      ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone :=
  IsClosedImmersion.lift_fac _ _ _

/-- The toric structure map on the ray orbit is the structure map of the Laurent ring. -/
theorem orbitToBoundary_comp_finiteFanSchemeToSpec
    (hdim : Module.finrank ℤ N = 2) (hm : m v = 0) (hprim : Function.Surjective m) :
    ρ.orbitToBoundary k hdim hm hprim ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι ≫
        Φ.finiteFanSchemeToSpec k =
      Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) := by
  rw [orbitToBoundary_comp_subschemeι_assoc,
    Φ.affineChartι_finiteFanSchemeToSpec k, orbitToRayChart_comp_specAlgebraMap]

/-- The affine ray orbit is the scheme-theoretic restriction of the boundary to the ray chart. -/
theorem isPullback_orbitToBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    IsPullback (ρ.orbitToRayChart (k := k) hdim hm hprim) (ρ.orbitToBoundary k hdim hm hprim)
      (Φ.affineChartι k ρ.toCone) (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι := by
  apply isPullback_of_isClosedImmersion
  · exact (ρ.orbitToBoundary_comp_subschemeι k hdim hm hprim).symm
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact boundaryIdeal_comap_rayChart ρ k hdim hm hprim

/-- The ray orbit is an open subscheme of the reduced boundary. -/
instance isOpenImmersion_orbitToBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    IsOpenImmersion (ρ.orbitToBoundary k hdim hm hprim) :=
  MorphismProperty.of_isPullback (ρ.isPullback_orbitToBoundary k hdim hm hprim)
    (Φ.isOpenImmersion_affineChartι k ρ.toCone)

variable {k}

/-- The binomial point as a point over the coefficient field of the reduced boundary. -/
def binomialCenterOnBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    Spec (.of k) ⟶ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme :=
  Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
    ρ.orbitToBoundary k hdim hm hprim

/-- On the ray orbit, a binomial center is Laurent evaluation at `-c⁻¹`. -/
theorem binomialCenterOnBoundary_def (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenterOnBoundary hdim hm hprim c =
      Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
        ρ.orbitToBoundary k hdim hm hprim :=
  (rfl)

/-- Including the binomial point from the boundary gives the same point of the fan scheme. -/
@[reassoc, simp]
theorem binomialCenterOnBoundary_comp_subschemeι (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenterOnBoundary hdim hm hprim c ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι =
      ρ.binomialCenter hdim hm hprim c := by
  rw [binomialCenterOnBoundary, Category.assoc, orbitToBoundary_comp_subschemeι,
    binomialCenter, binomialCenterToRayChart_eq_comp]
  simp only [Category.assoc]

/-- The binomial point on the boundary is a section over the coefficient field. -/
@[reassoc (attr := simp)]
theorem binomialCenterOnBoundary_comp_structureMap (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenterOnBoundary hdim hm hprim c ≫
      ((Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme ↘ Spec (.of k)) = 𝟙 _ := by
  rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, Φ.finiteFanScheme_over k, ← Category.assoc,
    binomialCenterOnBoundary_comp_subschemeι, binomialCenter_comp_structureMap]

/-- Negating the orbit character and inverting the parameter leaves the section of the
reduced boundary unchanged. -/
theorem binomialCenterOnBoundary_neg_inv (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hs : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenterOnBoundary hdim (m := -m) (by simp [hm])
        (neg_involutive.surjective.comp hs) c⁻¹ =
      ρ.binomialCenterOnBoundary hdim hm hs c := by
  apply (cancel_mono (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι).mp
  exact (ρ.binomialCenterOnBoundary_comp_subschemeι (m := -m) hdim (by simp [hm])
    (neg_involutive.surjective.comp hs) c⁻¹).trans
    ((ρ.binomialCenter_neg_inv hdim hm hs c).trans
      (ρ.binomialCenterOnBoundary_comp_subschemeι hdim hm hs c).symm)

/-- The binomial point is a reduced closed point of the boundary. -/
instance isClosedImmersion_binomialCenterOnBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    IsClosedImmersion (ρ.binomialCenterOnBoundary hdim hm hprim c) := by
  have : IsClosedImmersion (ρ.binomialCenterOnBoundary hdim hm hprim c ≫
      (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι) := by
    rw [binomialCenterOnBoundary_comp_subschemeι]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι

/-- Every section over a field of the reduced boundary in a ray chart is the binomial
point for some nonzero parameter in the prescribed primitive character. -/
theorem exists_binomialCenterOnBoundary_eq_of_mem_rayChart
    (hdim : Module.finrank ℤ N = 2) (hm : m v = 0) (hprim : Function.Surjective m)
    (p : Spec (.of k) ⟶ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme)
    (hp : p ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι ≫ Φ.finiteFanSchemeToSpec k = 𝟙 _)
    (hx : (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι (p (IsLocalRing.closedPoint k)) ∈
      Set.range (Φ.affineChartι k ρ.toCone)) :
    ∃ c : kˣ, ρ.binomialCenterOnBoundary hdim hm hprim c = p := by
  let o := ρ.orbitToBoundary k hdim hm hprim
  have hmem : Set.range p ⊆ Set.range o := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint k),
      Scheme.Pullback.range_snd_of_isPullback (ρ.isPullback_orbitToBoundary k hdim hm hprim)]
    exact hx
  let l := IsOpenImmersion.lift o p hmem
  have hl : l ≫ o = p := IsOpenImmersion.lift_fac _ _ _
  have hbase : l ≫ Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) = 𝟙 _ := by
    rw [← ρ.orbitToBoundary_comp_finiteFanSchemeToSpec k hdim hm hprim,
      ← Category.assoc l o, hl, hp]
  have hl' : l ≫ Spec.algebraMap k (LaurentPolynomial k) = Spec.algebraMap k k := by
    simpa only [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      using hbase
  obtain ⟨f, hf⟩ := TauCeti.AlgebraicGeometry.exists_algHom_SpecMap_eq l hl'
  obtain ⟨u, rfl⟩ := laurentEvalEquiv.surjective f
  refine ⟨(-u)⁻¹, ?_⟩
  rw [binomialCenterOnBoundary_def, ← hl, ← hf, laurentEvalEquiv_apply]
  simp [o]

variable (k)
/-- The ray chart of the reduced boundary is a smooth relative curve over the coefficient field. -/
theorem smoothOfRelativeDimension_orbitToBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) :
    SmoothOfRelativeDimension 1
      (ρ.orbitToBoundary k hdim hm hprim ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subschemeι ≫
        Φ.finiteFanSchemeToSpec k) := by
  rw [orbitToBoundary_comp_finiteFanSchemeToSpec]
  have hSmooth := AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_finsupp_int k (Fin 1)
  rw [Nat.card_fin] at hSmooth
  let e : (Fin 1 →₀ ℤ) ≃+ ℤ := Finsupp.uniqueAddEquiv 0
  have hLaurent : Algebra.IsStandardSmoothOfRelativeDimension 1 k (LaurentPolynomial k) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (AddMonoidAlgebra.domCongr k k e)
  exact smoothOfRelativeDimension_spec_algebraMap 1 k (LaurentPolynomial k)

variable {k}

/-- The binomial point on the boundary lies in the open ray orbit. -/
theorem range_binomialCenterOnBoundary_subset_range_orbitToBoundary
    (hdim : Module.finrank ℤ N = 2) (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    Set.range (ρ.binomialCenterOnBoundary hdim hm hprim c) ⊆
      Set.range (ρ.orbitToBoundary k hdim hm hprim) := by
  rw [binomialCenterOnBoundary, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact Set.image_subset_range _ _

section SingularLocus

open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

variable [Nonempty Φ.cones]

local notation "base" => Spec (CommRingCat.of k)
local notation "C" => Scheme.IdealSheafData.subscheme (Φ.toricBoundaryIdeal k inferInstance)
local notation "I" => Scheme.singularLocus k C

/-- The reduced toric boundary is locally of finite presentation over its field. -/
instance locallyOfFinitePresentation_toricBoundary : LocallyOfFinitePresentation (C ↘ base) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over k]
  infer_instance

/-- All points of a binomial center lie on the smooth open orbit of its ray. -/
theorem range_binomialCenterOnBoundary_subset_smoothLocus
    (hdim : Module.finrank ℤ N = 2) (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    Set.range (ρ.binomialCenterOnBoundary hdim hm hprim c) ⊆ (C ↘ base).smoothLocus := by
  let t := ρ.orbitToBoundary k hdim hm hprim
  let f := C ↘ base
  have : SmoothOfRelativeDimension 1 (t ≫ f) := by
    simpa only [t, f, over_eq_subschemeι_comp, Φ.finiteFanScheme_over k] using
      ρ.smoothOfRelativeDimension_orbitToBoundary k hdim hm hprim
  have : Smooth (t ≫ f) := SmoothOfRelativeDimension.smooth 1 _
  refine (ρ.range_binomialCenterOnBoundary_subset_range_orbitToBoundary hdim hm hprim c).trans ?_
  rintro _ ⟨y, rfl⟩
  apply (t.mem_preimage).mp
  rw [t.preimage_smoothLocus_eq f, (t ≫ f).smoothLocus_eq_top]
  exact TopologicalSpace.Opens.mem_top y

variable [PrestableFamily ((Φ.toricBoundaryIdeal k inferInstance).subscheme ↘ Spec (.of k))]

/-- A binomial center is away from the nodes, so its Cartier ideal restricts to
the unit ideal on the singular locus. -/
theorem comap_ker_binomialCenterOnBoundary_singularLocus
    (hdim : Module.finrank ℤ N = 2) (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    (ρ.binomialCenterOnBoundary hdim hm hprim c).ker.comap (I).subschemeι = ⊤ := by
  let p := ρ.binomialCenterOnBoundary hdim hm hprim c
  have hdisj := ρ.range_binomialCenterOnBoundary_subset_smoothLocus (k := k) hdim hm hprim c
  rw [comap_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ, Scheme.Hom.coe_preimage,
    TopologicalSpace.Closeds.coe_compl, Scheme.Hom.support_ker,
    p.isClosedEmbedding.isClosed_range.closure_eq, Set.eq_univ_iff_forall]
  intro x hx
  have hs : (I).subschemeι x ∈ (I).support := (I).range_subschemeι.le (Set.mem_range_self x)
  exact ((C).mem_support_singularLocus_iff_notMem_smoothLocus _).mp hs (hdisj hx)

end SingularLocus

/-- The binomial point is an effective Cartier divisor on the reduced toric boundary. -/
theorem isEffectiveCartier_ker_binomialCenterOnBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    (ρ.binomialCenterOnBoundary hdim hm hprim c).ker.IsEffectiveCartier := by
  let j := ρ.orbitToBoundary k hdim hm hprim
  have : SmoothOfRelativeDimension 1
      (j ≫ (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme ↘ Spec (.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, Φ.finiteFanScheme_over k]
    exact ρ.smoothOfRelativeDimension_orbitToBoundary k _ _ _
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id_of_isOpenImmersion _
    (ρ.binomialCenterOnBoundary_comp_structureMap hdim hm hprim c) j
    (ρ.range_binomialCenterOnBoundary_subset_range_orbitToBoundary hdim hm hprim c)

/-- The ideal of the boundary center is the residue-field ideal of its closed point. -/
theorem exists_closedPoint_ker_binomialCenterOnBoundary (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ) :
    ∃ p : (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).subscheme, IsClosed ({p} : Set _) ∧
      (ρ.binomialCenterOnBoundary hdim hm hprim c).ker =
        (Scheme.fromSpecResidueField _ p).ker := by
  let s := ρ.binomialCenterOnBoundary hdim hm hprim c
  let p := s (IsLocalRing.closedPoint k)
  refine ⟨p, ?_, s.ker_eq_ker_fromSpecResidueField⟩
  have hrange : Set.range s = {p} :=
    Set.range_eq_singleton fun z ↦ congrArg s (Subsingleton.elim z _)
  rw [← hrange]
  exact s.isClosedEmbedding.isClosed_range

/-- Two binomial centers can coincide only if their rays agree. Distinct ray charts
intersect in the dense torus, whereas these centers lie on the boundary. -/
theorem eq_of_binomialCenter_eq {τ : Φ.Ray} {m' : N →+ ℤ} (hdim : Module.finrank ℤ N = 2)
    (hm : m v = 0) (hprim : Function.Surjective m) (c : kˣ)
    (hm' : m' τ.primitiveGenerator = 0) (hprim' : Function.Surjective m') (d : kˣ)
    (h : ρ.binomialCenter hdim hm hprim c = τ.binomialCenter hdim hm' hprim' d) : ρ = τ := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  let p := ρ.binomialCenter hdim hm hprim c pt
  let σ := ρ.toCone ⊓ τ.toCone
  have hpρ : p ∈ Set.range (Φ.affineChartι k ρ.toCone) := by
    dsimp only [p]
    rw [binomialCenter_def, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  have hpτ : p ∈ Set.range (Φ.affineChartι k τ.toCone) := by
    dsimp only [p]
    rw [h, binomialCenter_def, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  have hp : p ∈ Set.range (Φ.affineChartι k σ) := by
    rw [← Φ.range_affineChartι_inter k]
    exact ⟨hpρ, hpτ⟩
  have hD : p ∈ ((Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).support : Set (Φ.finiteFanScheme k)) := by
    dsimp only [p]
    rw [← (Φ.toricBoundaryIdeal k ⟨ρ.toCone⟩).range_subschemeι,
      ← binomialCenterOnBoundary_comp_subschemeι, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  have hσ : σ.val ≠ ⊥ := by
    intro hbot
    have heq : σ = ⟨⊥, Φ.bot_mem ρ.toCone.property⟩ := Subtype.ext hbot
    rw [heq] at hp
    exact (Φ.support_toricBoundaryIdeal k ⟨ρ.toCone⟩ ▸ hD) hp
  have hρ : σ.val.IsFaceOf ρ.toCone.val :=
    Φ.isFaceOf_of_le ρ.toCone.property σ.property inf_le_left
  have hτ : σ.val.IsFaceOf τ.toCone.val :=
    Φ.isFaceOf_of_le τ.toCone.property σ.property inf_le_right
  rw [ρ.toCone_eq_hull_primitiveGenerator] at hρ
  rw [τ.toCone_eq_hull_primitiveGenerator] at hτ
  apply Subtype.ext
  apply Subtype.ext
  exact ((hρ.eq_bot_or_eq_of_hull_singleton _).resolve_left hσ |>.trans
    ρ.toCone_eq_hull_primitiveGenerator.symm).symm.trans
    ((hτ.eq_bot_or_eq_of_hull_singleton _).resolve_left hσ |>.trans
      τ.toCone_eq_hull_primitiveGenerator.symm)
end TauCeti.Toric.Fan.Ray
