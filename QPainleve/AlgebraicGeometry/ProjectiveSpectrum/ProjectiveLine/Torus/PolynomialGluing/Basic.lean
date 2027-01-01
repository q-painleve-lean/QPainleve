/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Gluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.Algebra.Module.LocalizedModule.Span
import QPainleve.Algebra.Module.Projective.CompHom
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.RingTheory.Pure.Localization
import QPainleve.RingTheory.Pure.Polynomial
import QPainleve.RingTheory.Pure.ScalarAction
import TauCeti.Algebra.Algebra.Tower

/-!
# Gluing polynomial lattices in Laurent coordinates

The first chart acts by evaluating polynomials at the Laurent variable, the
second by evaluation at its inverse. The resulting torus lattices are available
directly for pullback and the gluing comparisons.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial Module

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

section

variable (R : Type u) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R[T;T⁻¹] M]

/-- The polynomial action on the common module in the parameter of chart `i`. -/
@[instance_reducible] def chartPolynomialModule (i : Fin 2) : Module (Polynomial R) M :=
  Module.compHom M (Polynomial.aeval (R := R) (T (if i = 0 then 1 else -1) : R[T;T⁻¹])).toRingHom

/-- Chart scalars act by evaluation at the signed Laurent monomial. -/
theorem chartPolynomialModule_smul (i : Fin 2) (p : Polynomial R) (x : M) :
    letI := chartPolynomialModule R M i
    p • x = Polynomial.aeval (T (if i = 0 then 1 else -1) : R[T;T⁻¹]) p • x := by rfl

/-- The parameter of either chart acts by its signed Laurent monomial. -/
theorem chartPolynomialModule_X_smul (i : Fin 2) (x : M) :
    letI := chartPolynomialModule R M i
    (Polynomial.X : Polynomial R) • x = (T (if i = 0 then 1 else -1) : R[T;T⁻¹]) • x := by
  rw [chartPolynomialModule_smul, Polynomial.aeval_X]

open scoped Pointwise in
/-- The two chart parameters transport membership by opposite shifts. -/
theorem chartPolynomialModule_X_smul_mem_iff_of_shift {R M ι : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] [AddGroup ι] {P : ι → Submodule R M} {b : ι}
    (i : Fin 2) (hs : ∀ n, (T 1 : R[T;T⁻¹]) • P n = P (n + b)) (n : ι) (x : M) :
    letI := chartPolynomialModule R M i
    (Polynomial.X : Polynomial R) • x ∈ P (n + (if i = 0 then (1 : ℤ) else -1) • b) ↔
      x ∈ P n := by
  let := chartPolynomialModule R M i
  rw [chartPolynomialModule_X_smul]
  exact Submodule.T_smul_mem_iff_of_shift hs _ n x

/-- Either chart parameter acts invertibly on the Laurent module. -/
theorem bijective_chartPolynomialModule_X_smul (i : Fin 2) :
    letI := chartPolynomialModule R M i
    Function.Bijective fun x : M ↦ (Polynomial.X : Polynomial R) • x := by
  let := chartPolynomialModule R M i
  simp only [chartPolynomialModule_X_smul]
  exact MulAction.bijective (unitOfInvertible (T (if i = 0 then 1 else -1) : R[T;T⁻¹]))

/-- The chart action is compatible with the original base scalars. -/
theorem isScalarTower_chartPolynomialModule [Module R M] [IsScalarTower R R[T;T⁻¹] M]
    (i : Fin 2) :
    letI := chartPolynomialModule R M i
    IsScalarTower R (Polynomial R) M := by
  exact (Polynomial.aeval (R := R)
    (T (if i = 0 then 1 else -1) : R[T;T⁻¹])).isScalarTower_compHom (M := M)

/-- Two finite projective polynomial lattices in a single Laurent module, using
the variable at zero and the inverse variable at infinity. -/
structure PolynomialLattices where
  /-- The two submodules in their respective polynomial coordinates. -/
  chart : ∀ i : Fin 2, letI := chartPolynomialModule R M i
                       Submodule (Polynomial R) M
  /-- Each chart is finite over its own polynomial ring. -/
  finite : ∀ i, Module.Finite (Polynomial R) (chart i)
  /-- Each chart is projective over its own polynomial ring. -/
  projective : ∀ i, Projective (Polynomial R) (chart i)
  /-- The embedded chart becomes the common module upon inverting its parameter. -/
  localized : ∀ i, letI := chartPolynomialModule R M i
                   IsLocalizedModule (Submonoid.powers Polynomial.X) (chart i).subtype

variable {R M}

namespace PolynomialLattices

variable [Module R M] [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

/-- The chart over the common coefficient ring, forgetting the choice of
polynomial coordinate. -/
def baseChart (i : Fin 2) : Submodule R M :=
  letI := chartPolynomialModule R M i
  letI := isScalarTower_chartPolynomialModule R M i
  (L.chart i).restrictScalars R

/-- Express the base chart as the restriction of the polynomial lattice. -/
theorem baseChart_eq_restrictScalars (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := isScalarTower_chartPolynomialModule R M i
    L.baseChart i = (L.chart i).restrictScalars R := by rfl

@[simp] theorem mem_baseChart (i : Fin 2) {x : M} : x ∈ L.baseChart i ↔ x ∈ L.chart i :=
  by rfl

@[simp] theorem coe_baseChart (i : Fin 2) : (L.baseChart i : Set M) = (L.chart i : Set M) :=
  by rfl

end PolynomialLattices

/-- Two lattice pairs agree when their submodules agree in each chart. -/
@[ext] theorem PolynomialLattices.ext {L K : PolynomialLattices R M}
    (h : ∀ i, L.chart i = K.chart i) : L = K := by
  cases L
  cases K
  congr
  exact funext h

end

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "D₀(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U₀(" A ")" => D₀(A,0) ⊓ D₀(A,1)
local notation "D(" i ")" => D₀(R,i)
local notation "U" => U₀(R)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

/-- At either end, the polynomial action on torus sections factors through the
Laurent action in the coordinate of that chart. -/
theorem isScalarTower_chartPolynomialModule_laurentModuleAt (M : (projectiveLine R).Modules)
    (i : Fin 2) :
    letI := chartPolynomialModule R Γ(M, U) i
    letI := laurentModuleAt R M i
    IsScalarTower (Polynomial R) R[T;T⁻¹] Γ(M, U) := by
  let := chartPolynomialModule R Γ(M, U) i
  let := laurentModuleAt R M i
  apply IsScalarTower.of_algebraMap_smul
  intro p x
  change Polynomial.toLaurent p • x = p • x
  rw [laurentModuleAt_smul R M i, chartPolynomialModule_smul,
    ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
    laurentModuleAt_smul R M 0, AlgEquiv.apply_symm_apply, restrict_affineCoordinateAlgEquiv]

namespace PolynomialLattices

section

variable {R} {M : Type*} [AddCommGroup M] [Module R[T;T⁻¹] M] (L : PolynomialLattices R M)

variable [Module R M] [IsScalarTower R R[T;T⁻¹] M] in
/-- Each lattice embeds purely over the coefficient ring. In particular,
tensoring with a nonflat algebra still preserves both inclusions. -/
theorem isPure_chart_subtype (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := isScalarTower_chartPolynomialModule R M i
    ((L.chart i).restrictScalars R).subtype.IsPure := by
  let := chartPolynomialModule R M i
  have := isScalarTower_chartPolynomialModule R M i
  have := L.projective i
  have := L.localized i
  change ((L.chart i).subtype.restrictScalars R).IsPure
  rw [IsLocalizedModule.isPure_away_iff Polynomial.X (L.chart i).subtype]
  exact ((Polynomial.isPure_lsmul_iff_contentIdeal_eq_top _).mpr
    Polynomial.contentIdeal_X).lsmul_of_flat

/-- A polynomial submodule localizes to the common module precisely
when it spans over the functions on the torus. This holds in either
chart with the Laurent coordinate at zero on the common module. -/
theorem isLocalizedModule_iff_span_eq_top (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := Module.compHom M (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
    ∀ A : Submodule (Polynomial R) M,
      IsLocalizedModule (Submonoid.powers Polynomial.X) A.subtype ↔
        Submodule.span Γ(P, U) (A : Set M) = ⊤ := by
  let := chartPolynomialModule R M i
  let := Module.compHom M (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
  intro A
  let coord := (torusCoordinateAlgEquiv R i).toRingEquiv
  let := (coord.toRingHom.comp (algebraMap (Polynomial R) R[T;T⁻¹])).toAlgebra
  have : IsLocalization.Away (Polynomial.X : Polynomial R) Γ(P, U) :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers Polynomial.X)
      coord).mp inferInstance
  have : IsScalarTower (Polynomial R) Γ(P, U) M := by
    apply IsScalarTower.of_algebraMap_smul
    intro p x
    change (torusCoordinateAlgEquiv R 0).symm
      (torusCoordinateAlgEquiv R i (algebraMap (Polynomial R) R[T;T⁻¹] p)) • x = _
    rw [algebraMap_eq_toLaurent, ← restrict_affineCoordinateAlgEquiv,
      torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
      chartPolynomialModule_smul]
  rw [LinearMap.isLocalizedModule_iff_span_range_eq_top (A := Γ(P, U))
    (Submonoid.powers Polynomial.X) A.subtype Subtype.val_injective]
  exact iff_of_eq (congrArg (fun s : Set M ↦ Submodule.span Γ(P, U) s = ⊤) Subtype.range_coe)

end

section

variable {R} {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M] (L : PolynomialLattices R M)

/-- Transport polynomial lattices to the restriction maps of the structure sheaf.
The overlap is the original module and both restriction maps are inclusions. -/
@[expose] def toTorusLattices : TorusLattices R := by
  let := Module.compHom M (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
  let chart (i : Fin 2) : ModuleCat.{u} Γ(P, D(i)) :=
    letI := Module.compHom (L.chart i) (affineCoordinateAlgEquiv R i).symm.toRingEquiv.toRingHom
    ModuleCat.of Γ(P, D(i)) (L.chart i)
  let res (i : Fin 2) :=
    letI := Module.compHom (L.chart i) (affineCoordinateAlgEquiv R i).symm.toRingEquiv.toRingHom
    let restrictionMap := ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op).hom
    show L.chart i →ₛₗ[restrictionMap] M from
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        obtain ⟨p, rfl⟩ := (affineCoordinateAlgEquiv R i).surjective r
        let := chartPolynomialModule R M i
        change ((affineCoordinateAlgEquiv R i).symm (affineCoordinateAlgEquiv R i p)) •
          (x : L.chart i).val = (torusCoordinateAlgEquiv R 0).symm
            ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
              (affineCoordinateAlgEquiv R i p)) • (x : L.chart i).val
        rw [AlgEquiv.symm_apply_apply,
          torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
          chartPolynomialModule_smul] }
  exact ⟨⟨ModuleCat.of _ M, chart, res, fun i ↦ Subtype.val_injective, by
    intro i
    change Submodule.span Γ(P, U) (Set.range (L.chart i).subtype) = ⊤
    exact (congrArg (Submodule.span Γ(P, U)) Subtype.range_coe).trans
      ((isLocalizedModule_iff_span_eq_top i (L.chart i)).mp (L.localized i))⟩,
    by
      refine (ModuleCat.LatticeFamily.isFiniteProjective_iff _).mpr fun i ↦ ?_
      have := L.finite i
      have := L.projective i
      exact Module.finite_projective_compHom (affineCoordinateAlgEquiv R i).symm.toRingEquiv
        (L.chart i)⟩

/-- An overlap scalar acts through its Laurent expression in the coordinate at zero. -/
theorem toTorusLattices_overlap_smul (r : Γ(P, U)) (x : L.toTorusLattices.obj.overlap) :
    r • x = (torusCoordinateAlgEquiv R 0).symm r • (show M from x) := by rfl

/-- A chart scalar acts through its polynomial expression in that chart's parameter. -/
theorem toTorusLattices_chart_smul (i : Fin 2) (r : Γ(P, D(i)))
    (x : L.toTorusLattices.obj.chart i) :
    r • x = (affineCoordinateAlgEquiv R i).symm r • (show L.chart i from x) := by rfl

@[simp] theorem toTorusLattices_res_apply (i : Fin 2) (x : L.chart i) :
    L.toTorusLattices.obj.res i x = x.val := rfl

@[simp] theorem range_toTorusLattices_res (i : Fin 2) :
    Set.range (L.toTorusLattices.obj.res i) = (L.chart i : Set M) := Subtype.range_coe

/-- The bundle obtained by gluing the two polynomial charts. -/
abbrev bundle : FiniteLocallyFreeSheaf P :=
  (torusLatticeEquivalence R).inverse.obj L.toTorusLattices

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

/-- The canonical torus comparison for the glued bundle, linear over Laurent polynomials. -/
def gluedLaurentEquiv : Γ(E, U) ≃ₗ[R[T;T⁻¹]] M :=
  let f := gluedTorusEquiv R L.toTorusLattices
  { f.toAddEquiv with
    map_smul' := by
      intro p x
      change f (p • x) = p • (show M from f x)
      rw [laurentModuleAt_smul R _ 0, map_smul, toTorusLattices_overlap_smul,
        AlgEquiv.symm_apply_apply] }

include L in
/-- The two polynomial lattices exhibit the common Laurent module as finite projective. -/
theorem finite_projective_laurent :
    Module.Finite R[T;T⁻¹] M ∧ Module.Projective R[T;T⁻¹] M := by
  obtain ⟨hf, hp⟩ := finite_projective_laurentModule R E L.bundle.property
  exact ⟨Module.Finite.equiv L.gluedLaurentEquiv, Module.Projective.of_equiv L.gluedLaurentEquiv⟩

theorem gluedLaurentEquiv_apply (x : Γ(E, U)) :
    L.gluedLaurentEquiv x = gluedTorusEquiv R L.toTorusLattices x := by rfl

theorem gluedLaurentEquiv_symm_apply (x : M) :
    L.gluedLaurentEquiv.symm x = (gluedTorusEquiv R L.toTorusLattices).symm x := by rfl

/-- The same Laurent-linear comparison recovers both chart lattices. -/
@[simp] theorem gluedLaurentEquiv_image_chartRange (i : Fin 2) :
    L.gluedLaurentEquiv '' chartRange R E i = (L.chart i : Set M) :=
  (gluedTorusEquiv_image_chartRange R L.toTorusLattices i).trans (L.range_toTorusLattices_res i)

/-- In either chart coordinate the gluing comparison is polynomial-linear. -/
def gluedPolynomialEquiv (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := chartPolynomialModule R Γ(E, U) i
    letI := laurentModuleAt R E i
    Γ(E, U) ≃ₗ[Polynomial R] M := by
  let e := L.gluedLaurentEquiv.symm.toAddEquiv
  let := chartPolynomialModule R M i
  let := chartPolynomialModule R Γ(E, U) i
  let := laurentModuleAt R E i
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] Γ(E, U) :=
    isScalarTower_chartPolynomialModule_laurentModuleAt R E i
  exact LinearEquiv.symm (e.toLinearEquiv
    (R := Polynomial R) fun p x ↦ by
      change L.gluedLaurentEquiv.symm (p • x) = p • L.gluedLaurentEquiv.symm x
      rw [← IsScalarTower.algebraMap_smul R[T;T⁻¹] p (L.gluedLaurentEquiv.symm x)]
      change L.gluedLaurentEquiv.symm (p • x) =
        Polynomial.toLaurent p • L.gluedLaurentEquiv.symm x
      rw [chartPolynomialModule_smul,
        ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
        L.gluedLaurentEquiv.symm.map_smul,
        laurentModuleAt_smul R E 0, AlgEquiv.apply_symm_apply,
        restrict_affineCoordinateAlgEquiv, laurentModuleAt_smul R E i])

@[simp] theorem gluedPolynomialEquiv_apply (i : Fin 2) (x : Γ(E, U)) :
    L.gluedPolynomialEquiv i x = L.gluedLaurentEquiv x := by rfl

@[simp] theorem gluedPolynomialEquiv_symm_apply (i : Fin 2) (x : M) :
    (L.gluedPolynomialEquiv i).symm x = L.gluedLaurentEquiv.symm x := by rfl

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable [Module R M] [IsScalarTower R R[T;T⁻¹] M]

/-- The glued Laurent comparison over the coefficient ring. -/
def gluedBaseEquiv : Γ(E, U) ≃ₗ[R] M := by
  have := isScalarTower_laurentModule R E
  exact L.gluedLaurentEquiv.restrictScalars R

@[simp] theorem gluedBaseEquiv_apply (s : Γ(E, U)) :
    L.gluedBaseEquiv s = L.gluedLaurentEquiv s := by rfl

@[simp] theorem gluedBaseEquiv_symm_apply (x : M) :
    L.gluedBaseEquiv.symm x = L.gluedLaurentEquiv.symm x := by rfl

open _root_.AlgebraicGeometry.Scheme.Modules LinearMap in
/-- Testing chart membership on Laurent sections is the same as
testing membership in the image of the corresponding restriction. -/
theorem mem_chart_iff_mem_range (j : Fin 2) (x : M) :
    x ∈ L.chart j ↔ L.gluedBaseEquiv.symm x ∈ range
      (sectionsRestrictionLinear E (homOfLE (inf_basicOpen_coord_le R j))) := by
  rw [← SetLike.mem_coe, ← L.gluedLaurentEquiv_image_chartRange, gluedBaseEquiv_symm_apply,
    LinearMap.mem_range]
  simp only [sectionsRestrictionLinear_apply]
  exact Set.mem_image_iff_of_inverse L.gluedLaurentEquiv.symm_apply_apply
    L.gluedLaurentEquiv.apply_symm_apply

end

section

variable {M : (projectiveLine R).Modules} (J : PolynomialLattices R Γ(M, U₀(R)))

local notation "V" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle J)

/-- For lattices inside torus sections, the common Laurent identification
is linear over the intrinsic ring of functions on the torus. -/
def gluedSectionsEquiv : Γ(V, U) ≃ₗ[Γ(P, U)] Γ(M, U) :=
  J.gluedLaurentEquiv.toAddEquiv.toLinearEquiv
    (map_smul_of_laurentLinear R V M 0 J.gluedLaurentEquiv.toLinearMap)

@[simp] theorem gluedSectionsEquiv_apply (x : Γ(V, U)) :
    J.gluedSectionsEquiv R x = J.gluedLaurentEquiv x := by rfl

@[simp] theorem gluedSectionsEquiv_symm_apply (x : Γ(M, U)) :
    (J.gluedSectionsEquiv R).symm x = J.gluedLaurentEquiv.symm x := by rfl

end

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
