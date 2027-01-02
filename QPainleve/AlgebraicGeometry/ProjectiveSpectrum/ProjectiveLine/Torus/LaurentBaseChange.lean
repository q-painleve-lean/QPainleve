/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.SectionMap
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.CoordinateChange
import QPainleve.AlgebraicGeometry.Modules.Restriction.Pullback
import QPainleve.AlgebraicGeometry.Modules.Pullback.Preimage
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt

/-!
# Laurent sections under a change of base

The restriction image from either chart is generated over the new
coefficient ring by the pullback of its original image. No flatness
or local freeness is needed. On quasicoherent modules, scalar extension
in Laurent coordinates also transports semilinear operators.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "π" => baseChangeProjection R S
local notation "e" => baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S
local notation "B(" M ")" => Functor.obj (pullback π) M

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (M : (projectiveLine R).Modules)

/-- Pullback of Laurent sections as a map over the original coefficient ring. -/
def baseChangeTorusSections :
    letI := sectionsBaseModule R M U(R)
    letI := sectionsBaseModule S B(M) U(S)
    letI := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
    Γ(M, U(R)) →ₗ[R] Γ(B(M), U(S)) :=
  (π).pullbackSectionsBaseLinearOfEq M (isPullback_baseChangeProjection R S).toCommSq e

theorem baseChangeTorusSections_apply (x : Γ(M, U(R))) :
    baseChangeTorusSections S M x = (π).pullbackSectionsLE M U(R) U(S) (e).ge x :=
  (π).pullbackSectionsBaseLinearOfEq_apply M (isPullback_baseChangeProjection R S).toCommSq e x

variable {M} {N : (projectiveLine R).Modules}

/-- The comparison is natural on all modules. -/
@[simp] theorem baseChangeTorusSections_naturality (f : M ⟶ N) (x : Γ(M, U(R))) :
    ((pullback π).map f).app U(S) (baseChangeTorusSections S M x) =
      baseChangeTorusSections S N (f.app U(R) x) := by
  rw [baseChangeTorusSections_apply, baseChangeTorusSections_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

section

variable [M.IsQuasicoherent]

local notation "aff(" A ")" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord A 0) (isAffineOpen_basicOpen_coord A 1)
local notation "bc" => Scheme.Hom.pullbackSectionsHom π aff(R) aff(S) (Eq.ge e)
local notation "bce" => Scheme.Hom.pullbackSectionsLinearEquiv π aff(R) aff(S) (Eq.ge e)

@[simp] theorem pullbackSectionsHom_baseChangeTorusSections
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bc f (baseChangeTorusSections S M x) = baseChangeTorusSections S N (f x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsHom_apply,
    baseChangeTorusSections_apply]

@[simp] theorem pullbackSectionsLinearEquiv_baseChangeTorusSections [N.IsQuasicoherent]
    (a : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bce a (baseChangeTorusSections S M x) = baseChangeTorusSections S N (a x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsLinearEquiv_apply,
    baseChangeTorusSections_apply]

end

section

variable (M) [M.IsQuasicoherent]

/-- Pullback of Laurent sections exhibits scalar extension over the base ring. -/
theorem isBaseChange_baseChangeTorusSections :
    letI := sectionsBaseModule R M U(R)
    letI := sectionsBaseModule S B(M) U(S)
    letI := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
    letI := IsScalarTower.of_compHom R S Γ(B(M), U(S))
    IsBaseChange S (baseChangeTorusSections S M) := by
  unfold baseChangeTorusSections
  exact (π).isBaseChange_pullbackSectionsBaseLinearOfEq M e (isPullback_baseChangeProjection R S)
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))

/-- Finite projectivity over the coordinate ring of the torus survives pullback. -/
theorem finite_projective_baseChangeTorusSections
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))] :
    Module.Finite Γ(projectiveLine S, U(S)) Γ(B(M), U(S)) ∧
      Module.Projective Γ(projectiveLine S, U(S)) Γ(B(M), U(S)) := by
  let ρ := ((π).appLE U(R) U(S) (e).ge).hom
  let := ρ.toAlgebra
  let := Module.compHom Γ(B(M), U(S)) ρ
  have := IsScalarTower.of_compHom Γ(projectiveLine R, U(R)) Γ(projectiveLine S, U(S))
    Γ(B(M), U(S))
  have h := (π).isBaseChange_pullbackSectionsLE_appLE M
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    ((isAffineOpen_basicOpen_coord S 0).inf (isAffineOpen_basicOpen_coord S 1)) (e).ge
  exact ⟨Module.Finite.equiv h.equiv, Module.Projective.of_equiv h.equiv⟩

/-- Maps from the pullback of a quasicoherent module agree if they agree on the
original torus sections and the target restricts injectively from each chart. -/
theorem baseChangeTorusSections_hom_ext {Y : (projectiveLine S).Modules}
    (hy : ∀ i, Function.Injective (Y.presheaf.map (homOfLE (inf_basicOpen_coord_le S i)).op))
    {φ ψ : B(M) ⟶ Y} (h : ∀ x, φ.app U(S) (baseChangeTorusSections S M x) =
      ψ.app U(S) (baseChangeTorusSections S M x)) : φ = ψ := by
  let := sectionsBaseModule R M U(R)
  let := sectionsBaseModule S B(M) U(S)
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  let := sectionsBaseModule S Y U(S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  let a (g : B(M) ⟶ Y) : Γ(B(M), U(S)) →ₗ[S] Γ(Y, U(S)) :=
    (((sectionsBasePresheafFunctor S).map g).app (Opposite.op U(S))).hom
  have he := (isBaseChange_baseChangeTorusSections S M).algHom_ext (a φ) (a ψ) h
  refine hom_ext_of_iSup_eq_top_of_isAffineOpen (iSup_basicOpen_coord_eq_top S)
    (isAffineOpen_basicOpen_coord S) fun i ↦ ?_
  ext x
  apply hy i
  rw [← φ.naturality_apply, ← ψ.naturality_apply]
  exact LinearMap.congr_fun he _

/-- Each new chart image is the coefficient span of the old one.
This also applies when the restrictions have kernels. -/
theorem chartRange_pullback_eq_span_baseChangeTorusSections (i : Fin 2) :
    letI := sectionsBaseModule S B(M) U(S)
    chartRange S B(M) i =
      (Submodule.span S (baseChangeTorusSections S M '' chartRange R M i) :
        Set Γ(B(M), U(S))) := by
  have he := (π).range_map_pullback_eq_span_image_of_isPullback M
    (isAffineOpen_basicOpen_coord R i) (e).ge (isPullback_baseChangeProjection R S)
    (baseChangeProjection_preimage_basicOpen_coord R S i)
    (inf_basicOpen_coord_le R i) (inf_basicOpen_coord_le S i)
  rw [funext (baseChangeTorusSections_apply S M)]
  exact he

end

open scoped AlgebraMonoidAlgebra

local notation "σ" => AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S)

section

attribute [local instance] sectionsBaseModule

variable {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))]
    {f : Γ(M, U(R)) →ₗ[R] Γ(N, U(S))} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

include ht in
/-- Intertwining multiplication by the torus coordinate gives semilinearity in both charts. -/
theorem map_smul_laurentModuleAt_of_map_T_one_smul (i : Fin 2) (p : R[T;T⁻¹]) (x : Γ(M, U(R))) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S N i
    f (p • x) = σ p • f x := by
  have hs (r : R[T;T⁻¹]) : f (r • x) = σ r • f x := by
    have := IsScalarTower.to₁₃₄ R S S[T;T⁻¹] Γ(N, U(S))
    refine f.map_smul_of_map_T_one_smul
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S)) ?_ r x
    intro y
    rw [mapAlgHom_T]
    exact ht y
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hs p
  · let := laurentModuleAt R M 1
    let := laurentModuleAt S N 1
    rw [laurentModuleAt_smul, laurentModuleAt_smul, torusCoordinateAlgEquiv_one,
      torusCoordinateAlgEquiv_one, ← mapRingHom_invert, ← laurentModuleAt_smul R M 0,
      ← laurentModuleAt_smul S N 0]
    exact hs _

include hf in
/-- A semilinear comparison in either Laurent coordinate exhibits base
change if its underlying comparison does so on the coefficient rings. -/
theorem isBaseChange_laurentModuleAt (i : Fin 2) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S N i
    letI := Module.compHom Γ(N, U(S)) σ
    letI := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(N, U(S))
    ∀ g : Γ(M, U(R)) →ₛₗ[σ] Γ(N, U(S)), (∀ x, g x = f x) →
      IsBaseChange S[T;T⁻¹] (g.toLinearMapOfCompHom fun _ _ ↦ rfl) := by
  intro g hg
  let := laurentModuleAt R M i
  let := laurentModuleAt S N i
  let := Module.compHom Γ(N, U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(N, U(S))
  have := isScalarTower_laurentModule R M i
  have := isScalarTower_laurentModule S N i
  have := IsScalarTower.to₁₃₄ R S S[T;T⁻¹] Γ(N, U(S))
  have := IsScalarTower.to₁₂₄ R R[T;T⁻¹] S[T;T⁻¹] Γ(N, U(S))
  refine IsBaseChange.of_restrictScalars (R := R) (R' := S)
    (TensorProduct.isBaseChange _ _ _).restrictScalars_of_isPushout ?_
  convert hf using 1
  ext x
  rw [LinearMap.restrictScalars_apply, LinearMap.coe_toLinearMapOfCompHom, hg]

end

section

variable (M) (i : Fin 2)

/-- Pullback of torus sections, semilinear in either Laurent coordinate. -/
def baseChangeTorusSectionsAt :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    Γ(M, U(R)) →ₛₗ[σ] Γ(B(M), U(S)) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  refine { (baseChangeTorusSections S M).toAddMonoidHom with map_smul' := ?_ }
  intro p x
  change baseChangeTorusSections S M (p • x) = σ p • baseChangeTorusSections S M x
  rw [laurentModuleAt_smul, laurentModuleAt_smul, baseChangeTorusSections_apply,
    baseChangeTorusSections_apply, map_smulₛₗ,
    baseChangeProjection_appLE_torusCoordinateAlgEquiv]

@[simp] theorem baseChangeTorusSectionsAt_apply (x : Γ(M, U(R))) :
    baseChangeTorusSectionsAt S M i x = baseChangeTorusSections S M x := by rfl

/-- Scalar extension acts coefficientwise on Laurent polynomials. -/
theorem baseChangeTorusSections_smul (p : R[T;T⁻¹]) (x : Γ(M, U(R))) :
    baseChangeTorusSections S M (p • x) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p • baseChangeTorusSections S M x := by
  exact (baseChangeTorusSectionsAt S M 0).map_smulₛₗ p x

/-- On quasicoherent modules, torus sections extend over the Laurent
polynomial rings in the chosen coordinate. -/
theorem isBaseChange_baseChangeTorusSectionsAt [M.IsQuasicoherent] :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    letI := Module.compHom Γ(B(M), U(S)) σ
    letI := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
    IsBaseChange S[T;T⁻¹] ((baseChangeTorusSectionsAt S M i).toLinearMapOfCompHom
      fun _ _ ↦ rfl) := by
  let := sectionsBaseModule R M U(R)
  let := sectionsBaseModule S B(M) U(S)
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  exact isBaseChange_laurentModuleAt S (isBaseChange_baseChangeTorusSections S M) i
    (baseChangeTorusSectionsAt S M i) (baseChangeTorusSectionsAt_apply S M i)

end

variable (q : Rˣ) [M.IsQuasicoherent]

local notation "q'" => Units.map (algebraMap R S : R →* S) q
local notation "ρ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "ρ'" => (rescaleEquiv q' : S[T;T⁻¹] →+* S[T;T⁻¹])

variable (f : Γ(M, U(R)) →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] Γ(N, U(R)))

local instance : RingHomCompTriple ρ σ (RingHom.comp σ ρ) := ⟨rfl⟩

local instance : RingHomCompTriple (algebraMap R[T;T⁻¹] S[T;T⁻¹]) ρ' (RingHom.comp σ ρ) := by
  constructor
  apply RingHom.ext
  intro p
  change rescaleEquiv q' (σ p) = σ (rescaleEquiv q p)
  ext n
  simp [rescaleEquiv_apply, LaurentPolynomial.coeff_rescale,
    AddMonoidAlgebra.coeff_mapRingHom, ← map_zpow]

/-- The pullback of a semilinear map on torus sections, with the
multiplier transported along the coefficient map. -/
def pullbackSemilinearTorusMap (f : Γ(M, U(R)) →ₛₗ[ρ] Γ(N, U(R))) :
    Γ(B(M), U(S)) →ₛₗ[ρ'] Γ(B(N), U(S)) := by
  let := Module.compHom Γ(B(M), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  exact (isBaseChange_baseChangeTorusSectionsAt S M 0).liftₛₗ ρ'
    ((baseChangeTorusSectionsAt S N 0).comp f)

@[simp] theorem pullbackSemilinearTorusMap_apply (x : Γ(M, U(R))) :
    pullbackSemilinearTorusMap S q f (baseChangeTorusSections S M x) =
      baseChangeTorusSections S N (f x) := by
  let := Module.compHom Γ(B(M), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  rw [← baseChangeTorusSectionsAt_apply S M 0, pullbackSemilinearTorusMap,
    ← LinearMap.coe_toLinearMapOfCompHom (baseChangeTorusSectionsAt S M 0) (fun _ _ ↦ rfl),
    IsBaseChange.liftₛₗ_apply, LinearMap.comp_apply, baseChangeTorusSectionsAt_apply]

/-- Agreement on pulled back sections characterizes the extended operator. -/
theorem eq_pullbackSemilinearTorusMap_iff (g : Γ(B(M), U(S)) →ₛₗ[ρ'] Γ(B(N), U(S))) :
    g = pullbackSemilinearTorusMap S q f ↔
      ∀ x, g (baseChangeTorusSections S M x) = baseChangeTorusSections S N (f x) := by
  let := Module.compHom Γ(B(M), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  rw [pullbackSemilinearTorusMap, IsBaseChange.eq_liftₛₗ_iff]
  simp only [LinearMap.coe_toLinearMapOfCompHom, LinearMap.comp_apply,
    baseChangeTorusSectionsAt_apply]

/-- In particular, a difference operator invertible on torus sections
remains invertible after arbitrary coefficient change. -/
theorem bijective_pullbackSemilinearTorusMap [N.IsQuasicoherent] (hf : Function.Bijective f) :
    Function.Bijective (pullbackSemilinearTorusMap S q f) := by
  let := Module.compHom Γ(B(M), U(S)) σ
  let := Module.compHom Γ(B(N), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(N), U(S))
  refine IsBaseChange.bijective_of_bijective
    (isBaseChange_baseChangeTorusSectionsAt S M 0)
    (isBaseChange_baseChangeTorusSectionsAt S N 0)
    («ρ» := ρ) (rescaleEquiv q).surjective («τ» := ρ') (rescaleEquiv q').bijective
    (fun p ↦ RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R[T;T⁻¹] S[T;T⁻¹])
      (σ₂₃ := ρ') (σ₁₃ := RingHom.comp σ ρ) (x := p))
    hf ?_
  intro x
  simp only [LinearMap.coe_toLinearMapOfCompHom, baseChangeTorusSectionsAt_apply,
    pullbackSemilinearTorusMap_apply]

end TauCeti.AlgebraicGeometry.projectiveLine
