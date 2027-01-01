/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Pullback
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-! # Pullback of semilinear operators and their expansions -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "B(" M ")" => Functor.obj (pullback (baseChangeProjection R S)) M
local notation "σ" => AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S)

local notation "τ" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero AlgebraMonoidAlgebra
open TauCeti.LaurentSeries

variable (q : Rˣ) {M N : (projectiveLine R).Modules}

local notation "q'" => Units.map (algebraMap R S : R →* S) q
local notation "ρ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "ρ'" => (rescaleEquiv q' : S[T;T⁻¹] →+* S[T;T⁻¹])

section

variable [M.IsQuasicoherent]
    (f : Γ(M, U(R)) →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] Γ(N, U(R)))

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
  constructor
  · rintro rfl x
    exact pullbackSemilinearTorusMap_apply S q f x
  · intro h
    let := Module.compHom Γ(B(M), U(S)) σ
    have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
    apply LinearMap.ext_on_range (isBaseChange_baseChangeTorusSectionsAt S M 0).span_range_eq_top
    intro x
    rw [LinearMap.coe_toLinearMapOfCompHom, baseChangeTorusSectionsAt_apply,
      pullbackSemilinearTorusMap_apply, h]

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

variable (i : Fin 2)

/-- Pullback intertwines the expansions of the two operators. At the
second chart both rescalings use the inverse multiplier. -/
@[simp↓] theorem semilinearTorusExpansion_pullbackSemilinearTorusMap
    (x : torusExpansionModule R M i) :
    semilinearTorusExpansion S q' i (pullbackSemilinearTorusMap S q f)
      (baseChangeTorusExpansion S M i x) =
        baseChangeTorusExpansion S N i (semilinearTorusExpansion R q i f x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  let := laurentModuleAt S B(M) i
  let := laurentModuleAt S B(N) i
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [baseChangeTorusExpansion_tmul, semilinearTorusExpansion_tmul,
      semilinearTorusExpansion_tmul, baseChangeTorusExpansion_tmul,
      pullbackSemilinearTorusMap_apply, LaurentSeries.mapRingHom_rescale]
    simp only [RingHom.toMonoidHom_eq_coe, apply_ite (Units.map (algebraMap R S : R →* S)),
      map_inv]

local notation "F" => semilinearTorusExpansion R q i f
local notation "G" => semilinearTorusExpansion S q' i (pullbackSemilinearTorusMap S q f)
local notation "z(" A ")" => (unitX : A⸨X⸩ˣ)
local notation "E(" M ")" => baseChangeTorusExpansion S M i

/-- On any family of generators the weighted image of the extended
lattice is the span of the original weighted images after pullback.
No invertibility of the semilinear operator is required. -/
theorem image_unitX_zpow_smul_pullbackSemilinearTorusMap_span
    (n : ℤ) (s : Set (torusExpansionModule R M i)) :
    (fun x ↦ z(S) ^ n • G x) ''
        (Submodule.span S⟦X⟧ (E(M) '' s) : Set _) =
      (Submodule.span S⟦X⟧ (E(N) '' ((fun x ↦ z(R) ^ n • F x) '' s)) : Set _) := by
  let g := z(S) ^ n • G
  have hg (x) : g (E(M) x) = E(N) (z(R) ^ n • F x) := by
    rw [show g = z(S) ^ n • G from rfl, LinearMap.smul_apply,
      semilinearTorusExpansion_pullbackSemilinearTorusMap, Units.smul_def, Units.smul_def,
      map_smulₛₗ]
    have he : τ ↑(z(R) ^ n) = ↑(z(S) ^ n) := by
      change ((Units.map (τ : R⸨X⸩ →* S⸨X⸩) (z(R) ^ n)) : S⸨X⸩) = _
      rw [map_zpow, map_mapRingHom_unitX]
    rw [he]
  change g '' _ = _
  rw [image_span_powerSeries (if i = 0 then q' else q'⁻¹), Set.image_image, Set.image_image]
  simp only [hg]

variable (n : ℤ)

/-- A bound on the order at either end survives any change of coefficients. -/
theorem mapsTo_formalChart_pullbackSemilinearTorusMap
    (h : Set.MapsTo (fun x ↦ z(R) ^ n • F x) (formalChart R M i) (formalChart R N i)) :
    Set.MapsTo (fun x ↦ z(S) ^ n • G x) (formalChart S B(M) i) (formalChart S B(N) i) := by
  rw [Set.mapsTo_iff_image_subset, formalChart_pullback_eq_span,
    image_unitX_zpow_smul_pullbackSemilinearTorusMap_span, SetLike.coe_subset_coe,
    Submodule.span_le]
  exact (Set.image_mono h.image_subset).trans
    (mapsTo_baseChangeTorusExpansion_formalChart S N i).image_subset

/-- Equality of the weighted image with the entire target lattice is
also preserved, even without any hypothesis on the kernel. -/
theorem image_formalChart_pullbackSemilinearTorusMap_eq [N.IsQuasicoherent]
    (h : (fun x ↦ z(R) ^ n • F x) '' (formalChart R M i : Set _) = (formalChart R N i : Set _)) :
    (fun x ↦ z(S) ^ n • G x) '' (formalChart S B(M) i : Set _) =
      (formalChart S B(N) i : Set _) := by
  rw [formalChart_pullback_eq_span, image_unitX_zpow_smul_pullbackSemilinearTorusMap_span,
    h, formalChart_pullback_eq_span]

end

end TauCeti.AlgebraicGeometry.projectiveLine
