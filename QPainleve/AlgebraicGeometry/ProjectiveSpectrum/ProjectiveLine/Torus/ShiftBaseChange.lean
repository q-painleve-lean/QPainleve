/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.SectionMap
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.LaurentBaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift
import TauCeti.Logic.Equiv.Basic

/-!
# Scalar extension of the shift on the open torus

The pullback comparison around the equivariance square exchanges the
two ways of pulling back a section. A square with the pulled-back
linearization can therefore be tested on the original Laurent sections.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (q : Rˣ)

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "aff(" A ")" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord A 0) (isAffineOpen_basicOpen_coord A 1)
local notation "π" => baseChangeProjection R S
local notation "hπ" => Eq.ge (baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S)
local notation "B(" M ")" => Functor.obj (pullback π) M
local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "σ" => Iso.hom (qShift R q)
local notation "τ" => Iso.hom (qShift S qS)
local notation "sq" => CommSq.mk (baseChangeProjection_comp_qShift R S q)
local notation "δ" => pullbackCompIsoOfCommSq sq
local notation "bc" => Scheme.Hom.pullbackSectionsHom π aff(R) aff(S) hπ
local notation "bce" => Scheme.Hom.pullbackSectionsLinearEquiv π aff(R) aff(S) hπ

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (M : (projectiveLine R).Modules)

/-- The standard pullback comparison exchanges the two orders of shifting
and extending coefficients, on each Laurent section. -/
@[simp↓] theorem pullbackCompIsoOfCommSq_hom_app_baseChangeTorusSections_qShiftTorusSections
    (x : Γ(M, U(R))) :
    ((δ).hom.app M).app U(S)
        (baseChangeTorusSections S _ (qShiftTorusSections R q M x)) =
      qShiftTorusSections S qS B(M) (baseChangeTorusSections S M x) := by
  rw [baseChangeTorusSections_apply, qShiftTorusSections_apply,
    qShiftTorusSections_apply, baseChangeTorusSections_apply]
  exact pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M _ _ _ _ _ _ _ _ x

@[simp↓] theorem pullbackCompIsoOfCommSq_inv_app_qShiftTorusSections_baseChangeTorusSections
    (x : Γ(M, U(R))) :
    ((δ).inv.app M).app U(S)
        (qShiftTorusSections S qS B(M) (baseChangeTorusSections S M x)) =
      baseChangeTorusSections S _ (qShiftTorusSections R q M x) := by
  rw [← pullbackCompIsoOfCommSq_hom_app_baseChangeTorusSections_qShiftTorusSections]
  exact ((δ).app M).modules_hom_inv_id_app_apply U(S) _

variable {M} {N : (projectiveLine R).Modules} [M.IsQuasicoherent]

@[simp] theorem pullbackSectionsHom_baseChangeTorusSections
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bc f (baseChangeTorusSections S M x) = baseChangeTorusSections S N (f x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsHom_apply,
    baseChangeTorusSections_apply]

@[simp] theorem pullbackSectionsLinearEquiv_baseChangeTorusSections [N.IsQuasicoherent]
    (e : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bce e (baseChangeTorusSections S M x) = baseChangeTorusSections S N (e x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsLinearEquiv_apply,
    baseChangeTorusSections_apply]

variable {M' N' : (projectiveLine S).Modules}

local notation "shift(" φ ")" => NatTrans.app (Iso.hom δ) M ≫
  CategoryTheory.Functor.map (pullback τ) φ

/-- A square with the pulled-back linearization commutes exactly when the
underlying operators agree on sections coming from the original base.
The two vertical arrows need not be isomorphisms. -/
theorem comp_pullbackSectionsHom_qShift_eq_iff
    (a : Γ((pullback σ).obj M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    (b : Γ((pullback τ).obj M', U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(N', U(S)))
    (φ : B(M) ⟶ M') (v : Γ(B(N), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(N', U(S))) :
    v.comp (bc a) = b.comp ((shift(φ)).appₗ U(S)) ↔
      ∀ x, v (baseChangeTorusSections S N (a (qShiftTorusSections R q M x))) =
        b (qShiftTorusSections S qS M' (φ.app U(S) (baseChangeTorusSections S M x))) := by
  have ext {a b : Γ(B((pullback σ).obj M), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(N', U(S))} :
      a = b ↔ ∀ z, a (baseChangeTorusSections S _ z) = b (baseChangeTorusSections S _ z) := by
    refine ⟨fun h z ↦ DFunLike.congr_fun h _, fun h ↦ ?_⟩
    apply LinearMap.ext_on_range ((π).span_range_pullbackSectionsLE _ aff(R) aff(S) hπ)
    simpa only [baseChangeTorusSections_apply] using h
  rw [ext, (bijective_qShiftTorusSections R q M).surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pullbackSectionsHom_baseChangeTorusSections,
    Hom.appₗ_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    pullbackCompIsoOfCommSq_hom_app_baseChangeTorusSections_qShiftTorusSections,
    qShiftTorusSections_naturality S qS φ]

/-- For connections, invert the two horizontal isomorphisms to test the
same square on the associated difference operators. -/
theorem comp_pullbackSectionsLinearEquiv_qShift_eq_iff [N.IsQuasicoherent]
    (a : Γ(N, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ((pullback σ).obj M, U(R)))
    (b : Γ(N', U(S)) ≃ₗ[Γ(projectiveLine S, U(S))] Γ((pullback τ).obj M', U(S)))
    (φ : B(M) ⟶ M') (v : Γ(B(N), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(N', U(S))) :
    ((shift(φ)).appₗ U(S)).comp (bce a).toLinearMap = b.toLinearMap.comp v ↔
      ∀ x, v (baseChangeTorusSections S N (a.symm (qShiftTorusSections R q M x))) =
        b.symm (qShiftTorusSections S qS M' (φ.app U(S) (baseChangeTorusSections S M x))) := by
  have h := comp_pullbackSectionsHom_qShift_eq_iff S q a.symm.toLinearMap b.symm.toLinearMap φ v
  simp only [LinearEquiv.coe_toLinearMap] at h
  rw [← h,
    ← Scheme.Hom.pullbackSectionsLinearEquiv_toLinearMap,
    ← Scheme.Hom.pullbackSectionsLinearEquiv_symm, ← LinearMap.coe_injective.eq_iff,
    ← LinearMap.coe_injective.eq_iff]
  exact eq_comm.trans ((Equiv.comp_eq_comp_iff_symm_comp_eq_comp_symm
    (bce a).toEquiv b.toEquiv v ((shift(φ)).appₗ U(S))).trans eq_comm)

end TauCeti.AlgebraicGeometry.projectiveLine
