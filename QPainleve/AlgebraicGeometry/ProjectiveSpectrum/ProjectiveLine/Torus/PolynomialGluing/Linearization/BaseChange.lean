/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Rescale.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift.BaseChange
import QPainleve.Algebra.Module.Equiv.Basic

/-!
# Base change of connections on glued bundles

The target comparison only needs to be defined on torus sections.
Test horizontality on the original Laurent modules.
For the canonical comparisons of glued bundles this
reduces to a square with the two coefficient extension maps.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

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
local notation "τ" => Iso.hom (qShift S qS)
local notation "sq" => CommSq.mk (baseChangeProjection_comp_qShift R S q)
local notation "δ" => pullbackCompIsoOfCommSq sq
local notation "bc" => Scheme.Hom.pullbackSectionsHom π aff(R) aff(S) hπ
local notation "bce" => Scheme.Hom.pullbackSectionsLinearEquiv π aff(R) aff(S) hπ

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M N : Type u} [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] [AddCommGroup N] [Module R N] [Module R[T;T⁻¹] N]
    [IsScalarTower R R[T;T⁻¹] N] (L : PolynomialLattices R M) (K : PolynomialLattices R N)
    (F : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N)
    {M' N' : Type u} [AddCommGroup M'] [Module S[T;T⁻¹] M']
    [AddCommGroup N'] [Module S[T;T⁻¹] N']
    (L' : PolynomialLattices S M') (K' : PolynomialLattices S N')
    (G : M' →ₛₗ[(rescaleEquiv (Units.map (algebraMap R S : R →* S) q)).toRingEquiv.toRingHom] N')

local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)
local notation "shift(" φ ")" => NatTrans.app (Iso.hom δ) E(L) ≫
  CategoryTheory.Functor.map (pullback τ) φ

/-- For maps out of the pulled-back gluings, the square of linearizations
is detected on the original Laurent modules. -/
theorem comp_pullbackSectionsHom_gluedLinearization_eq_iff
    (φ : B(E(L)) ⟶ E(L'))
    (v : Γ(B(E(K)), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(E(K'), U(S))) :
    v.comp (bc (L.gluedLinearization K F)) =
      (L'.gluedLinearization K' G).comp ((shift(φ)).appₗ U(S)) ↔
      ∀ x, K'.gluedLaurentEquiv (v (K.pullbackLaurent S (F x))) =
        G (L'.gluedLaurentEquiv (φ.app U(S) (L.pullbackLaurent S x))) := by
  rw [comp_pullbackSectionsHom_qShift_eq_iff, L.gluedLaurentEquiv.surjective.forall]
  refine forall_congr' fun z ↦ ?_
  rw [K.pullbackLaurent_apply S, L.pullbackLaurent_apply S, LinearEquiv.symm_apply_apply,
    ← LinearEquiv.eq_symm_apply, gluedLinearization_qShiftTorusSections,
    gluedLinearization_qShiftTorusSections]

/-- Pulling back the inverse linearization gives the corresponding
horizontal square for the connections. -/
theorem comp_pullbackSectionsLinearEquiv_gluedConnection_eq_iff
    (hF : Function.Bijective F) (hG : Function.Bijective G)
    (φ : B(E(L)) ⟶ E(L'))
    (v : Γ(B(E(K)), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(E(K'), U(S))) :
    ((shift(φ)).appₗ U(S)).comp (bce (L.gluedConnection K F hF)).toLinearMap =
      (L'.gluedConnection K' G hG).toLinearMap.comp v ↔
      ∀ x, K'.gluedLaurentEquiv (v (K.pullbackLaurent S (F x))) =
        G (L'.gluedLaurentEquiv (φ.app U(S) (L.pullbackLaurent S x))) := by
  rw [LinearEquiv.comp_toLinearMap_eq_toLinearMap_comp_iff,
    Scheme.Hom.pullbackSectionsLinearEquiv_symm, Scheme.Hom.pullbackSectionsLinearEquiv_toLinearMap,
    gluedConnection_symm_toLinearMap, gluedConnection_symm_toLinearMap,
    comp_pullbackSectionsHom_gluedLinearization_eq_iff]

/-- With the actions of two comparisons on original sections prescribed, horizontality
is exactly the intertwining identity for those two functions. The target parameter
can be given by a different expression, as happens along towers of extensions. -/
theorem comp_pullbackSectionsLinearEquiv_gluedConnection_iff_intertwines
    {r : Sˣ} (hr : Units.map (algebraMap R S : R →* S) q = r)
    (H : M' →ₛₗ[(rescaleEquiv r).toRingEquiv.toRingHom] N')
    (hF : Function.Bijective F) (hH : Function.Bijective H)
    (φ : B(E(L)) ⟶ E(L'))
    (v : Γ(B(E(K)), U(S)) →ₗ[Γ(projectiveLine S, U(S))] Γ(E(K'), U(S)))
    {f : M → M'} {g : N → N'}
    (hf : ∀ x, φ.app U(S) (L.pullbackLaurent S x) = L'.gluedLaurentEquiv.symm (f x))
    (hg : ∀ x, v (K.pullbackLaurent S x) = K'.gluedLaurentEquiv.symm (g x)) :
    let w : CommSq π (qShift S r).hom (qShift R q).hom π :=
      ⟨by rw [← hr]; exact baseChangeProjection_comp_qShift R S q⟩
    let a := (pullbackCompIsoOfCommSq w).hom.app E(L) ≫ (pullback (qShift S r).hom).map φ
    (a.appₗ U(S)).comp (bce (L.gluedConnection K F hF)).toLinearMap =
      (L'.gluedConnection K' H hH).toLinearMap.comp v ↔ ∀ x, g (F x) = H (f x) := by
  subst r
  exact (comp_pullbackSectionsLinearEquiv_gluedConnection_eq_iff S q L K F L' K' H hF hH φ v).trans
    (by simp only [hf, hg, LinearEquiv.apply_symm_apply])

variable [Module R M'] [Module S M'] [IsScalarTower R S M'] [IsScalarTower S S[T;T⁻¹] M']
    [Module R N'] [Module S N'] [IsScalarTower R S N'] [IsScalarTower S S[T;T⁻¹] N']
    {u : M →ₗ[R] M'} (hu : IsBaseChange S u)
    (htu : ∀ x, u ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • u x)
    {v : N →ₗ[R] N'} (hv : IsBaseChange S v)
    (htv : ∀ x, v ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • v x)
    (hL : ∀ i, (Submodule.span S (u '' (L.chart i : Set M)) : Set M') = L'.chart i)
    (hK : ∀ i, (Submodule.span S (v '' (K.chart i : Set N)) : Set N') = K'.chart i)

local notation "φ" => Iso.hom (pullbackIso S L hu htu L' hL)
local notation "ψ" => Iso.hom (pullbackIso S K hv htv K' hK)

/-- The coefficient extension of the operator is the unique operator whose
linearization is intertwined by the canonical comparisons of both gluings. -/
theorem pullbackIso_comp_gluedLinearization_iff :
    ((ψ).appₗ U(S)).comp (bc (L.gluedLinearization K F)) =
      (L'.gluedLinearization K' G).comp ((shift(φ)).appₗ U(S)) ↔
      G = hu.rescaleLift htu htv F := by
  rw [comp_pullbackSectionsHom_gluedLinearization_eq_iff, IsBaseChange.eq_rescaleLift_iff]
  simp only [Hom.appₗ_apply, gluedLaurentEquiv_pullbackIso_hom_app, pullbackLaurentEquiv_apply]

/-- For bijective operators the same characterization holds for the
connections, with the arrows reversed. -/
theorem pullbackIso_comp_gluedConnection_iff
    (hF : Function.Bijective F) (hG : Function.Bijective G) :
    ((shift(φ)).appₗ U(S)).comp (bce (L.gluedConnection K F hF)).toLinearMap =
      (L'.gluedConnection K' G hG).toLinearMap.comp ((ψ).appₗ U(S)) ↔
      G = hu.rescaleLift htu htv F := by
  rw [IsBaseChange.eq_rescaleLift_iff]
  refine comp_pullbackSectionsLinearEquiv_gluedConnection_iff_intertwines S q L K F L' K'
    rfl G hF hG φ ((ψ).appₗ U(S)) (f := u) (g := v)
    (L.pullbackIso_hom_app_pullbackLaurent S hu htu L' hL) ?_
  intro x
  rw [Hom.appₗ_apply, pullbackIso_hom_app_pullbackLaurent]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
