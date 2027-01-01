/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.BaseChange
public import QPainleve.RingTheory.LaurentSeries.Lattice.CoefficientMap
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Detecting base change of algebraized lattices

The two polynomial lattices after extension of coefficients are determined
by generation on the punctured discs. The maps of formal modules are
only required to be semilinear over the power series rings and to match
the map on torus sections.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial Submodule

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "B(" M ")" => Functor.obj (pullback (baseChangeProjection R S)) M

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    [Module.Projective Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))]
    (L : PolynomialLattices R Γ(M, U(R))) (K : PolynomialLattices S Γ(N, U(S)))
    {f : Γ(M, U(R)) →ₗ[R] Γ(N, U(S))} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

local notation "τ" => algebraMap R⟦X⟧ S⟦X⟧
local notation "bc" => PolynomialLattices.baseChange S L hf ht

/-- At each end, completing the polynomial lattice after changing
coefficients gives the power series span of the old formal lattice. -/
theorem toSubmodule_formalLatticeEquiv_baseChange (i : Fin 2)
    (g : torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i)
    (hg : ∀ x, torusExpansion S N i (f x) = g (torusExpansion R M i x)) :
    (formalLatticeEquiv S N bc i).toSubmodule =
      span S⟦X⟧ (g '' (formalLatticeEquiv R M L i).toSubmodule) := by
  let := laurentModuleAt S N i
  have := isScalarTower_laurentModule S N i
  let j := (torusExpansion S N i).restrictScalars S
  have hj : ⇑j = ⇑(torusExpansion S N i) := rfl
  rw [toSubmodule_formalLatticeEquiv, toSubmodule_formalLatticeEquiv,
    PolynomialLattices.coe_baseChange_chart, ← hj, span_image_span, span_image_span,
    Set.image_image, Set.image_image]
  simp only [hj, hg]

/-- Algebraization commutes with the given coefficient comparison
exactly when the old lattices generate the prescribed formal lattices. -/
theorem baseChange_eq_iff_forall_span_image_formalLatticeEquiv
    (g : ∀ i, torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i)
    (hg : ∀ i x, torusExpansion S N i (f x) = g i (torusExpansion R M i x)) :
    L.baseChange S hf ht = K ↔ ∀ i : Fin 2,
      span S⟦X⟧ ((fun x ↦ g i x) '' (formalLatticeEquiv R M L i).toSubmodule) =
      (formalLatticeEquiv S N K i).toSubmodule := by
  rw [← (formalLatticeEquiv S N).injective.eq_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← toSubmodule_formalLatticeEquiv_baseChange S L hf ht i (g i) (hg i)]
  exact TauCeti.ProjectiveLattice.toSubmodule_inj.symm

variable [M.IsQuasicoherent]
    [Module.Finite Γ(projectiveLine S, U(S))
      Γ((pullback (baseChangeProjection R S)).obj M, U(S))]
    [Module.Projective Γ(projectiveLine S, U(S))
      Γ((pullback (baseChangeProjection R S)).obj M, U(S))]

local notation "V(" L ")" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle L)
local notation "F(" i ")" => formalLatticeEquiv R M L i

/-- The pullback identification on sections extends to an isomorphism
of glued bundles precisely when, on both discs, the comparison of
punctured modules identifies the target lattice with the tensor product
of the source lattice. This also detects the absence of new relations. -/
theorem existsUnique_iso_pullbackLaurent_iff_forall_existsUnique_equiv
    (J : PolynomialLattices S Γ(B(M), U(S))) :
    (∃! φ : B(V(L)) ≅ V(J), ∀ x,
      J.gluedLaurentEquiv (φ.hom.app U(S) (L.pullbackLaurent S x)) =
        baseChangeTorusSections S M x) ↔
      ∀ i, ∃! e : S⟦X⟧ ⊗[R⟦X⟧] (F(i)).toSubmodule ≃ₗ[S⟦X⟧]
        (formalLatticeEquiv S B(M) J i).toSubmodule,
          ∀ x, (e x : torusExpansionModule S B(M) i) =
            (baseChangeTorusExpansion S M i).liftLaurentCoefficients (F(i)).toSubmodule x := by
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  have hf := isBaseChange_baseChangeTorusSections S M
  have ht (x : Γ(M, U(R))) :
      baseChangeTorusSections S M ((T 1 : R[T;T⁻¹]) • x) =
        (T 1 : S[T;T⁻¹]) • baseChangeTorusSections S M x := by
    rw [baseChangeTorusSections_smul, mapRingHom_T]
  let g (i : Fin 2) := (baseChangeTorusExpansion S M i).restrictLaurentCoefficients
  have hg (i x) : torusExpansion S B(M) i (baseChangeTorusSections S M x) =
      g i (torusExpansion R M i x) := by
    rw [show ⇑(g i) = ⇑(baseChangeTorusExpansion S M i) from
      LinearMap.coe_restrictLaurentCoefficients _, baseChangeTorusExpansion_torusExpansion]
  refine ((L.existsUnique_iso_pullbackLaurent_iff_baseChange_eq S hf ht J).trans
    (baseChange_eq_iff_forall_span_image_formalLatticeEquiv S L J hf ht g hg)).trans ?_
  refine forall_congr' fun i ↦ ?_
  rw [(F(i)).existsUnique_equiv_liftLaurentCoefficients_iff
    (isBaseChange_baseChangeTorusExpansion S M i)]
  simp only [g, LinearMap.coe_restrictLaurentCoefficients,
    TauCeti.ProjectiveLattice.coe_toSubmodule]

end TauCeti.AlgebraicGeometry.projectiveLine
