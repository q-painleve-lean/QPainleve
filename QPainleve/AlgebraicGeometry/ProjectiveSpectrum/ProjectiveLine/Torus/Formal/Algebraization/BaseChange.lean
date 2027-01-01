/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.BaseChange
public import QPainleve.RingTheory.LaurentSeries.Lattice.CoefficientMap
import QPainleve.LinearAlgebra.Span.Preimage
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

omit [Algebra R S] [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))] in
/-- A comparison on sections preserves a chart precisely when a compatible
semilinear map preserves its formal lattice. No linearity on sections is needed. -/
theorem mapsTo_chart_iff_mapsTo_formalLatticeEquiv (i : Fin 2)
    {σ : R⟦X⟧ →+* S⟦X⟧}
    {u : Γ(M, U(R)) → Γ(N, U(S))}
    {g : torusExpansionModule R M i →ₛₗ[σ] torusExpansionModule S N i}
    (hg : ∀ x, torusExpansion S N i (u x) = g (torusExpansion R M i x)) :
    Set.MapsTo u (L.chart i) (K.chart i) ↔
      Set.MapsTo g (formalLatticeEquiv R M L i) (formalLatticeEquiv S N K i) := by
  have h := QPainleve.mapsTo_preimage_iff_of_commutes (a := u) (b := g)
    (g := torusExpansion S N i) (K := (formalLatticeEquiv S N K i).toSubmodule)
    (toSubmodule_formalLatticeEquiv R M L i).symm hg
  have he : torusExpansion S N i ⁻¹' ((formalLatticeEquiv S N K i).toSubmodule : Set _) =
      K.chart i := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, ProjectiveLattice.mem_toSubmodule,
      ← mem_formalLatticeEquiv_symm_chart, Equiv.symm_apply_apply]
  rw [he] at h
  exact h

local notation "V(" L ")" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle L)
local notation "F(" i ")" => formalLatticeEquiv R M L i

include ht in
/-- Extension from the pullback of a glued bundle can be tested on
the formal lattices at the two ends. -/
theorem existsUnique_app_pullbackLaurent_iff_forall_mapsTo_formalLatticeEquiv
    {σ : R⟦X⟧ →+* S⟦X⟧}
    (g : ∀ i, torusExpansionModule R M i →ₛₗ[σ] torusExpansionModule S N i)
    (hg : ∀ i x, torusExpansion S N i (f x) = g i (torusExpansion R M i x)) :
    (∃! φ : B(V(L)) ⟶ V(K), ∀ x,
      K.gluedLaurentEquiv (φ.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      ∀ i, Set.MapsTo (g i) (F(i)) (formalLatticeEquiv S N K i) := by
  refine (L.existsUnique_app_pullbackLaurent_iff S ht K).trans ?_
  exact forall_congr' fun i ↦
    mapsTo_chart_iff_mapsTo_formalLatticeEquiv S L K i (u := f) (g := g i) (hg i)

/-- At each end, completing the polynomial lattice after changing
coefficients gives the power series span of the old formal lattice. -/
theorem toSubmodule_formalLatticeEquiv_baseChange (i : Fin 2)
    (g : torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i)
    (hg : ∀ x, torusExpansion S N i (f x) = g (torusExpansion R M i x)) :
    (formalLatticeEquiv S N bc i).toSubmodule =
      span S⟦X⟧ (g '' formalLatticeEquiv R M L i) := by
  let := laurentModuleAt S N i
  have := isScalarTower_laurentModule S N i
  let j := (torusExpansion S N i).restrictScalars S
  have hj : ⇑j = ⇑(torusExpansion S N i) := rfl
  rw [← ProjectiveLattice.coe_toSubmodule, toSubmodule_formalLatticeEquiv,
    toSubmodule_formalLatticeEquiv, PolynomialLattices.coe_baseChange_chart, ← hj,
    span_image_span, span_image_span, Set.image_image, Set.image_image]
  simp only [hj, hg]

/-- Algebraization commutes with the given coefficient comparison
exactly when the old lattices generate the prescribed formal lattices. -/
theorem baseChange_eq_iff_forall_span_image_formalLatticeEquiv
    (g : ∀ i, torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i)
    (hg : ∀ i x, torusExpansion S N i (f x) = g i (torusExpansion R M i x)) :
    L.baseChange S hf ht = K ↔ ∀ i : Fin 2,
      span S⟦X⟧ (g i '' formalLatticeEquiv R M L i) =
      (formalLatticeEquiv S N K i).toSubmodule := by
  rw [← (formalLatticeEquiv S N).injective.eq_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← toSubmodule_formalLatticeEquiv_baseChange S L hf ht i (g i) (hg i)]
  exact TauCeti.ProjectiveLattice.toSubmodule_inj.symm

local notation "φ₀" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

include hf ht in
/-- The comparison extends to an isomorphism of glued bundles precisely
when, on both discs, it identifies the target lattice with the tensor
product of the source lattice. This also detects the absence of new relations. -/
theorem existsUnique_iso_pullbackLaurent_iff_forall_existsUnique_equiv
    (g : ∀ i, torusExpansionModule R M i →ₛₗ[φ₀] torusExpansionModule S N i)
    (hg : ∀ i x, torusExpansion S N i (f x) = g i (torusExpansion R M i x)) :
    (∃! φ : B(V(L)) ≅ V(K), ∀ x,
      K.gluedLaurentEquiv (φ.hom.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      ∀ i, ∃! e : S⟦X⟧ ⊗[R⟦X⟧] (F(i)).toSubmodule ≃ₗ[S⟦X⟧]
        (formalLatticeEquiv S N K i).toSubmodule,
          ∀ x, (e x : torusExpansionModule S N i) =
            (g i).liftLaurentCoefficients (F(i)).toSubmodule x := by
  let c (i : Fin 2) := (g i).restrictLaurentCoefficients
  have hc (i x) : torusExpansion S N i (f x) = c i (torusExpansion R M i x) := by
    rw [show ⇑(c i) = ⇑(g i) from LinearMap.coe_restrictLaurentCoefficients _, hg]
  refine ((L.existsUnique_iso_pullbackLaurent_iff_baseChange_eq S hf ht K).trans
    (baseChange_eq_iff_forall_span_image_formalLatticeEquiv S L K hf ht c hc)).trans ?_
  refine forall_congr' fun i ↦ ?_
  rw [(F(i)).existsUnique_equiv_liftLaurentCoefficients_iff
    (isBaseChange_torusExpansion_of_commutes S hf ht i (g i) (hg i))]
  simp only [c, LinearMap.coe_restrictLaurentCoefficients]

/-- For the actual pullback of a quasicoherent sheaf, only the original
torus module needs to be assumed finite projective. -/
theorem existsUnique_iso_baseChangeTorusSections_iff_forall_existsUnique_equiv
    [M.IsQuasicoherent] (J : PolynomialLattices S Γ(B(M), U(S))) :
    letI := (finite_projective_baseChangeTorusSections S M).1
    letI := (finite_projective_baseChangeTorusSections S M).2
    (∃! φ : B(V(L)) ≅ V(J), ∀ x,
      J.gluedLaurentEquiv (φ.hom.app U(S) (L.pullbackLaurent S x)) =
        baseChangeTorusSections S M x) ↔
      ∀ i, ∃! e : S⟦X⟧ ⊗[R⟦X⟧] (F(i)).toSubmodule ≃ₗ[S⟦X⟧]
        (formalLatticeEquiv S B(M) J i).toSubmodule,
          ∀ x, (e x : torusExpansionModule S B(M) i) =
            (baseChangeTorusExpansion S M i).liftLaurentCoefficients (F(i)).toSubmodule x := by
  obtain ⟨hfin, hproj⟩ := finite_projective_baseChangeTorusSections S M
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  have hf := isBaseChange_baseChangeTorusSections S M
  have ht (x : Γ(M, U(R))) :
      baseChangeTorusSections S M ((T 1 : R[T;T⁻¹]) • x) =
        (T 1 : S[T;T⁻¹]) • baseChangeTorusSections S M x := by
    rw [baseChangeTorusSections_smul, mapRingHom_T]
  exact existsUnique_iso_pullbackLaurent_iff_forall_existsUnique_equiv S L J hf ht
    (baseChangeTorusExpansion S M) fun i x ↦
      (baseChangeTorusExpansion_torusExpansion S M i x).symm

end TauCeti.AlgebraicGeometry.projectiveLine
