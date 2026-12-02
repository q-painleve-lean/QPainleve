/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.SymmetricAlgebra
public import QPainleve.Geometry.Toric.BaseChange.Point.Basic
public import QPainleve.Geometry.Toric.BaseChange.Point.Subdivision
public import QPainleve.Geometry.Toric.BaseChange.Point.Blowup.Basic
public import QPainleve.Geometry.Toric.BaseChange.ProjectiveSpace
public import QPainleve.Geometry.Toric.Fan.ProjectiveSpace.Ray

/-!
# The toric projective plane

The comparison `Fan.finiteFanSchemeToProjectiveSpace` identifies the maximal cone
charts of the projective-plane fan with the standard coordinate opens in polynomial
projective space.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Proj CategoryTheory Module PointedCone

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒫" => MvPolynomial.homogeneousSubmodule (Fin 3) R
local notation "P" => Proj 𝒫
local notation "𝒮" => SymmetricAlgebra.homogeneousSubmodule R (Option (Fin 2) → R)
local notation "coords" =>
  Basis.reindex (Pi.basisFun R (Option (Fin 2))) (Equiv.symm (finSuccEquiv 2))

variable (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)

/-- The projective-space fan of an integral plane realizes the polynomial projective plane.
The coordinate indexed by `none` in the fan is indexed by zero in the polynomial ring. -/
def projectivePlaneIso : (projectiveSpace b hi).finiteFanScheme R ≅ P :=
  asIso (finiteFanSchemeToProjectiveSpace R b hi) ≪≫ (coords).polynomialProjIso.symm

/-- The toric comparison with the polynomial projective plane is over the coefficient field. -/
@[reassoc (attr := simp)]
theorem projectivePlaneIso_hom_toSpecCoeff :
    (projectivePlaneIso R b hi).hom ≫ toSpecCoeff 𝒫 =
      (projectiveSpace b hi).finiteFanSchemeToSpec R := by
  rw [projectivePlaneIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    ← (coords).polynomialProjIso_hom_over, Category.assoc, Iso.inv_hom_id_assoc,
    ← SymmetricAlgebra.over_eq_projToSpec, CategoryTheory.comp_over, finiteFanScheme_over R]

/-- A basis comparison from the toric plane to the projective spectrum of
a symmetric algebra respects the structure morphisms over the coefficient field. -/
theorem projectivePlaneIso_trans_polynomialProjIso_hom_isOver
    {M : Type u} [AddCommGroup M] [Module R M] (c : Basis (Fin 3) R M) :
    ((projectivePlaneIso R b hi) ≪≫ c.polynomialProjIso).hom.IsOver (Spec (.of R)) := by
  refine ⟨?_⟩
  simp only [Iso.trans_hom, Category.assoc, SymmetricAlgebra.over_eq_projToSpec,
    Basis.polynomialProjIso_hom_over, projectivePlaneIso_hom_toSpecCoeff R,
    finiteFanScheme_over R]

/-- The standard chart of the polynomial projective plane pulls back to the corresponding
maximal cone chart. -/
@[simp]
theorem projectivePlaneIso_hom_preimage_basicOpen (j : Fin 3) :
    (projectivePlaneIso R b hi).hom ⁻¹ᵁ basicOpen 𝒫 (MvPolynomial.X j) =
      ((projectiveSpace b hi).affineChartι R
        (projectiveSpaceMaximalCone b hi (finSuccEquiv 2 j))).opensRange := by
  let k := finSuccEquiv 2 j
  let σ := projectiveSpaceMaximalCone b hi k
  have h : finiteFanSchemeToProjectiveSpace R b hi ''ᵁ
      ((projectiveSpace b hi).affineChartι R σ).opensRange =
      basicOpen 𝒮 (SymmetricAlgebra.ι R (Option (Fin 2) → R) (Pi.single k 1)) := by
    rw [← Scheme.Hom.opensRange_comp, ← opensRange_projectiveFanChartToProj R (b := b) (hi := hi) k]
    apply TopologicalSpace.Opens.ext
    simp only [Scheme.Hom.coe_opensRange,
      affineChartι_comp_finiteFanSchemeToProjectiveSpace R σ le_rfl]
  rw [← (coords).polynomialProjIso_hom_preimage_basicOpen_ι j, ← Scheme.Hom.comp_preimage]
  simp only [projectivePlaneIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
  rw [← h, Scheme.Hom.preimage_image_eq]

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {a : N →+ W} in
/-- The distinguished point of a maximal cone of the plane fan is the coordinate vertex
corresponding to the omitted ray. -/
theorem projectivePlaneIso_distinguishedSection_mem_basicOpen_iff (ha : IsIntegralLattice a)
    (j l : Fin 3)
    (x : Spec (.of R)) :
    (projectivePlaneIso R b ha).hom
        ((projectiveSpace b ha).distinguishedSection (R := R)
          (projectiveSpaceMaximalCone b ha (finSuccEquiv 2 j)) x) ∈
        basicOpen 𝒫 (MvPolynomial.X l) ↔ j = l := by
  let σ := projectiveSpaceMaximalCone b ha (finSuccEquiv 2 j)
  let τ := projectiveSpaceMaximalCone b ha (finSuccEquiv 2 l)
  have h : σ ≤ τ ↔ j = l := by
    rw [← Subtype.coe_le_coe, projectiveSpaceCone_le_iff b (ha.linearIndependent_basis b) (by simp)]
    simp only [Set.compl_subset_compl, Set.singleton_subset_iff, Set.mem_singleton_iff,
      (finSuccEquiv 2).injective.eq_iff, eq_comm]
  rw [← Scheme.Hom.mem_preimage, projectivePlaneIso_hom_preimage_basicOpen R]
  simpa only [Scheme.Hom.mem_opensRange, Set.mem_range] using
    ((projectiveSpace b ha).distinguishedSection_mem_range_affineChartι_iff (R := R) σ τ x).trans h

end TauCeti.Toric.Fan
