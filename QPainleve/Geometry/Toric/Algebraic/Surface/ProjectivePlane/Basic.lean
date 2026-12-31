/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.SymmetricAlgebra
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Point.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.ProjectiveSpace
public import QPainleve.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Ray

import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional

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

namespace TauCeti.Toric.Fan

/-- A two-ray cone of the plane fan is one of its three maximal cones. -/
theorem exists_eq_projectiveSpaceMaximalCone_of_card_toricRay_eq_two {N V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (d : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (σ : (projectiveSpace d hi).cones)
    (hσ : Nat.card (ToricRay σ.val) = 2) :
    ∃ k : Option (Fin 2), σ = projectiveSpaceMaximalCone d hi k := by
  have hdim : finrank ℤ N = 2 := (finrank_eq_card_basis d).trans (Fintype.card_fin 2)
  obtain ⟨k, hk⟩ := exists_le_projectiveSpaceCone_compl d hi σ.property
  exact ⟨k, (projectiveSpace d hi).eq_of_le_fullCone (isRegular_projectiveSpace d hi) hdim hσ hk⟩

/-- A complete regular rank-two fan with the plane ray generators is the
projective-space fan in that lattice frame. -/
theorem eq_projectiveSpace_of_plane_ray_generators {N V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
    (b : Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hrays : Set.range (Fan.Ray.primitiveGenerator (Phi := Φ)) = {b 0, b 1, -b 0 - b 1}) :
    Φ = projectiveSpace b Φ.lattice :=
  eq_of_range_primitiveGenerator_eq b hΦ (isRegular_projectiveSpace b Φ.lattice) hc
    (isComplete_projectiveSpace b Φ.lattice)
    (hrays.trans (range_primitiveGenerator_projectivePlane b Φ.lattice).symm)

end TauCeti.Toric.Fan
