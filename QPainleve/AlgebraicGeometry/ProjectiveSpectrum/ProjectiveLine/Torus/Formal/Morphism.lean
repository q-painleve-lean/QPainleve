/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization.Basic
import QPainleve.LinearAlgebra.Span.Preimage
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Maps between algebraizations of formal lattices

The identifications on the torus are part of the comparisons. Thus the
two bundles may have unrelated presentations before algebraization.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

section

variable {M : (projectiveLine R).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    (L : PolynomialLattices R Γ(M, U(R)))

private theorem preimage_formalLatticeEquiv (i : Fin 2) :
    torusExpansion R M i ⁻¹' ((formalLatticeEquiv R M L i).toSubmodule : Set _) = L.chart i := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, ProjectiveLattice.mem_toSubmodule,
    torusExpansion_mem_formalLatticeEquiv_iff]

end

section

variable {R} (S : Type u) [CommRing S]
    {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    [Module.Projective Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    (L : PolynomialLattices R Γ(M, U(R))) (K : PolynomialLattices S Γ(N, U(S)))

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
  rw [preimage_formalLatticeEquiv] at h
  exact h

end

variable {M N : (projectiveLine R).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    (L : PolynomialLattices R Γ(M, U(R))) (K : PolynomialLattices R Γ(N, U(R)))

local notation "E(" L ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle L)
local notation "e(" L ")" => PolynomialLattices.gluedSectionsEquiv R L

/-- Even at just one end, a test on the polynomial sections detects
preservation of the entire formal lattice. -/
theorem mapsTo_formalLatticeEquiv_iff (i : Fin 2)
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    Set.MapsTo (torusExpansionMap R i f) (formalLatticeEquiv R M L i)
      (formalLatticeEquiv R N K i) ↔ Set.MapsTo f (L.chart i) (K.chart i) := by
  exact (mapsTo_chart_iff_mapsTo_formalLatticeEquiv R L K i (u := f)
    (g := (torusExpansionMap R i f).restrictScalars R⟦X⟧)
    (fun x ↦ (torusExpansionMap_torusExpansion R i f x).symm)).symm

/-- An equivalence identifies the formal lattices at an end precisely
when it identifies the polynomial sections there. -/
theorem forall_mem_formalLatticeEquiv_iff (i : Fin 2)
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∀ x, x ∈ formalLatticeEquiv R M L i ↔
      torusExpansionMap R i f.toLinearMap x ∈ formalLatticeEquiv R N K i) ↔
      ∀ x, x ∈ L.chart i ↔ f x ∈ K.chart i := by
  let g := LinearEquiv.ofBijective _ (bijective_torusExpansionMap R i f)
  have h := QPainleve.bijOn_preimage_iff_of_commutes (a := f.toEquiv)
    (b := g.restrictScalars R⟦X⟧) (f := torusExpansion R M i) (g := torusExpansion R N i)
    (L := (formalLatticeEquiv R M L i).toSubmodule)
    (K := (formalLatticeEquiv R N K i).toSubmodule)
    (by rw [preimage_formalLatticeEquiv]; exact (toSubmodule_formalLatticeEquiv R M L i).symm)
    (by rw [preimage_formalLatticeEquiv]; exact (toSubmodule_formalLatticeEquiv R N K i).symm)
    (fun x ↦ (torusExpansionMap_torusExpansion R i f.toLinearMap x).symm)
  erw [preimage_formalLatticeEquiv, preimage_formalLatticeEquiv,
    ← f.toEquiv.image_eq_iff_bijOn,
    ← (g.restrictScalars R⟦X⟧).toEquiv.image_eq_iff_bijOn,
    ← Equiv.eq_preimage_iff_image_eq, ← Equiv.eq_preimage_iff_image_eq,
    Set.ext_iff, Set.ext_iff] at h
  exact h.symm

/-- A morphism with prescribed restriction to the common open exists
uniquely if and only if the two expansions preserve the given lattices. -/
theorem existsUnique_app_gluedSectionsEquiv_iff
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∃! φ : E(L) ⟶ E(K), ∀ x, e(K) (φ.app U(R) x) = f (e(L) x)) ↔
      ∀ i, Set.MapsTo (torusExpansionMap R i f) (formalLatticeEquiv R M L i)
        (formalLatticeEquiv R N K i) := by
  obtain ⟨J, rfl⟩ := (formalLatticeEquiv R M).symm.surjective L
  obtain ⟨K', rfl⟩ := (formalLatticeEquiv R N).symm.surjective K
  let L := (formalLatticeEquiv R M).symm J
  have := L.bundle.property.2
  have h := existsUnique_app_formalLatticeEquiv_symm_iff R K'
    (f.comp (e(L)).toLinearMap)
  simp only [L, torusExpansionMap_comp, LinearMap.restrictScalars_comp, Submodule.map_comp,
    Equiv.apply_symm_apply, map_formalChart_gluedSectionsEquiv,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PolynomialLattices.gluedSectionsEquiv_apply, Submodule.map_le_iff_le_comap] at h ⊢
  exact h

/-- An identification on the torus extends uniquely to the glued bundles
exactly when the images of both formal lattices are the prescribed ones. -/
theorem existsUnique_iso_gluedSectionsEquiv_iff
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∃! φ : E(L) ≅ E(K), ∀ x, e(K) (φ.hom.app U(R) x) = f (e(L) x)) ↔
      ∀ i x, x ∈ formalLatticeEquiv R M L i ↔
        torusExpansionMap R i f.toLinearMap x ∈ formalLatticeEquiv R N K i := by
  obtain ⟨J, rfl⟩ := (formalLatticeEquiv R M).symm.surjective L
  obtain ⟨K', rfl⟩ := (formalLatticeEquiv R N).symm.surjective K
  let L := (formalLatticeEquiv R M).symm J
  have := L.bundle.property.2
  have h := existsUnique_iso_formalLatticeEquiv_symm_iff R K'
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R L.bundle.property)
    ((e(L)).trans f)
  simp only [L, LinearEquiv.coe_trans, torusExpansionMap_comp, LinearMap.restrictScalars_comp,
    Submodule.map_comp, Equiv.apply_symm_apply, map_formalChart_gluedSectionsEquiv,
    LinearEquiv.trans_apply,
    PolynomialLattices.gluedSectionsEquiv_apply] at h ⊢
  rw [h]
  refine forall_congr' fun i ↦ ?_
  let g := LinearEquiv.ofBijective _ (bijective_torusExpansionMap R i f)
  exact (Submodule.map_equiv_eq_iff (e := g.restrictScalars R⟦X⟧)).trans
    (forall_congr' fun _ ↦ Iff.comm)

end TauCeti.AlgebraicGeometry.projectiveLine
