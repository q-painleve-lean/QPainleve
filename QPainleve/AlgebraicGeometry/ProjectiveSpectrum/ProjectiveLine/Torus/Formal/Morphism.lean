/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization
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
  change (formalLatticeEquiv R M L i).toSubmodule ≤
    (formalLatticeEquiv R N K i).toSubmodule.comap
      ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ↔ _
  rw [toSubmodule_formalLatticeEquiv, span_le]
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, torusExpansionMap_torusExpansion,
    ProjectiveLattice.mem_toSubmodule, ← mem_formalLatticeEquiv_symm_chart,
    Equiv.symm_apply_apply]
  rfl

/-- An equivalence identifies the formal lattices at an end precisely
when it identifies the polynomial sections there. -/
theorem forall_mem_formalLatticeEquiv_iff (i : Fin 2)
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∀ x, x ∈ formalLatticeEquiv R M L i ↔
      torusExpansionMap R i f.toLinearMap x ∈ formalLatticeEquiv R N K i) ↔
      ∀ x, x ∈ L.chart i ↔ f x ∈ K.chart i := by
  constructor
  · intro h x
    simpa only [torusExpansionMap_torusExpansion, LinearEquiv.coe_toLinearMap,
      ← mem_formalLatticeEquiv_symm_chart, Equiv.symm_apply_apply] using h (torusExpansion R M i x)
  · intro h x
    refine ⟨fun hx ↦ (mapsTo_formalLatticeEquiv_iff R L K i f.toLinearMap).mpr
      (fun y hy ↦ (h y).mp hy) hx, fun hx ↦ ?_⟩
    have hr : Set.MapsTo f.symm (K.chart i) (L.chart i) :=
      fun y hy ↦ (h _).mpr (by simpa using hy)
    have he := (mapsTo_formalLatticeEquiv_iff R K L i f.symm.toLinearMap).mpr hr hx
    rw [← LinearMap.comp_apply, ← torusExpansionMap_comp, LinearEquiv.symm_comp,
      torusExpansionMap_id, LinearMap.id_apply] at he
    exact he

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
