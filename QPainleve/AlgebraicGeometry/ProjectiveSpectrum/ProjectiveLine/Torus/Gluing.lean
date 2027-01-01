/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
public import QPainleve.AlgebraicGeometry.VectorBundle.Lattice

/-! # Gluing vector bundles from the two lattices on the torus -/

public noncomputable section

open CategoryTheory AlgebraicGeometry ModuleCat.LatticeFamily

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "T" => D(0) ⊓ D(1)

/-- The category of two finite projective lattices spanning a common module
over the torus. The coefficient maps are restriction from the two charts. -/
abbrev TorusLattices :=
  (isFiniteProjective.{u} fun i ↦
    ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op).hom).FullSubcategory

/-- Vector bundles on the relative projective line are equivalently given by
their two lattices inside the module of sections on the torus. -/
@[expose] def torusLatticeEquivalence : FiniteLocallyFreeSheaf P ≌ TorusLattices R :=
  let hu := isAffineOpen_basicOpen_coord R
  let ht := inf_basicOpen_coord_le R
  let hT := (hu 0).inf (hu 1)
  let hi := fun E : FiniteLocallyFreeSheaf P ↦
    injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R E.property
  have he := FiniteLocallyFreeSheaf.isEquivalence_latticeFunctor hu hT ht hi
    (iSup_basicOpen_coord_eq_top R) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact inf_comm _ _)
  (FiniteLocallyFreeSheaf.latticeFunctor hu hT ht hi).asEquivalence

local notation "G" => torusLatticeEquivalence R

/-- Extension and restriction identify the lattice image literally with the
image of the chart sections. -/
@[simp] theorem range_torusLatticeEquivalence_res (E : FiniteLocallyFreeSheaf P) (i : Fin 2) :
    Set.range (((G).functor.obj E).obj.res i) = chartRange R E.obj i := rfl

variable (L : TorusLattices R)

local notation "E" => ObjectProperty.FullSubcategory.obj (Functor.obj (Equivalence.inverse G) L)

/-- The comparison on the common module for the bundle obtained by gluing. -/
@[expose] def gluedTorusEquiv : Γ(E, T) ≃ₗ[Γ(P, T)] L.obj.overlap :=
  (((isFiniteProjective _).ι ⋙ overlapFunctor _).mapIso
    ((G).counitIso.app L)).toLinearEquiv

/-- The comparison on a chart for the bundle obtained by gluing. -/
@[expose] def gluedChartEquiv (i : Fin 2) : Γ(E, D(i)) ≃ₗ[Γ(P, D(i))] L.obj.chart i :=
  (((isFiniteProjective _).ι ⋙ chartFunctor _ i).mapIso
    ((G).counitIso.app L)).toLinearEquiv

/-- Both comparisons realize the prescribed restriction map. -/
@[simp] theorem gluedTorusEquiv_map (i : Fin 2) (x : Γ(E, D(i))) :
    gluedTorusEquiv R L ((E).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x) =
      L.obj.res i (gluedChartEquiv R L i x) :=
  (((G).counitIso.app L).hom.hom.res_chartMap i x).symm

/-- Both chart lattices, with their original embeddings, are recovered. -/
@[simp] theorem gluedTorusEquiv_image_chartRange (i : Fin 2) :
    gluedTorusEquiv R L '' chartRange R E i = Set.range (L.obj.res i) := by
  unfold chartRange
  rw [← Set.range_comp]
  have h : gluedTorusEquiv R L ∘ (E).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op =
      L.obj.res i ∘ gluedChartEquiv R L i := funext (gluedTorusEquiv_map R L i)
  rw [h, Set.range_comp, (gluedChartEquiv R L i).surjective.range_eq, Set.image_univ]

/-- Gluing a morphism induces the specified linear map on the overlap
under the canonical comparisons. -/
@[simp] theorem gluedTorusEquiv_naturality {K : TorusLattices R} (f : L ⟶ K) (x : Γ(E, T)) :
    gluedTorusEquiv R K (((G).inverse.map f).hom.app T x) =
      f.hom.linear (gluedTorusEquiv R L x) := by
  rw [← Scheme.Modules.Hom.appₗ_apply]
  have h := (G).counitIso.hom.naturality f
  exact LinearMap.congr_fun (congrArg (fun g ↦ g.hom.linear) h) x

end TauCeti.AlgebraicGeometry.projectiveLine
