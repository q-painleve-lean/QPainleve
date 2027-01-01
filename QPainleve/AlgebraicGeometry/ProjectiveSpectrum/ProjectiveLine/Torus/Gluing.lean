/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
public import QPainleve.AlgebraicGeometry.VectorBundle.Lattice
import TauCeti.AlgebraicGeometry.Modules.Sheaf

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

/-- A function on either chart is determined on the torus. -/
theorem injective_restrict_functions (i : Fin 2) :
    Function.Injective ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) :=
  injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    (Scheme.Modules.isFiniteLocallyFree P).prop_unit i

/-- Vector bundles on the relative projective line are equivalently given by
their two lattices inside the module of sections on the torus. -/
@[expose] def torusLatticeEquivalence : FiniteLocallyFreeSheaf P ≌ TorusLattices R :=
  let hu := isAffineOpen_basicOpen_coord R
  let ht := inf_basicOpen_coord_le R
  let hT := (hu 0).inf (hu 1)
  let hi := injective_restrict_functions R
  have he := FiniteLocallyFreeSheaf.isEquivalence_latticeFunctor hu hT ht hi
    (iSup_basicOpen_coord_eq_top R) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact inf_comm _ _)
  (FiniteLocallyFreeSheaf.latticeFunctor hu hT ht hi).asEquivalence

local notation "G" => torusLatticeEquivalence R

@[simp] theorem torusLatticeEquivalence_functor_obj_res_apply (A : FiniteLocallyFreeSheaf P)
    (i : Fin 2) (x : Γ(A.obj, D(i))) :
    ((G).functor.obj A).obj.res i x =
      A.obj.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x := rfl

@[simp] theorem torusLatticeEquivalence_functor_map_linear {A B : FiniteLocallyFreeSheaf P}
    (f : A ⟶ B) : ((G).functor.map f).hom.linear = f.hom.appₗ T := rfl

@[simp] theorem torusLatticeEquivalence_functor_map_chartMap {A B : FiniteLocallyFreeSheaf P}
    (f : A ⟶ B) (i : Fin 2) : ((G).functor.map f).hom.chartMap i = f.hom.appₗ (D(i)) :=
  FiniteLocallyFreeSheaf.latticeFunctor_map_chartMap (isAffineOpen_basicOpen_coord R)
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    (inf_basicOpen_coord_le R) (injective_restrict_functions R) f i

/-- Extension and restriction identify the lattice image literally with the
image of the chart sections. -/
@[simp] theorem range_torusLatticeEquivalence_res (E : FiniteLocallyFreeSheaf P) (i : Fin 2) :
    Set.range (((G).functor.obj E).obj.res i) = chartRange R E.obj i := rfl

variable (L : TorusLattices R)

local notation "E" => ObjectProperty.FullSubcategory.obj (Functor.obj (Equivalence.inverse G) L)

/-- The comparison on the common module for the bundle obtained by gluing. -/
def gluedTorusEquiv : Γ(E, T) ≃ₗ[Γ(P, T)] L.obj.overlap :=
  (((isFiniteProjective _).ι ⋙ overlapFunctor _).mapIso
    ((G).counitIso.app L)).toLinearEquiv

/-- The comparison on a chart for the bundle obtained by gluing. -/
def gluedChartEquiv (i : Fin 2) : Γ(E, D(i)) ≃ₗ[Γ(P, D(i))] L.obj.chart i :=
  (((isFiniteProjective _).ι ⋙ chartFunctor _ i).mapIso
    ((G).counitIso.app L)).toLinearEquiv

@[simp] theorem torusLatticeEquivalence_counit_hom_linear :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      ((G).counitIso.hom.app L).hom.linear = (gluedTorusEquiv R L).toLinearMap := (rfl)

@[simp] theorem torusLatticeEquivalence_counit_inv_linear :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      ((G).counitIso.inv.app L).hom.linear = (gluedTorusEquiv R L).symm.toLinearMap := (rfl)

@[simp] theorem torusLatticeEquivalence_counit_hom_chartMap (i : Fin 2) :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      ((G).counitIso.hom.app L).hom.chartMap i = (gluedChartEquiv R L i).toLinearMap := (rfl)

@[simp] theorem torusLatticeEquivalence_counit_inv_chartMap (i : Fin 2) :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      ((G).counitIso.inv.app L).hom.chartMap i = (gluedChartEquiv R L i).symm.toLinearMap := (rfl)

/-- Both comparisons realize the prescribed restriction map. -/
@[simp] theorem gluedTorusEquiv_map (i : Fin 2) (x : Γ(E, D(i))) :
    gluedTorusEquiv R L ((E).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x) =
      L.obj.res i (gluedChartEquiv R L i x) :=
  (((G).counitIso.app L).hom.hom.res_chartMap i x).symm

/-- A lattice generator corresponds to the restriction of its glued chart section. -/
@[simp] theorem gluedTorusEquiv_symm_res (i : Fin 2) (x : L.obj.chart i) :
    (gluedTorusEquiv R L).symm (L.obj.res i x) =
      (E).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
        ((gluedChartEquiv R L i).symm x) := by
  apply (gluedTorusEquiv R L).injective
  rw [LinearEquiv.apply_symm_apply, gluedTorusEquiv_map, LinearEquiv.apply_symm_apply]

/-- Both chart lattices, with their original embeddings, are recovered. -/
@[simp] theorem gluedTorusEquiv_image_chartRange (i : Fin 2) :
    gluedTorusEquiv R L '' chartRange R E i = Set.range (L.obj.res i) := by
  unfold chartRange
  rw [← Set.range_comp]
  have h : gluedTorusEquiv R L ∘ (E).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op =
      L.obj.res i ∘ gluedChartEquiv R L i := funext (gluedTorusEquiv_map R L i)
  rw [h, Set.range_comp, (gluedChartEquiv R L i).surjective.range_eq, Set.image_univ]

/-- The inverse torus comparison takes each lattice image onto its chart range. -/
@[simp] theorem image_gluedTorusEquiv_symm_range (i : Fin 2) :
    (gluedTorusEquiv R L).symm '' Set.range (L.obj.res i) = chartRange R E i := by
  rw [← gluedTorusEquiv_image_chartRange, Set.image_image]
  simp

/-- Gluing a morphism induces the specified linear map on the overlap
under the canonical comparisons. -/
@[simp] theorem gluedTorusEquiv_naturality {K : TorusLattices R} (f : L ⟶ K) (x : Γ(E, T)) :
    gluedTorusEquiv R K (((G).inverse.map f).hom.app T x) =
      f.hom.linear (gluedTorusEquiv R L x) := by
  rw [← Scheme.Modules.Hom.appₗ_apply]
  have h := (G).counitIso.hom.naturality f
  exact LinearMap.congr_fun (congrArg (fun g ↦ g.hom.linear) h) x

/-- Gluing intertwines the maps on each chart with the recovered chart maps. -/
@[simp] theorem gluedChartEquiv_naturality {K : TorusLattices R} (f : L ⟶ K)
    (i : Fin 2) (x : Γ(E, D(i))) :
    gluedChartEquiv R K i (((G).inverse.map f).hom.app (D(i)) x) =
      f.hom.chartMap i (gluedChartEquiv R L i x) := by
  apply K.obj.injective i
  rw [Hom.res_chartMap, ← gluedTorusEquiv_map, ← gluedTorusEquiv_map,
    ← Scheme.Modules.Hom.naturality_apply, gluedTorusEquiv_naturality]

/-- The unit identifies each original section with itself in torus coordinates. -/
@[simp] theorem gluedTorusEquiv_unit (A : FiniteLocallyFreeSheaf P) (x : Γ(A.obj, T)) :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      gluedTorusEquiv R ((G).functor.obj A) (((G).unitIso.hom.app A).hom.app T x) = x := by
  rw [← Scheme.Modules.Hom.appₗ_apply]
  exact LinearMap.congr_fun (congrArg (fun g ↦ g.hom.linear) ((G).functor_unitIso_comp A)) x

/-- On each chart the same triangle identity follows by restricting to the torus. -/
@[simp] theorem gluedChartEquiv_unit (A : FiniteLocallyFreeSheaf P) (i : Fin 2)
    (x : Γ(A.obj, D(i))) :
    dsimp% only [Functor.id_obj, Functor.comp_obj]
      gluedChartEquiv R ((G).functor.obj A) i (((G).unitIso.hom.app A).hom.app (D(i)) x) = x := by
  apply ((G).functor.obj A).obj.injective i
  rw [← gluedTorusEquiv_map, ← Scheme.Modules.Hom.naturality_apply, gluedTorusEquiv_unit,
    torusLatticeEquivalence_functor_obj_res_apply]

end TauCeti.AlgebraicGeometry.projectiveLine
