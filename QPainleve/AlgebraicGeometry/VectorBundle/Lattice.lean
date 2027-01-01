/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LatticeFamily
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover
import QPainleve.AlgebraicGeometry.Modules.Restriction.Lattice
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Vector bundles from finite projective lattices -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open ModuleCat.LatticeFamily

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {ι : Type*} {U : ι → X.Opens} {T : X.Opens}
    (hu : ∀ i, IsAffineOpen (U i)) (hT : IsAffineOpen T) (ht : ∀ i, T ≤ U i)
    (hi : ∀ i, Function.Injective (X.presheaf.map (homOfLE (ht i)).op))

include hu hT hi in
/-- Restriction detects bundle sections whenever it detects functions. -/
theorem injective_restrict (E : FiniteLocallyFreeSheaf X) (i : ι) :
    Function.Injective (E.obj.presheaf.map (homOfLE (ht i)).op) := by
  obtain ⟨_, _⟩ := (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property) _ (hu i)
  exact injective_restrict_of_flat hT E.obj (hu i) (ht i) (hi i)

/-- Vector bundles give finite projective lattices by restriction to the
common affine open, provided restriction detects functions on each chart. -/
@[expose] def latticeFunctor :
    FiniteLocallyFreeSheaf X ⥤
      (isFiniteProjective.{u}
        fun i ↦ (X.presheaf.map (homOfLE (ht i)).op).hom).FullSubcategory where
  obj E :=
    ⟨{ overlap := ModuleCat.of Γ(X, T) Γ(E.obj, T)
       chart i := ModuleCat.of Γ(X, U i) Γ(E.obj, U i)
       res i := E.obj.val.restrictₛₗ (homOfLE (ht i)).op
       injective := injective_restrict hu hT ht hi E
       span i := by
         let := Scheme.restrictionAlgebra (ht i)
         let := E.obj.restrictionModule (ht i)
         have := E.obj.isScalarTower_restriction (ht i)
         have he : ⇑(E.obj.sectionsRestrictionLinearMap (ht i) (fun _ ↦ rfl)) =
             ⇑(E.obj.val.restrictₛₗ (homOfLE (ht i)).op) :=
           funext (E.obj.sectionsRestrictionLinearMap_apply (ht i) (fun _ ↦ rfl))
         have hs := (E.obj.isBaseChange_sectionsRestrictionLinearMap (hu i) hT (ht i)
           (fun _ ↦ rfl)).span_range_eq_top
         rw [he] at hs
         exact hs },
      (isFiniteProjective_iff _).mpr fun i ↦
        (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property) _ (hu i)⟩
  map f := ObjectProperty.homMk
    ⟨f.hom.appₗ T, by
      rintro i _ ⟨x, rfl⟩
      refine ⟨f.hom.app (U i) x, ?_⟩
      rw [Scheme.Modules.Hom.appₗ_apply]
      exact (Scheme.Modules.Hom.naturality_apply f.hom (homOfLE (ht i)) x).symm⟩
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.LatticeFamily.hom_ext
    simp
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.LatticeFamily.hom_ext
    simp

local notation "F" => latticeFunctor hu hT ht hi

/-- The lattice embedding on each chart is restriction of sections. -/
@[simp] theorem latticeFunctor_obj_res_apply (E : FiniteLocallyFreeSheaf X) (i : ι)
    (x : Γ(E.obj, U i)) :
    ((F).obj E).obj.res i x = E.obj.presheaf.map (homOfLE (ht i)).op x := by rfl

/-- The linear map on the overlap is the original map on sections there. -/
@[simp] theorem latticeFunctor_map_linear {E G : FiniteLocallyFreeSheaf X} (f : E ⟶ G) :
    ((F).map f).hom.linear = f.hom.appₗ T := rfl

/-- Recovering the chart maps recovers the original sheaf morphism on every chart. -/
@[simp] theorem latticeFunctor_map_chartMap {E G : FiniteLocallyFreeSheaf X} (f : E ⟶ G) (i : ι) :
    ((F).map f).hom.chartMap i = f.hom.appₗ (U i) := by
  ext x
  apply injective_restrict hu hT ht hi G i
  refine (((F).map f).hom.res_chartMap i x).trans ?_
  exact (Scheme.Modules.Hom.appₗ_apply f.hom T _).trans
    ((Scheme.Modules.Hom.naturality_apply f.hom (homOfLE (ht i)) x).trans
      (congrArg (G.obj.presheaf.map (homOfLE (ht i)).op)
        (Scheme.Modules.Hom.appₗ_apply f.hom (U i) x).symm))

variable (hc : ⨆ i, U i = ⊤)

include hc in
/-- Covering suffices for full faithfulness, even if the overlap is
strictly smaller than some pairwise intersections. -/
theorem latticeFunctor_map_bijective (E G : FiniteLocallyFreeSheaf X) :
    Function.Bijective ((F).map (X := E) (Y := G)) := by
  have he (f : (F).obj E ⟶ (F).obj G) :=
    (existsUnique_appₗ_eq_iff_mapsTo (M := E.obj) (N := G.obj) hT hu hc ht
      (injective_restrict hu hT ht hi G) f.hom.linear).mpr f.hom.mapsTo
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext
    exact (he ((F).map f)).unique rfl
      (by rw [h]; rfl)
  · intro f
    obtain ⟨g, hg, -⟩ := he f
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ (ModuleCat.LatticeFamily.hom_ext hg)⟩

include hc in
/-- When all pairwise intersections are the given common open, the functor
is an equivalence with finite projective lattices. -/
theorem isEquivalence_latticeFunctor (hp : ∀ i j, i ≠ j → U i ⊓ U j = T) :
    (F).IsEquivalence where
  faithful := ⟨fun {E G} ↦ (latticeFunctor_map_bijective hu hT ht hi hc E G).1⟩
  full := ⟨fun {E G} ↦ (latticeFunctor_map_bijective hu hT ht hi hc E G).2⟩
  essSurj := by
    constructor
    intro L
    obtain ⟨E, _, e, a, ha⟩ := exists_isQuasicoherent_of_span_range_eq_top
      hu hc ht hp hT L.obj.chart L.obj.res L.obj.injective L.obj.span
    have hE := E.isFiniteLocallyFree_of_finite_projective_sections U hu hc (fun i ↦ by
      obtain ⟨_, _⟩ := (isFiniteProjective_iff _).mp L.property i
      exact ⟨Module.Finite.equiv (a i), Module.Projective.of_equiv (a i)⟩)
    refine ⟨⟨E, hE⟩, ⟨ObjectProperty.isoMk _ (isoMk e ?_)⟩⟩
    intro i
    rw [← Set.image_univ, ← Set.image_univ]
    refine Set.bijOn_image_image ?_ (a i).symm.bijective.bijOn_univ e.injective.injOn
    intro x
    exact (ha i ((a i).symm x)).symm.trans
      (congrArg (e ∘ E.presheaf.map (homOfLE (ht i)).op) ((a i).apply_symm_apply x))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
