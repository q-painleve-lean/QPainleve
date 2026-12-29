/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Layer.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # The ordinary quotient at an edge of a derived diagram -/

public noncomputable section

open CategoryTheory.Pretriangulated LinearMap TensorProduct

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w

namespace CategoryTheory.NatTrans

section

variable {C R : Type*} [Category* C] [Abelian C] [Ring R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G]

variable {d : ℤ} {X : DerivedCategory C} (f : F ⟶ G) {Z : DerivedCategory (ModuleCat.{u} R)}
    {g : G.mapDerivedCategory.obj X ⟶ Z} {δ : Z ⟶ (F.mapDerivedCategory.obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (f.mapDerivedCategory.app X) g δ ∈ distTriang _)

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "A" => Functor.obj (homologyFunctor C d) X
local notation "q" =>
  NatTrans.app (Iso.inv (Functor.mapDerivedCategoryCompHomologyFunctorIso G d)) X ≫
    Functor.map (H) g

include hT in
/-- In the cohomology object the kernel of the layer map is exactly the image
of the given natural transformation. -/
theorem exact_app_homology_layer :
    Function.Exact (f.app (A)).hom (q).hom := by
  let a := (F.mapDerivedCategoryCompHomologyFunctorIso d).app X
  let e := (G.mapDerivedCategoryCompHomologyFunctorIso d).app X
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    ((H).map (f.mapDerivedCategory.app X)).hom ((H).map g).hom _ _
    a.hom.hom e.hom.hom LinearMap.id ?_ ?_ a.toLinearEquiv.surjective
    e.toLinearEquiv.bijective Function.injective_id).mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₂ _ hT d))
  · exact congrArg ModuleCat.Hom.hom (f.homologyFunctor_map_mapDerivedCategory_app X d).symm
  · exact congrArg ModuleCat.Hom.hom (e.hom_inv_id_assoc ((H).map g))

end

variable {C R : Type*} [Category* C] [Abelian C] [CommRing R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G]

variable {d : ℤ} {X : DerivedCategory C} (f : F ⟶ G) {Z : DerivedCategory (ModuleCat.{u} R)}
    {g : G.mapDerivedCategory.obj X ⟶ Z} {δ : Z ⟶ (F.mapDerivedCategory.obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (f.mapDerivedCategory.app X) g δ ∈ distTriang _)
    (hg : Function.Surjective ((homologyFunctor _ d).map g).hom)

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "A" => Functor.obj (homologyFunctor C d) X
local notation "q" =>
  NatTrans.app (Iso.inv (Functor.mapDerivedCategoryCompHomologyFunctorIso G d)) X ≫
    Functor.map (H) g

section

include hT hg

/-- Extending scalars and then taking the ordinary cokernel gives the
base change of the derived layer, even for nonflat ring maps. -/
def quotientRangeAppHomologyEquiv (S : Type*) [Ring S] [Algebra R S] :
    ((S ⊗[R] G.obj (A)) ⧸ LinearMap.range ((f.app (A)).hom.baseChange S)) ≃ₗ[S]
      S ⊗[R] (H).obj Z := by
  have hs : Function.Surjective (q).hom :=
    hg.comp
      ((G.mapDerivedCategoryCompHomologyFunctorIso d).app X).symm.toLinearEquiv.surjective
  have he : Function.Exact ((f.app (A)).hom.baseChange S) ((q).hom.baseChange S) := by
    rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact S (f.exact_app_homology_layer hT) hs
  exact he.linearEquivOfSurjective (baseChange_surjective S hs)

@[simp] theorem quotientRangeAppHomologyEquiv_mk (S : Type*) [Ring S] [Algebra R S]
    (x : S ⊗[R] G.obj (A)) :
    f.quotientRangeAppHomologyEquiv hT hg S (Submodule.Quotient.mk x) =
      (q).hom.baseChange S x := by
  unfold quotientRangeAppHomologyEquiv
  rw [Function.Exact.linearEquivOfSurjective_apply]
  rfl

@[simp↓] theorem quotientRangeAppHomologyEquiv_symm_apply (S : Type*) [Ring S] [Algebra R S]
    (x : S ⊗[R] G.obj (A)) :
    (f.quotientRangeAppHomologyEquiv hT hg S).symm ((q).hom.baseChange S x) =
      Submodule.Quotient.mk x := by
  rw [← f.quotientRangeAppHomologyEquiv_mk hT hg, LinearEquiv.symm_apply_apply]

end

/-- If the layer has finite projective cohomology of rank r in degree d, the ordinary
quotient has the same rank and is finite projective after every scalar extension. -/
theorem rankAtStalk_quotient_range_app_homology_of_trW {r : ℕ}
    (hf : (homologyFiniteProjectiveOfRank R d r).trW (f.mapDerivedCategory.app X))
    (ha : IsZero ((homologyFunctor _ (d + 1)).obj (F.mapDerivedCategory.obj X)))
    (S : Type*) [CommRing S] [Algebra R S] :
    let Q := (S ⊗[R] G.obj (A)) ⧸ LinearMap.range ((f.app (A)).hom.baseChange S)
    Module.Finite S Q ∧ Module.Projective S Q ∧
      ∀ p : PrimeSpectrum S, Module.rankAtStalk Q p = r := by
  obtain ⟨Z, g, δ, hT, hZ⟩ := hf
  obtain ⟨hfin, hproj, hr⟩ := homologyFiniteProjectiveOfRank_iff.mp hZ
  let e := f.quotientRangeAppHomologyEquiv (X := X) (d := d)
    hT (QPainleve.surjective_layer hT ha) S
  refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun p ↦ ?_⟩
  refine (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans ?_
  rw [Module.rankAtStalk_baseChange, hr]

end CategoryTheory.NatTrans
