/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Recovery.Difference
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Purity
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Comparison.Rank

/-! # Recovering the ordinary diagonal from a derived gluing fibre -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open ModuleCat

universe u v w

open CategoryTheory.NatTrans

namespace QPainleve

variable {C R : Type*} [Category* C] [Abelian C] [CommRing R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {ι : Type u} [Finite ι] {M : ι → C ⥤ ModuleCat.{u} R} {W : C ⥤ ModuleCat.{u} R}
    [∀ i, (M i).Additive] [∀ i, PreservesFiniteLimits (M i)]
    [∀ i, PreservesFiniteColimits (M i)] [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]

variable {p : ∀ i, M i ⟶ W} {X : DerivedCategory C} {d : ℤ}

local notation "V" => fun i ↦ Functor.obj (Functor.mapDerivedCategory (M i)) X
local notation "T" => Functor.obj (Functor.mapDerivedCategory W) X
local notation "ρ" => fun i ↦ NatTrans.app (mapDerivedCategory (p i)) X

local notation "A" => Functor.obj (homologyFunctor C d) X

variable {Γ : DerivedCategory (ModuleCat.{u} R)}
    {α : Γ ⟶ (W.prodFunctor (ModuleCat.piFunctor M)).mapDerivedCategory.obj X}
    {δ : (ModuleCat.piFunctor (fun _ : ι ↦ W)).mapDerivedCategory.obj X ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α ((gluingDifference p).mapDerivedCategory.app X) δ ∈ distTriang _)
    (hp : ∀ i, (flatInDegree R d).trW ((p i).mapDerivedCategory.app X))

include hT hp

/-- Flatness of the gluing fibre and the individual defects suffices
for flatness and concentration at both ends of each arrow. -/
theorem flatInDegree_of_gluingDifference (hΓ : flatInDegree R d Γ) :
    flatInDegree R d (T) ∧ ∀ i, flatInDegree R d ((V) i) ∧
      ((p i).app (A)).hom.IsPure := by
  obtain ⟨_, _, h⟩ := exists_comparison_of_gluingDifference p X hT
  obtain ⟨hw, hm, _⟩ := flatInDegree_target_of_comparison h (biprod.inl_desc _ _) hΓ hp
  exact ⟨hw, fun i ↦ ⟨hm i, (p i).isPure_app_homology_of_trW (hp i)
    ((hm i).isZero_homology _ (by lia))⟩⟩

/-- Recompute the diagonal in the ordinary cohomology object after an arbitrary
base change. The kernel has the prescribed rank of the gluing fibre. -/
theorem hasDiagonalRank_of_gluingDifference {r : ℕ} (hΓ : flatInDegree R d Γ)
    (hr : homologyFiniteProjectiveOfRank R d r Γ)
    (S : Type*) [CommRing S] [Algebra R S] :
    Submodule.HasDiagonalRank
      (fun i ↦ LinearMap.range (((p i).app (A)).hom.baseChange S)) r := by
  obtain ⟨_, _, h⟩ := exists_comparison_of_gluingDifference p X hT
  have hd := hasDiagonalRank_of_comparison h (biprod.inl_desc _ _)
    (fun i ↦ by rw [← Category.assoc, biprod.inr_desc, Preadditive.neg_comp, biproduct.lift_π])
    hΓ hp S hr
  let e := (W.mapDerivedCategoryCompHomologyFunctorIso d).app X
  let a (i : ι) := ((M i).mapDerivedCategoryCompHomologyFunctorIso d).app X
  refine hd.of_comp_eq_comp_baseChange S e.symm.toLinearEquiv (fun i ↦ (a i).inv.hom)
    (fun i ↦ (a i).symm.toLinearEquiv.surjective) fun i ↦ ?_
  have he : (p i).app (A) ≫ e.inv =
      (a i).inv ≫ (homologyFunctor _ d).map ((ρ) i) := by
    rw [← cancel_epi (a i).hom, Iso.hom_inv_id_assoc, ← Category.assoc]
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ((p i).homologyFunctor_map_mapDerivedCategory_app X d).symm
  exact congrArg ModuleCat.Hom.hom he

end QPainleve
