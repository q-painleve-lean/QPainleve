/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fppf.Product
import QPainleve.Algebra.Category.CommAlgCat.FiniteProducts
import QPainleve.CategoryTheory.Sites.Descent.Empty
import QPainleve.CategoryTheory.Sites.Descent.Moduli.Disjoint
import QPainleve.CategoryTheory.Bicategory.Functor.ModuliFunctor.Precomposition
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.CategoryTheory.Sites.Descent.Discrete.Moduli
import TauCeti.CategoryTheory.Sites.Descent.Precomposition
import TauCeti.CategoryTheory.Comma.Over.Post

/-! # Finite products of affine points of the moduli presheaf of a stack -/

public section

open CategoryTheory CategoryTheory.Limits Bicategory Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Isomorphism classes in a stack on the affine fppf site respect finite
products, even for stacks with nontrivial automorphisms. -/
theorem preservesFiniteProducts_moduliFunctor
    (F : LocallyDiscrete (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ᵖ Cat.{v, w})
    [F.IsStack (fppfTopologyAlgebraic R)] : PreservesFiniteProducts F.moduliFunctor := by
  apply preservesFiniteProducts_of_bijective_map_eval
  intro n A D p
  have hm (i : Fin n) : Mono (p i).op := by
    have := ConcreteCategory.epi_of_surjective (p i) (Function.surjective_eval i)
    infer_instance
  have hc : Sieve.ofArrows (fun i ↦ op (A i)) (fun i ↦ (p i).op) ∈
      fppfTopologyAlgebraic R (op D) := by
    rw [fppfTopologyAlgebraic_def]
    exact Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective p Function.bijective_id)
  refine F.bijective_pi_moduliFunctor_map_of_disjoint ?_ (F.isStackFor _ hc)
  intro i j hij Y a b hab M N
  have : Subsingleton Y.unop := subsingleton_of_surjective_pi p Function.surjective_id hij hab
  apply F.nonempty_unique_hom_of_isPrestackFor_bot _ M N
  apply (F.isStackFor (J := fppfTopologyAlgebraic R) _ ?_).isPrestackFor
  rw [Sieve.generate_bot, fppfTopologyAlgebraic_eq_fppfTopology]
  exact bot_mem_fppfTopology Y.unop

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

/-- Every fppf sheaf on algebras preserves finite products. -/
theorem preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) : PreservesFiniteProducts F := by
  have : (Pseudofunctor.ofPresheaf.{0} F).IsStack (fppfTopologyAlgebraic R) :=
    (Pseudofunctor.isStack_ofPresheaf_iff _ _).mpr hF
  have := preservesFiniteProducts_moduliFunctor (Pseudofunctor.ofPresheaf.{0} F)
  have : PreservesFiniteProducts (F ⋙ uliftFunctor.{0}) :=
    ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (Pseudofunctor.ofPresheaf.moduliFunctorIso F)⟩
  exact ⟨fun _ ↦ preservesLimitsOfShape_of_reflects_of_preserves F uliftFunctor.{0}⟩

variable {ι : Type*} [_root_.Finite ι] {B : ι → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
    (π : ∀ i, C ⟶ B i) (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom))

include hπ in
/-- Sections of an fppf sheaf on a finite product are independent tuples
of sections on its factors. -/
theorem bijective_pi_map_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) :
    Function.Bijective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x := by
  have := preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic hF
  exact (opOp _ ⋙ F).bijective_pi_map_of_bijective
    (F := forget (CommAlgCat.{u} R)) (f := π) hπ

/-- Isomorphism classes of a stack on schemes send finite disjoint
unions of affine schemes to products. -/
theorem preservesFiniteProducts_algSpec_moduliFunctor
    (F : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ Cat.{v, w})
    [F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))] :
    PreservesFiniteProducts ((algSpec (CommRingCat.of R)).op ⋙ F.moduliFunctor) := by
  let a := algSpec (CommRingCat.of R)
  have : PreservesLimitsOfSize.{0, 0} a := preservesLimitsOfSize_algSpec
  have hc := Functor.IsDenseSubsite.coverPreserving (fppfTopology R)
    (Scheme.fppfTopology.over (Spec (CommRingCat.of R))) a
  have : (a.op.toPseudofunctor.comp F).IsStack (fppfTopologyAlgebraic R) := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Pseudofunctor.isStack_comp F hc
  have := preservesFiniteProducts_moduliFunctor (a.op.toPseudofunctor.comp F)
  exact ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (Pseudofunctor.moduliFunctorCompIso a.op F)⟩

end TauCeti.CommAlgCat
