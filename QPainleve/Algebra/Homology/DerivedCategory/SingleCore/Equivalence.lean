/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Basic
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The single-degree equivalence on groupoids -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty (Core C)) (n : ℤ)

variable [P.IsClosedUnderIsomorphisms]

/-- Cohomology in the specified degree recovers the original groupoid.
The inverse puts an object in that degree and both functors act on isomorphisms. -/
def singleCoreEquiv : (P.singleCore n).FullSubcategory ≌ P.FullSubcategory := by
  let F := P.lift ((P.singleCore n).ι ⋙ (homologyFunctor C n).core)
    (fun K ↦ ((P.singleCore_iff n K.obj).mp K.property).2)
  let G := (P.singleCore n).lift (P.ι ⋙ (singleFunctor C n).core)
    (fun M ↦ (P.singleCore_singleFunctor_obj_iff n M.obj).mpr M.property)
  have hlo (K : (P.singleCore n).FullSubcategory) : K.obj.of.IsGE n :=
    (isGE_iff _ _).mpr fun i hi ↦ ((P.singleCore_iff n K.obj).mp K.property).1 i hi.ne
  have hhi (K : (P.singleCore n).FullSubcategory) : K.obj.of.IsLE n :=
    (isLE_iff _ _).mpr fun i hi ↦ ((P.singleCore_iff n K.obj).mp K.property).1 i hi.ne'
  refine Equivalence.mk' F G
    (NatIso.ofComponents (fun K ↦ (P.singleCore n).isoMk
      (Core.isoMk (isoSingleFunctorHomology K.obj.of n))) ?_)
    ((P.fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft P.ι (singleFunctorCompHomologyFunctorIso C n).core)) ?_
  · intro K L f
    apply (P.singleCore n).hom_ext
    apply Core.hom_ext
    exact isoSingleFunctorHomology_hom_naturality (q := n) f.hom.iso.hom
  · intro K
    apply P.hom_ext
    apply Core.hom_ext
    exact homologyFunctor_map_isoSingleFunctorHomology_hom K.obj.of n

/-- Forgetting the property after reconstruction gives cohomology. -/
theorem singleCoreEquiv_functor_comp_ι :
    (P.singleCoreEquiv n).functor ⋙ P.ι =
      (P.singleCore n).ι ⋙ (homologyFunctor C n).core := by rfl

/-- Forgetting the property after the inverse gives the single complex. -/
theorem singleCoreEquiv_inverse_comp_ι :
    (P.singleCoreEquiv n).inverse ⋙ (P.singleCore n).ι =
      P.ι ⋙ (singleFunctor C n).core := by rfl

@[simp] theorem singleCoreEquiv_functor_obj_obj (K : (P.singleCore n).FullSubcategory) :
    ((P.singleCoreEquiv n).functor.obj K).obj =
      (homologyFunctor C n).core.obj K.obj := by rfl

@[simp] theorem singleCoreEquiv_functor_map_hom
    {K L : (P.singleCore n).FullSubcategory} (a : K ⟶ L) :
    ((P.singleCoreEquiv n).functor.map a).hom =
      eqToHom (P.singleCoreEquiv_functor_obj_obj n K) ≫
        (homologyFunctor C n).core.map a.hom ≫
        eqToHom (P.singleCoreEquiv_functor_obj_obj n L).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (P.singleCoreEquiv_functor_comp_ι n) a
    (P.singleCoreEquiv_functor_obj_obj n K) (P.singleCoreEquiv_functor_obj_obj n L)

@[simp] theorem singleCoreEquiv_inverse_obj_obj (M : P.FullSubcategory) :
    ((P.singleCoreEquiv n).inverse.obj M).obj =
      (singleFunctor C n).core.obj M.obj := by rfl

@[simp] theorem singleCoreEquiv_inverse_map_hom {M N : P.FullSubcategory} (a : M ⟶ N) :
    ((P.singleCoreEquiv n).inverse.map a).hom =
      eqToHom (P.singleCoreEquiv_inverse_obj_obj n M) ≫
        (singleFunctor C n).core.map a.hom ≫
        eqToHom (P.singleCoreEquiv_inverse_obj_obj n N).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (P.singleCoreEquiv_inverse_comp_ι n) a
    (P.singleCoreEquiv_inverse_obj_obj n M) (P.singleCoreEquiv_inverse_obj_obj n N)

end CategoryTheory.ObjectProperty
