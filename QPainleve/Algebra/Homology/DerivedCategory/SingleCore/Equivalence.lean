/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Basic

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
@[expose, simps!]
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
    (NatIso.ofComponents (fun M ↦ P.isoMk
      (Core.isoMk ((singleFunctorCompHomologyFunctorIso C n).app M.obj.of))) ?_) ?_
  · intro K L f
    apply (P.singleCore n).hom_ext
    apply Core.hom_ext
    exact isoSingleFunctorHomology_hom_naturality (q := n) f.hom.iso.hom
  · intro M N f
    apply P.hom_ext
    apply Core.hom_ext
    exact (singleFunctorCompHomologyFunctorIso C n).hom.naturality f.hom.iso.hom
  · intro K
    apply P.hom_ext
    apply Core.hom_ext
    exact homologyFunctor_map_isoSingleFunctorHomology_hom K.obj.of n

end CategoryTheory.ObjectProperty
