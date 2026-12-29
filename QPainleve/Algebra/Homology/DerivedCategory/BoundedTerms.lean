/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # Triangulated properties of bounded complexes from their terms -/

public section

open CategoryTheory DerivedCategory

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A triangulated subcategory closed under isomorphism contains the
image of a bounded complex if it contains all its terms in degree zero. -/
theorem prop_Q_obj_of_bounded (P : ObjectProperty (DerivedCategory C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {K : CochainComplex C ℤ} (hK : CochainComplex.bounded C K)
    (h : ∀ n, P ((singleFunctor C 0).obj (K.X n))) : P (Q.obj K) := by
  let F := TauCeti.HomotopyCategory.Bounded.ι C ⋙ Qh
  have h' := TauCeti.HomotopyCategory.Bounded.prop_quotient_obj
    (P.inverseImage F) ⟨K, hK⟩ fun n ↦
      P.prop_of_iso (((singleFunctorIsoCompQh C 0).app (K.X n)) ≪≫
        Qh.mapIso ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso C 0).symm.app _))
        (h n)
  exact P.prop_of_iso (Qh.mapIso
    ((TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).app ⟨K, hK⟩) ≪≫
    (quotientCompQhIso C).app K) h'

end CategoryTheory.ObjectProperty
