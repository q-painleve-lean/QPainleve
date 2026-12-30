/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Basic

/-! # Lifting cohomology comparisons of diagrams -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {J : Type*} [Category* J] {F G : J ⥤ DerivedCategory C}

/-- If graded cohomology is faithful, its components jointly detect equality of maps. -/
theorem hom_ext_of_homologyFunctor_map [Functor.Faithful (gradedHomologyFunctor C)]
    {X Y : DerivedCategory C} {f g : X ⟶ Y}
    (h : ∀ i, (homologyFunctor C i).map f = (homologyFunctor C i).map g) : f = g :=
  (gradedHomologyFunctor C).map_injective (GradedObject.hom_ext _ _ h)

/-- Degreewise comparison of two diagrams, with no common boundedness requirement. -/
def homologyNatTransEquiv [Functor.Full (gradedHomologyFunctor C)]
    [Functor.Faithful (gradedHomologyFunctor C)] :
    (F ⟶ G) ≃ (∀ i : ℤ, F ⋙ homologyFunctor C i ⟶ G ⋙ homologyFunctor C i) where
  toFun f i := Functor.whiskerRight f (homologyFunctor C i)
  invFun g :=
    { app := fun j ↦ (gradedHomologyFunctor C).preimage (fun i ↦ (g i).app j)
      naturality := by
        intro j j' f
        apply (gradedHomologyFunctor C).map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        exact GradedObject.hom_ext _ _ fun i ↦ (g i).naturality f }
  left_inv f := by
    ext j
    apply (gradedHomologyFunctor C).map_injective
    exact (gradedHomologyFunctor C).map_preimage _
  right_inv g := by
    funext i
    ext j
    exact congrFun ((gradedHomologyFunctor C).map_preimage (X := F.obj j) (Y := G.obj j)
      (fun i ↦ (g i).app j)) i

variable [Functor.Full (gradedHomologyFunctor C)] [Functor.Faithful (gradedHomologyFunctor C)]

@[simp]
lemma homologyNatTransEquiv_apply (f : F ⟶ G) (i : ℤ) :
    homologyNatTransEquiv f i = Functor.whiskerRight f (homologyFunctor C i) := by rfl

@[simp]
lemma homologyFunctor_map_homologyNatTransEquiv_symm_app
    (g : ∀ i, F ⋙ homologyFunctor C i ⟶ G ⋙ homologyFunctor C i) (j : J) (i : ℤ) :
    (homologyFunctor C i).map ((homologyNatTransEquiv.symm g).app j) = (g i).app j :=
  NatTrans.congr_app (congrFun (homologyNatTransEquiv.apply_symm_apply g) i) j

/-- An isomorphism in every degree lifts uniquely to a natural isomorphism
of diagrams in the derived category. -/
def isoOfHomologyFunctorIso (e : ∀ i, F ⋙ homologyFunctor C i ≅ G ⋙ homologyFunctor C i) :
    F ≅ G :=
  Functor.fullyFaithfulCancelRight (gradedHomologyFunctor C)
    (NatIso.pi' (C := fun _ ↦ C) e)

@[simp]
lemma homologyFunctor_map_isoOfHomologyFunctorIso_hom_app
    (e : ∀ i, F ⋙ homologyFunctor C i ≅ G ⋙ homologyFunctor C i) (j : J) (i : ℤ) :
    (homologyFunctor C i).map ((isoOfHomologyFunctorIso e).hom.app j) = (e i).hom.app j := by
  exact homologyFunctor_map_homologyNatTransEquiv_symm_app (F := F) (G := G)
    (fun n ↦ (e n).hom) j i

@[simp]
lemma homologyFunctor_map_isoOfHomologyFunctorIso_inv_app
    (e : ∀ i, F ⋙ homologyFunctor C i ≅ G ⋙ homologyFunctor C i) (j : J) (i : ℤ) :
    (homologyFunctor C i).map ((isoOfHomologyFunctorIso e).inv.app j) = (e i).inv.app j := by
  exact homologyFunctor_map_homologyNatTransEquiv_symm_app (F := G) (G := F)
    (fun n ↦ (e n).inv) j i

end DerivedCategory
