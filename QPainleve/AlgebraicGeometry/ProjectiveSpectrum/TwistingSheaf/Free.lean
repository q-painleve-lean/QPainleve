/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-! # Free bundles as sums of degree-zero twists on Proj -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Proj

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Write the standard rank-n bundle as a sum of degree-zero twists. -/
noncomputable def freeIsoBiproductZero (n : ℕ) :
    (FiniteLocallyFreeSheaf.FixedRank.free (Proj 𝒜) n).obj.obj ≅
      ⨁ fun _ : Fin n ↦ twistingSheaf 𝒜 0 :=
  biproduct.uniqueUpToIso _
    (FiniteLocallyFreeSheaf.isBilimitFreeBicone (Proj 𝒜) (ULift.{u} (Fin n))) ≪≫
      biproduct.whiskerEquiv Equiv.ulift fun _ ↦ (unitIsoTwistingSheafZero _).symm

variable (n : ℕ) (i : Fin n)

@[reassoc (attr := simp)]
theorem freeIsoBiproductZero_hom_π :
    (freeIsoBiproductZero 𝒜 n).hom ≫ biproduct.π _ i =
      (FiniteLocallyFreeSheaf.freeBicone (Proj 𝒜) (ULift.{u} (Fin n))).π ⟨i⟩ ≫
        (unitIsoTwistingSheafZero 𝒜).hom := by
  unfold freeIsoBiproductZero
  erw [Iso.trans_hom, Category.assoc, biproduct.whiskerEquiv_hom_eq_lift,
    biproduct.lift_π, biproduct.uniqueUpToIso_hom, biproduct.lift_π_assoc]
  rfl

@[reassoc (attr := simp)]
theorem ι_freeIsoBiproductZero_inv :
    biproduct.ι _ i ≫ (freeIsoBiproductZero 𝒜 n).inv =
      (unitIsoTwistingSheafZero 𝒜).inv ≫
        (FiniteLocallyFreeSheaf.freeBicone (Proj 𝒜) (ULift.{u} (Fin n))).ι ⟨i⟩ := by
  unfold freeIsoBiproductZero
  erw [Iso.trans_inv, biproduct.whiskerEquiv_inv, biproduct.ι_desc_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc, biproduct.uniqueUpToIso_inv,
    biproduct.ι_desc]
  rfl

end AlgebraicGeometry.Proj
