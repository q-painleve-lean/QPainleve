/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Projective

import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Projectivity of simultaneous blowups of closed sections

The ideals of finitely many closed sections in a family locally of finite type
have a product of finite type. Its blowup is projective over the family even
when sections meet, without a Noetherian hypothesis on the base.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- For a family locally of finite type, blowing up the product of the ideals
of closed sections is projective over the family, even if the sections meet. -/
theorem isProjective_blowupToBase_prod_ker {X S : Scheme.{u}} {ι : Type*}
    {f : X ⟶ S} [LocallyOfFiniteType f] (s : ι → (S ⟶ X)) (t : Finset ι)
    (hs : ∀ i ∈ t, s i ≫ f = 𝟙 S) (hcl : ∀ i ∈ t, IsClosedImmersion (s i)) :
    IsProjective (∏ i ∈ t, (s i).ker).blowupToBase := by
  refine @Scheme.IdealSheafData.isProjective_blowupToBase _ _ ?_
  rw [Scheme.IdealSheafData.isFiniteType_sheaf_iff]
  intro U
  refine Finset.prod_induction (fun i ↦ (s i).ker)
    (fun I : X.IdealSheafData ↦ (I.ideal U).FG) ?_ ?_ ?_
  · intro I J hi hj
    rw [Scheme.IdealSheafData.ideal_mul]
    exact hi.mul hj
  · rw [Scheme.IdealSheafData.one_eq_top]
    simpa using Ideal.fg_top _
  · intro i hi
    have := hcl i hi
    have : LocallyOfFinitePresentation (s i ≫ f) := by rw [hs i hi]; infer_instance
    have := locallyOfFinitePresentation_of_comp (s i) f
    exact IsClosedImmersion.fg_ideal_ker U

/-- Blowing up the product of the ideals of sections in a projective family
over an affine base gives a projective family over the same base. -/
theorem isProjectiveOver_blowup_prod_ker {R : Type u} [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] [Z.IsProjectiveOver R] {ι : Type*} (x : ι → (Spec (.of R) ⟶ Z))
    (t : Finset ι) (hx : ∀ i ∈ t, x i ≫ (Z ↘ Spec (.of R)) = 𝟙 _) :
    let I := ∏ i ∈ t, (x i).ker
    let : I.blowup.Over (Spec (.of R)) := ⟨I.blowupToBase ≫ (Z ↘ Spec (.of R))⟩
    I.blowup.IsProjectiveOver R := by
  intro I _
  let : I.blowupToBase.IsOver (Spec (.of R)) := ⟨rfl⟩
  have := isProjective_blowupToBase_prod_ker x t hx
    (fun i hi ↦ (x i).isClosedImmersion_of_comp_eq_id (hx i hi))
  exact I.isProjectiveOver_blowup R

end AlgebraicGeometry.Scheme.Hom
