/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction

/-! # The exceptional ideal and the two standard affine charts -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace AlgebraicGeometry.Proj

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- For a two-generated ideal the two associated sections of the tautological
line bundle give an affine cover, including for nonregular generators. -/
theorem exists_sections_affine_cover_twistingSheaf_reesAlgebra
    {a b : R} (h : Ideal.span {a, b} = I) :
    haveI := isInvertible_twistingSheaf_reesAlgebra I 1
    let L := twistingSheaf (grade I) 1
    ∃ s t : Γ(L, ⊤), IsAffineOpen (L.nonvanishingLocus s) ∧
      IsAffineOpen (L.nonvanishingLocus t) ∧
      L.nonvanishingLocus s ⊔ L.nonvanishingLocus t = ⊤ := by
  subst I
  have := isInvertible_twistingSheaf_reesAlgebra (Ideal.span {a, b}) 1
  let J := Ideal.span {a, b}
  let s (x : J) := toTwistingSheaf (grade J) (j := 1) rfl ⊤
    ⟨monomialDegreeOne x.property, monomialDegreeOne_mem_grade x.property⟩
  have ha (x : J) : IsAffineOpen ((twistingSheaf (grade J) 1).nonvanishingLocus (s x)) := by
    unfold s
    rw [nonvanishingLocus_toTwistingSheaf_monomialDegreeOne x.property]
    exact isAffineOpen_basicOpen _ _ (monomialDegreeOne_mem_grade x.property) one_pos
  exact ⟨s ⟨a, Ideal.subset_span (by simp)⟩, s ⟨b, Ideal.subset_span (by simp)⟩, ha _, ha _,
    sup_nonvanishingLocus_toTwistingSheaf_monomialDegreeOne_span_pair a b⟩

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- On the blowup over an affine open the exceptional ideal is the degree-one
twisting sheaf of the Rees algebra. -/
def restrictExceptionalIdealIsoTwistingSheaf {U : X.Opens} (hU : IsAffineOpen U) :
    (I.comap I.blowupToBase).sheaf.restrict (I.blowupChart hU) ≅
      Proj.twistingSheaf (grade (I.ideal ⟨U, hU⟩)) 1 := by
  have h := I.comap_blowupChart_comap_blowupToBase hU
  rw [← affineBlowupExceptionalIdeal_def] at h
  exact (I.comap I.blowupToBase).restrictSheafIso _ ≪≫
    eqToIso (congrArg (fun J ↦ J.sheaf) h) ≪≫
    affineBlowupExceptionalIdealIsoTwistingSheaf _ _

end AlgebraicGeometry.Scheme.IdealSheafData
