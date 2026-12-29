/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-! # Cohomology on opens containing the support -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}

/-- Cohomology on an open missing the support vanishes in every degree. -/
theorem subsingleton_cohomologyOn_of_disjoint_stalkSupport
    (hU : Disjoint (U : Set X) M.stalkSupport) (q : ℕ) :
    Subsingleton (cohomologyOn M q U) := by
  have hz : IsZero (M.restrict U.ι) := by
    rwa [U.ι.isZero_restrict_iff_disjoint_stalkSupport, Scheme.Opens.range_ι]
  have e := cohomologyOnOpensRangeIso U.ι M q
  rw [Scheme.Opens.opensRange_ι] at e
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (((cohomologyFunctor _ q).map_isZero hz).of_iso e)

/-- Vanishing on a union and on the intersection implies vanishing on
each member of a two-open cover in the same degree. -/
theorem subsingleton_cohomologyOn_of_sup_of_inf (q : ℕ)
    (h : Subsingleton (cohomologyOn M q (U ⊔ V)))
    (hi : Subsingleton (cohomologyOn M q (U ⊓ V))) :
    Subsingleton (cohomologyOn M q U) := by
  have h₁ := AddCommGrpCat.isZero_iff_subsingleton.mpr h
  have h₂ := AddCommGrpCat.isZero_iff_subsingleton.mpr hi
  have hex := (mayerVietorisSequence_exact M U V q (q + 1) rfl).exact 0
  have hzero : IsZero (cohomologyOn M q U ⊞ cohomologyOn M q V) :=
    hex.isZero_X₂ (h₁.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (hzero.of_mono biprod.inl)

/-- If the closure of the support lies over a single point, vanishing of global cohomology
implies vanishing over the preimage of every open in the base. -/
theorem subsingleton_cohomologyOn_preimage_of_closure_stalkSupport_subset_fiber
    {Y : Scheme.{u}} (f : X ⟶ Y) {y : Y} (h : closure M.stalkSupport ⊆ f ⁻¹' {y})
    (q : ℕ) (hq : Subsingleton (Cohomology M q)) (W : Y.Opens) :
    Subsingleton (cohomologyOn M q (f ⁻¹ᵁ W)) := by
  by_cases hy : y ∈ W
  · let V : X.Opens := ⟨(closure M.stalkSupport)ᶜ, isClosed_closure.isOpen_compl⟩
    have hV : Disjoint (V : Set X) M.stalkSupport := by
      refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
      exact hx (subset_closure hx')
    have hc : f ⁻¹ᵁ W ⊔ V = ⊤ := by
      refine top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
      exact fun he ↦ hx (show f x ∈ W by rwa [show f x = y from h he])
    refine M.subsingleton_cohomologyOn_of_sup_of_inf (V := V) q ?_
      (M.subsingleton_cohomologyOn_of_disjoint_stalkSupport
        (hV.mono_left (show (↑(f ⁻¹ᵁ W ⊓ V) : Set X) ⊆ V from inf_le_right)) q)
    rw [hc]
    exact (cohomologyOnTopIso M q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  · refine M.subsingleton_cohomologyOn_of_disjoint_stalkSupport
      (Set.disjoint_left.mpr fun x hx hx' ↦ hy ?_) q
    exact (show f x = y from h (subset_closure hx')) ▸ (show f x ∈ W from hx)

end AlgebraicGeometry.Scheme.Modules
