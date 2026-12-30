/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-! # Local frames of the twisting sheaf from degree-one elements -/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Proj

open Scheme.Modules

variable {A : Type*} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- The section of O(1) induced by a homogeneous element of degree one. -/
def degreeOneSection (r : 𝒜 1) : 𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 1 :=
  (twistingSheaf 𝒜 1).unitHomEquivTop.symm (toTwistingSheaf 𝒜 (j := 1) rfl ⊤ r)

@[simp] theorem unitHomEquivTop_degreeOneSection (r : 𝒜 1) :
    (twistingSheaf 𝒜 1).unitHomEquivTop (degreeOneSection (𝒜 := 𝒜) r) =
      toTwistingSheaf 𝒜 (j := 1) rfl ⊤ r := by
  rw [degreeOneSection, Equiv.apply_symm_apply]

variable {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤)

-- The range indexes the same charts in the universe of the graded ring.
include hf hcover in
private theorem range_cover :
    (∀ a : Set.range f, (a : A) ∈ 𝒜 1) ∧
      ⨆ a : Set.range f, basicOpen 𝒜 (a : A) = ⊤ := by
  refine ⟨?_, (iSup_range' (basicOpen 𝒜) f).trans hcover⟩
  rintro ⟨_, i, rfl⟩
  exact hf i

include hf hcover in
/-- A degree-one cover indexed in any universe makes every twist invertible. -/
theorem isInvertible_twistingSheaf_of_degreeOne_cover (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (twistingSheaf 𝒜 n) := by
  obtain ⟨hm, hc⟩ := range_cover f hf hcover
  exact isInvertible_twistingSheaf_of_iSup_eq_top _ hm hc n

include hf hcover in
/-- A degree-one element gives a local frame exactly on its basic open. -/
theorem isIso_linearStalkFunctor_map_degreeOneSection_iff (r : 𝒜 1) (x : Proj 𝒜) :
    IsIso ((linearStalkFunctor x).map (degreeOneSection (𝒜 := 𝒜) r)) ↔
      x ∈ basicOpen 𝒜 (r : A) := by
  obtain ⟨hm, hc⟩ := range_cover f hf hcover
  let := isInvertible_twistingSheaf_of_iSup_eq_top _ hm hc 1
  rw [isIso_linearStalkFunctor_map_iff_mem_nonvanishingLocus,
    unitHomEquivTop_degreeOneSection]
  exact (twistingSheaf.nonvanishingLocus_toTwistingSheaf _ hm hc 1 r).symm ▸ Iff.rfl

include hcover in
/-- At each point a member of the given degree-one family trivializes the stalk. -/
theorem exists_isIso_linearStalkFunctor_map_degreeOneSection (x : Proj 𝒜) :
    ∃ i, IsIso ((linearStalkFunctor x).map (degreeOneSection (𝒜 := 𝒜) ⟨f i, hf i⟩)) := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcover.ge (show x ∈ ⊤ from trivial))
  exact ⟨i, (isIso_linearStalkFunctor_map_degreeOneSection_iff f hf hcover _ x).mpr hi⟩

end AlgebraicGeometry.Proj
