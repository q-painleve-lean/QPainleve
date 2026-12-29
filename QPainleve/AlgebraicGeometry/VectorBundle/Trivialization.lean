/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-! # Local trivializations as finite sums of the unit -/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Near any point there is a fixed number of summands such that every
pullback landing in that neighborhood is a sum of that many copies of the unit.
The test scheme need not be affine or reduced. -/
theorem exists_mem_forall_pullback_iso_biproduct_unit {X : Scheme.{u}}
    {M : X.Modules} (hM : isFiniteLocallyFree X M) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, ∀ {Y : Scheme.{u}} (g : Y ⟶ X),
      Set.range g ⊆ U → Nonempty ((pullback g).obj M ≅ ⨁ fun _ : Fin n ↦ 𝟙_ Y.Modules) := by
  obtain ⟨U, hx, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free M).mp hM x
  let := Fintype.ofFinite I
  refine ⟨U, hx, Fintype.card I, fun {Y} g hg ↦ ?_⟩
  have hr : Set.range g ⊆ Set.range U.ι := by simpa using hg
  let q := IsOpenImmersion.lift U.ι g hr
  have hq : q ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  let a : (pullback g).obj M ≅ SheafOfModules.free I :=
    (pullbackCongr hq).symm.app M ≪≫ ((pullbackComp q U.ι).app M).symm ≪≫
      (pullback q).mapIso (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e) ≪≫
      SheafOfModules.pullbackObjFreeIso q.toRingCatSheafHom I
  let b := biproduct.uniqueUpToIso _ (FiniteLocallyFreeSheaf.isBilimitFreeBicone Y I)
  change (FiniteLocallyFreeSheaf.free Y I).obj ≅ _ at b
  rw [FiniteLocallyFreeSheaf.free_obj] at b
  exact ⟨a ≪≫ b ≪≫ biproduct.whiskerEquiv (f := fun _ : I ↦ 𝟙_ Y.Modules)
    (g := fun _ ↦ 𝟙_ Y.Modules) (Fintype.equivFin I) fun _ ↦ Iso.refl _⟩

end AlgebraicGeometry.Scheme.Modules
