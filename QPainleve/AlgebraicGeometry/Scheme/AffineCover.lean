/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Affine covers of schemes -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Two affine opens covering a non-affine scheme must intersect. -/
theorem IsAffineOpen.nonempty_inf_of_not_isAffine {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hX : ¬ IsAffine X) (hUV : U ⊔ V = ⊤) :
    Nonempty (U ⊓ V : X.Opens) := by
  by_contra h
  have hd : Disjoint U V := by
    rw [disjoint_iff, ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot,
      ← TopologicalSpace.Opens.nonempty_coeSort]
    exact h
  have ha := hU.sup_of_disjoint hV hd
  rw [hUV] at ha
  have : IsAffine (⊤ : X.Opens).toScheme := ha
  exact hX (IsAffine.of_isIso X.topIso.inv)

/-- An open immersion is affine when its image meets each member of an affine
cover in an affine open. -/
theorem Scheme.Hom.isAffineHom_of_isAffineOpen_inf_of_iSup_eq_top {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsOpenImmersion f] {ι : Type*} {U : ι → X.Opens}
    (hu : ∀ i, IsAffineOpen (U i)) (hc : ⨆ i, U i = ⊤)
    (ha : ∀ i, IsAffineOpen (f.opensRange ⊓ U i)) : IsAffineHom f := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hc]; trivial)
  refine ⟨U i, hi, hu i, ?_⟩
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion f,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact ha i

/-- An affine open contained in every member of an affine cover defines an
affine morphism from the spectrum of its sections. -/
theorem IsAffineOpen.isAffineHom_fromSpec_of_iSup_eq_top {X : Scheme.{u}} {T : X.Opens}
    (hT : IsAffineOpen T) {ι : Type*} {U : ι → X.Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ⨆ i, U i = ⊤) (hle : ∀ i, T ≤ U i) : IsAffineHom hT.fromSpec :=
  hT.fromSpec.isAffineHom_of_isAffineOpen_inf_of_iSup_eq_top hu hc fun i ↦ by
    rwa [hT.opensRange_fromSpec, inf_eq_left.mpr (hle i)]

end AlgebraicGeometry
