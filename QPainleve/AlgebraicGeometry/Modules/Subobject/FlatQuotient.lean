/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.FlatUnion
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import QPainleve.CategoryTheory.Subobject.QuotientImage
import TauCeti.CategoryTheory.Subobject.Image

/-! # Flatness of principal parts and universal injectivity of steps -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {M : X.Modules} {J : Type*} {π : X ⟶ S}

/-- Relative flatness of a quotient can be verified on a directed family
of intervals above its denominator. -/
theorem IsFlatOver.quotient_of_intervals {U : Subobject M} {V : J → Subobject M}
    (h : ∀ j, U ≤ V j) (hd : Directed (· ≤ ·) V) (he : ⨆ j, V j = ⊤)
    (hf : ∀ j, IsFlatOver (cokernel (ofLE U (V j) (h j))) π) :
    IsFlatOver (cokernel U.arrow) π := by
  let p := cokernel.π U.arrow
  refine IsFlatOver.of_directed_iSup_eq_top (U := fun j ↦ (Subobject.exists p).obj (V j))
    (hd.mono_comp _ (Subobject.exists p).monotone) ?_ ?_
  · rw [← (existsPullbackAdj p).gc.l_iSup, he, exists_eq_imageSubobject,
      imageSubobject_eq_top_iff_epi]
    infer_instance
  · intro j
    rw [exists_eq_imageSubobject]
    exact IsFlatOver.of_iso (cokernelOfLEImageIso (h j)) (hf j)

/-- Flatness over the identity is stalkwise flatness over the local rings. -/
theorem isFlatOver_id_iff :
    M.IsFlatOver (𝟙 X) ↔ ∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  rw [isFlatOver_iff]
  apply forall_congr'
  intro x
  rw [Scheme.Hom.stalkMap_id]
  rfl

/-- A subsheaf with flat quotient stays a subobject after any pullback. -/
theorem mono_pullback_of_isFlatOver_quotient {U : Subobject M}
    (hf : IsFlatOver (cokernel U.arrow) (𝟙 X)) {Y : Scheme.{u}} (g : Y ⟶ X) :
    Mono ((Scheme.Modules.pullback g).map U.arrow) :=
  (shortExact_map_pullback_of_flat_X₃ g (TauCeti.cokernelSequence_shortExact U.arrow)
    (fun y ↦ isFlatOver_id_iff.mp hf (g y))).mono_f

end AlgebraicGeometry.Scheme.Modules
