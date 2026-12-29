/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Pullback
import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
import QPainleve.CategoryTheory.Subobject.Exact

/-! # Pullback of kernels with flat cokernel -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M N : Y.Modules}

variable (a : M ⟶ N) (g : T ⟶ Y)
    (hc : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((cokernel a).presheaf.stalk (g x)))

include hc

/-- Flatness of the obstruction at the image points suffices for
the image inclusion to remain monic. -/
theorem mono_pullback_image_ι_of_flat_cokernel :
    Mono ((pullback g).map (Abelian.image.ι a)) :=
  (shortExact_map_pullback_of_flat_X₃ g
    (TauCeti.kernelSequence_shortExact (cokernel.π a)) hc).mono_f

/-- If the target and cokernel are flat at the image points, the
kernel inclusion remains monic. The source need not be flat. -/
theorem mono_pullback_kernelSubobject_of_flat_cokernel
    (hn : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x)) (N.presheaf.stalk (g x))) :
    Mono ((pullback g).map (kernelSubobject a).arrow) := by
  rw [← kernelSubobject_abelian_factorThruImage a]
  exact mono_pullback_kernelSubobject_of_flat _ g fun x ↦
    flat_stalk_X₁_of_shortExact (TauCeti.kernelSequence_shortExact (cokernel.π a))
      (g x) (hn x) (hc x)

end AlgebraicGeometry.Scheme.Modules
