/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Pullback
import QPainleve.CategoryTheory.Subobject.Quotient.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.RingTheory.Flat.Extensions

/-! # Pullback of kernels with flat cokernel -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M N : Y.Modules}

/-- The kernel in a short exact sequence is flat wherever the last
two terms are flat. -/
theorem flat_stalk_X₁_of_shortExact {S : ShortComplex Y.Modules} (h : S.ShortExact)
    (x : Y) (h₂ : Module.Flat (Y.presheaf.stalk x) (S.X₂.presheaf.stalk x))
    (h₃ : Module.Flat (Y.presheaf.stalk x) (S.X₃.presheaf.stalk x)) :
    Module.Flat (Y.presheaf.stalk x) (S.X₁.presheaf.stalk x) := by
  have := h.mono_f
  have := h.epi_g
  exact (exact_stalkₗ_of_exact h.exact x).flat_left_of_injective_of_surjective
    (S.f.stalkₗ_injective_of_mono x) (S.g.stalkₗ_surjective_of_epi x)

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
