/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Exact.Restrict
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RingTheory.Flat.Extensions
import QPainleve.RingTheory.Flat.Directed

/-! # Exhaustive increasing filtrations shifted by an endomorphism -/

public section

namespace Module.Flat

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {W : ℕ → Submodule R M} {T : M →ₗ[R] M} {f : M →ₗ[R] N}

/-- Flatness of the initial step and of the shift cokernel propagates to
every step and hence to the exhaustive union. -/
theorem of_exhaustive_shift [Module.Flat R (W 0)] [Module.Flat R N]
    (hw : Monotone W) (hex : ⨆ i, W i = ⊤)
    (hs : ∀ i, (W (i + 1)).comap T = W i) (hi : Function.Injective T)
    (he : Function.Exact T f) (hf : Function.Surjective (f.comp (W 0).subtype)) :
    Module.Flat R M := by
  refine of_directed_iSup_eq_top hw.directed_le hex ?_
  intro i
  induction i with
  | zero => infer_instance
  | succ i ih =>
    apply (he.restrict_of_comap_eq (hs i)).flat_of_injective_of_surjective
    · exact LinearMap.injective_restrict hi _
    · intro y
      obtain ⟨x, hx⟩ := hf y
      exact ⟨⟨x, hw (Nat.zero_le _) x.prop⟩, hx⟩

end Module.Flat
