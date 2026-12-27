/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Rank
import QPainleve.LinearAlgebra.BilinearForm.PlaneRoots
import QPainleve.LinearAlgebra.IntegralLattice.RadicalQuotient
import TauCeti.LinearAlgebra.Span.Basic

/-! # Nonzero root classes modulo a square-zero cycle -/

public section

open Submodule

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

namespace SquareZeroCycle

variable {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-- Even when the projected cycle has full rank it is proper. Otherwise
its saturation index would be one, forcing a one-component cycle and rank two. -/
theorem isotropicQuotientCycle_ne_top (hL : L.IsUnimodular) (hr : 2 < Module.finrank ℤ L) :
    C.isotropicQuotientCycle ≠ ⊤ := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  intro h
  have he := L.finrank_isotropicQuotient_add_two C.nullClass_ne_zero C.integralForm_nullClass_self
  have hc := C.finrank_isotropicQuotientCycle
  rw [h, finrank_top] at hc
  have hi := C.natCard_torsion_isotropicQuotientCycle
  rw [h, Nat.card_unique] at hi
  have hn := C.saturationIndex_sq_eq_of_finrank_eq hL (by omega)
  rw [← hi, one_pow] at hn
  omega

local notation "Q" => L.isotropicQuotient C.nullClass

/-- In a plane presentation, nonzero images of roots generate the quotient
by the boundary components. Norms use the original intersection sign. -/
theorem span_nonzero_root_classes_of_plane {ι : Type*} [DecidableEq ι]
    {H : L} {E : ι → L} (hgen : span ℤ (insert H (Set.range E)) = ⊤)
    (hH : L.integralForm H H = 1) (hHE : ∀ i, L.integralForm H (E i) = 0)
    (hE : ∀ i j, L.integralForm (E i) (E j) = if i = j then -1 else 0)
    (hdH : L.integralForm C.nullClass H = 3) (hd : ∀ i, L.integralForm C.nullClass (E i) = 1)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    span ℤ ((C.isotropicQuotientCycle.mkQ '' (Q).vectorsOfNorm (-2)) \ {0}) = ⊤ := by
  have hp := L.isSymm_integralForm.orthogonal_eq_span_roots_of_plane
    hgen hH hHE hE hdH hd hij hik hjk
  have hq : span ℤ ((Q).vectorsOfNorm (-2)) = ⊤ := by
    simpa only [Int.cast_neg, Int.cast_ofNat] using
      (span_vectorsOfNorm_radicalQuotient_restrict (L := L)
        (S := L.integralForm.orthogonal (ℤ ∙ C.nullClass)) (a := -2) (by
          simp only [LinearMap.BilinForm.mem_orthogonal_span_singleton_iff]
          exact hp))
  rw [span_sdiff_singleton_zero]
  exact Submodule.span_image_eq_top_of_surjective hq (mkQ_surjective _)

end SquareZeroCycle

end TauCeti.IntegralLattice
