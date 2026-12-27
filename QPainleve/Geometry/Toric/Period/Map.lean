/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map
public import TauCeti.Algebra.Group.FreeAbelianCharacter

/-!
# Signed periods and coefficient changes
-/

public noncomputable section

open Multiplicative TauCeti

universe u v

namespace TauCeti.SplitTorus

variable {N : Type v} [AddCommGroup N] {ι : Type*} [Fintype ι] (v : ι → N)
  {R : Type u} [CommRing R]

local notation "V" => Fintype.linearCombination ℤ v

variable (s t : ι → Rˣ)

/-- Equality of signed periods tests equality of center characters on the charge kernel. -/
theorem periodMap_eq_iff :
    periodMap v s = periodMap v t ↔
      ∀ a ∈ (V).toAddMonoidHom.ker,
        freeAbelianPiCharEquiv.symm s (ofAdd a) = freeAbelianPiCharEquiv.symm t (ofAdd a) := by
  rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, mul_right_inj]
  refine Iff.trans (b := relationCharHom v s = relationCharHom v t)
    ⟨fun h ↦ inv_injective h, congrArg Inv.inv⟩ ?_
  constructor
  · intro h a ha
    have heq := DFunLike.congr_fun h (ofAdd (⟨a, ha⟩ : (V).ker))
    simpa [torusCharacter_def] using heq
  · intro h
    apply MonoidHom.ext
    intro a
    simpa [torusCharacter_def] using h a.toAdd.val a.toAdd.property

/-- Period evaluation is compatible with every change of coefficients. -/
@[simp] theorem periodMap_map {S : Type*} [CommRing S] (f : R →+* S) :
    periodMap v (fun i ↦ Units.map f (t i)) =
      (Units.map (f : R →* S)).comp (periodMap v t) := by
  apply MonoidHom.ext
  intro a
  rw [MonoidHom.comp_apply, periodMap_apply, periodMap_apply]
  erw [map_torusCharacter f]
  simp [Units.map_neg]

end TauCeti.SplitTorus
