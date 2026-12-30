/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Ample
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic

/-! # Ample line bundles on the top of a blowup tower -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ} (T : BlowupTower X n Y)
    [IsLocallyNoetherian X] {H : InvertibleSheaf X} (hH : (LineBundleClass.mk H).IsAmple)

include T hH in
/-- The top of a blowup tower over a locally Noetherian base carrying an ample
line bundle also carries an ample line bundle. -/
theorem exists_isAmple_top :
    ∃ L : InvertibleSheaf Y, (LineBundleClass.mk L).IsAmple := by
  induction T with
  | nil => exact ⟨H, hH⟩
  | snoc T I ih =>
    have := T.isLocallyNoetherian
    obtain ⟨L, hL⟩ := ih
    obtain ⟨k, hk⟩ := (I.eventually_isAmple_pullback_pow_mul_inv_blowupExceptionalClass hL).exists
    obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
      (LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk L) ^ k *
        I.blowupExceptionalClass⁻¹)
    exact ⟨M, hM.symm ▸ hk⟩

end TauCeti.AlgebraicGeometry.BlowupTower
