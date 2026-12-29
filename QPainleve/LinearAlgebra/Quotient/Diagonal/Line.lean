/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import TauCeti.RingTheory.PicardGroup.RankOne

/-! # Rank one for the quotient diagonal -/

public section

namespace Submodule

variable {ι W R : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- Recognize the rank-one condition directly on the kernel of the map
to the product of quotients. -/
theorem hasDiagonalRank_one_iff_ker (P : ι → Submodule R W) :
    HasDiagonalRank P 1 ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ∧
        Module.Invertible R (LinearMap.ker (LinearMap.pi fun i ↦ (P i).mkQ)) := by
  rw [hasDiagonalRank_iff, ← Module.invertible_iff_rankAtStalk_eq_one]
  have h : LinearMap.ker (LinearMap.pi fun i ↦ (P i).mkQ) = ⨅ i, P i := by
    rw [LinearMap.ker_pi, iInf_congr fun i ↦ ker_mkQ (P i)]
  exact and_congr_right fun _ ↦
    (congrArg (fun U : Submodule R W ↦ Module.Invertible R U) h).symm.to_iff

end Submodule
