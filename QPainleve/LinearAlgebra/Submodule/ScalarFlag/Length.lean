/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-! # Dimensions of successive scalar factors -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {T : Module.End K M} {c : Fin n → K} {d : Fin n → ℕ} {L P : Submodule K M}
    {F : Fin (n + 1) → Submodule K M} (h : IsScalarFlag T c d L P F)

include h

/-- The dimension of a scalar factor over a field is its prescribed rank. -/
theorem finrank_subquotient (i : Fin n) :
    finrank K ((F i.succ).Subquotient (F i.castSucc)) = d i :=
  TauCeti.Module.finrank_eq_of_rankAtStalk_eq (funext (h.rank i))

end Submodule.IsScalarFlag
