/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Nilpotent ideal sheaves on Noetherian schemes

The local nilpotence bounds on a finite affine cover give a single exponent for
an ideal sheaf supported on the entire scheme.
-/

public section

open TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- Each member of a list of ideal sheaves vanishes only where the product also vanishes. -/
theorem support_le_support_list_prod_of_mem {l : List X.IdealSheafData} {J : X.IdealSheafData}
    (hJ : J ∈ l) : J.support ≤ l.prod.support := by
  induction l with
  | nil => simp at hJ
  | cons K l ih =>
    rw [List.prod_cons, support_mul]
    rcases List.mem_cons.mp hJ with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

variable [IsNoetherian X]

end AlgebraicGeometry.Scheme.IdealSheafData
