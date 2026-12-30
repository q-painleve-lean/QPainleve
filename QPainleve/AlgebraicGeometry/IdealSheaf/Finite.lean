/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Rank and emptiness of a finite closed subscheme
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A finite subscheme over a field has rank zero exactly when it is empty. -/
theorem finrank_subschemeι_comp_eq_zero_iff (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (I : X.IdealSheafData)
    [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (s : Spec (.of k)) :
    (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s = 0 ↔ I = ⊤ := by
  rw [Scheme.Hom.finrank_eq_zero_iff_notMem_range, ← I.isEmpty_subscheme_iff_eq_top]
  exact ⟨fun h ↦ ⟨fun p ↦ h ⟨p, Subsingleton.elim _ _⟩⟩, fun h ⟨p, _⟩ ↦ isEmptyElim p⟩

end AlgebraicGeometry.Scheme.IdealSheafData
