/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Stalk
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-! # Exhaustion by simultaneous intersections of sheaves -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
    {I J : Type*} [Finite I] [Preorder J] [IsDirectedOrder J] [Nonempty J]

/-- A directed union commutes with finite intersections of subsheaves.
No quasi-coherence or separatedness of the filtrations is required. -/
theorem iSup_iInf_eq_iInf_iSup_of_monotone {P : J → I → Subobject M} (h : Monotone P) :
    (⨆ j, ⨅ i, P j i) = ⨅ i, ⨆ j, P j i := by
  refine le_antisymm (iSup_iInf_le_iInf_iSup P) (le_iff_stalkSubmodule.mpr fun x ↦ ?_)
  simp only [stalkSubmodule_iInf, stalkSubmodule_iSup]
  exact (Submodule.iSup_iInf_eq_iInf_iSup_of_monotone
    (P := fun j i ↦ stalkSubmodule x (P j i))
    (fun _ _ e i ↦ monotone_stalkSubmodule x (h e i))).ge

variable {L : Type*} [Preorder L] {P : I → L → Subobject M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ l, P i l = ⊤)
    {c : J → I → L} (hc : Antitone c) (hb : ∀ i l, ∃ j, c j i ≤ l)

include ha he hc hb in
/-- Simultaneous intersections at a system of bounds coinitial in each coordinate
exhaust the ambient sheaf. -/
theorem iSup_iInf_eq_top_of_coinitial :
    (⨆ j, ⨅ i, P i (c j i)) = ⊤ := by
  have hm : Monotone fun j i ↦ P i (c j i) := fun _ _ e i ↦ ha i (hc e i)
  rw [iSup_iInf_eq_iInf_iSup_of_monotone hm, iInf_eq_top]
  intro i
  exact ((ha i).dual_left.iSup_comp_eq (s := fun j ↦ OrderDual.toDual (c j i))
    (fun l ↦ hb i l)).trans (he i)

end AlgebraicGeometry.Scheme.Modules
