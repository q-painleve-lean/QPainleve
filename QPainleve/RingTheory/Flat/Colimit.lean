/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Detecting flatness on a cofinal collection of stages

A filtered colimit of modules is flat if every stage maps to some flat stage.
Neither the ring nor the index category needs to live in the universe of the
modules. We only require that forgetting the module structure preserves this
particular colimit. For small filtered diagrams this is automatic.

The argument extends the equational-criterion proof of `Module.Flat.of_isColimit`
to independent universes and allows nonflat intermediate stages.
-/

public section

open CategoryTheory Limits

universe v

namespace CategoryTheory.Limits.IsColimit

section

variable {R : Type*} [Ring R] {J : Type*} [Category* J] [IsFiltered J]
  {D : J ⥤ ModuleCat.{v} R} [PreservesColimit D (forget (ModuleCat R))]
  {c : Cocone D}

/-- A finite family in the colimit satisfying a linear relation lifts to a
common stage at which the same relation already holds. -/
theorem exists_rep_relation (hc : IsColimit c)
    {ι : Type*} [Fintype ι] (f : ι → R) (x : ι → c.pt) (hx : ∑ i, f i • x i = 0) :
    ∃ (j : J) (y : ι → D.obj j), (∀ i, c.ι.app j (y i) = x i) ∧ ∑ i, f i • y i = 0 := by
  obtain ⟨k, z, hz⟩ := Concrete.isColimit_exists_rep_fin D hc x
  have he : c.ι.app k (∑ i, f i • z i) = c.ι.app k 0 := by
    simp [map_sum, hz, hx]
  obtain ⟨j, a, b, h⟩ := Concrete.isColimit_exists_of_rep_eq D hc _ _ he
  refine ⟨j, fun i ↦ D.map a (z i), fun i ↦ ?_, by simpa [map_sum] using h⟩
  rw [← ConcreteCategory.comp_apply, c.w, hz]

end

/-- A filtered colimit is flat if every stage admits a map to a flat stage. -/
theorem flat_of_cofinally_flat {R : Type*} [CommRing R]
    {J : Type*} [Category* J] [IsFiltered J] {D : J ⥤ ModuleCat.{v} R}
    [PreservesColimit D (forget (ModuleCat R))] {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, ∃ k, Nonempty (j ⟶ k) ∧ Module.Flat R (D.obj k)) :
    Module.Flat R c.pt := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hx ↦ ?_
  obtain ⟨j, y, hy, hr⟩ := hc.exists_rep_relation f x hx
  obtain ⟨k, ⟨a⟩, hk⟩ := h j
  have he : ∑ i, f i • D.map a (y i) = 0 := by
    simpa [map_sum] using congrArg (D.map a) hr
  obtain ⟨n, b, z, hb, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero he
  refine ⟨n, b, fun i ↦ c.ι.app k (z i), fun i ↦ ?_, hz⟩
  simpa [map_sum, ← ConcreteCategory.comp_apply, hy] using congrArg (c.ι.app k) (hb i)

end CategoryTheory.Limits.IsColimit
