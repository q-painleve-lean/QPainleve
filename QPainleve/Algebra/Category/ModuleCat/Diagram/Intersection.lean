/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Largest
public import Mathlib.Algebra.Module.Submodule.Invariant

/-!
# Invariant submodules at a common vertex

Fix a diagram of modules and a vertex `w` that may have nontrivial loops.
When all maps from a vertex to `w` act through a chosen arrow followed
by a loop, one inverse image suffices to compute the largest lift there.
-/

public section

open CategoryTheory LinearMap

universe u

namespace CategoryTheory

variable {J R : Type*} [Category* J] [Ring R]
    {X Y : J ⥤ ModuleCat.{u} R} {w j : J}

/-- The range of a component of a natural transformation is stable under every loop. -/
theorem NatTrans.range_app_mem_invtSubmodule (i : Y ⟶ X) (g : w ⟶ w) :
    range (i.app w).hom ∈ Module.End.invtSubmodule (X.map g).hom :=
  (i.range_app_le_iInf_comap (w := w) le_rfl w).trans (iInf_le _ g)

namespace Functor

variable (X) (S : Submodule R (X.obj w))

/-- A subdiagram with full inverse images at the chosen vertices also
realizes the full inverse images of their ranges in the common module. -/
theorem range_map_eq_comap_of_range_app_eq (f : Y ⟶ X) [Mono (f.app w)]
    {k : J} (a : k ⟶ w)
    (h : range (f.app k).hom = (range (f.app w).hom).comap (X.map a).hom) :
    range (Y.map a).hom = (range (X.map a).hom).comap (f.app w).hom := by
  apply Submodule.map_injective_of_injective
    ((ModuleCat.mono_iff_injective (f.app w)).mp inferInstance)
  rw [← range_comp, ← ModuleCat.hom_comp, f.naturality, ModuleCat.hom_comp,
    range_comp, h, Submodule.map_comap_eq, Submodule.map_comap_eq, inf_comm]

/-- Along any edge through which all maps into the common module act,
the largest lift at the source is the inverse image of the lift at the target. -/
theorem iInf_comap_eq_comap_iInf {k : J} (p : j ⟶ k)
    (hp : ∀ f : j ⟶ w, ∃ g : k ⟶ w, X.map f = X.map p ≫ X.map g) :
    (⨅ f : j ⟶ w, S.comap (X.map f).hom) =
      (⨅ g : k ⟶ w, S.comap (X.map g).hom).comap (X.map p).hom := by
  refine le_antisymm (X.iInf_comap_le_comap_iInf S p) ?_
  rw [Submodule.comap_iInf]
  refine le_iInf fun f ↦ ?_
  obtain ⟨g, hg⟩ := hp f
  rw [hg, ModuleCat.hom_comp, Submodule.comap_comp]
  exact iInf_le _ g

/-- Submodules at a vertex stable under all endomorphisms of the vertex. -/
abbrev invariantSubmodules (w : J) :=
  {S : Submodule R (X.obj w) // ∀ g : w ⟶ w, S ∈ Module.End.invtSubmodule (X.map g).hom}

/-- Intersecting the inverse images under all loops recovers an invariant submodule. -/
theorem iInf_comap_eq_of_invariant (hs : ∀ g : w ⟶ w, S ∈ Module.End.invtSubmodule (X.map g).hom) :
    (⨅ g : w ⟶ w, S.comap (X.map g).hom) = S :=
  le_antisymm (X.iInf_comap_end_le S)
    (le_iInf fun g ↦ (Module.End.mem_invtSubmodule _).mp (hs g))

/-- A submodule of the common module occurs as the image of a subdiagram
if and only if it is invariant under every loop. The largest such subdiagram
is saturated along every edge through which all maps to `w` act. -/
theorem invariant_iff_exists_saturated_subdiagram :
    (∀ g : w ⟶ w, S ∈ Module.End.invtSubmodule (X.map g).hom) ↔
      ∃ (Y : J ⥤ ModuleCat.{u} R) (i : Y ⟶ X), Mono i ∧ range (i.app w).hom = S ∧
        (∀ (k l : J) (p : k ⟶ l), (∀ f : k ⟶ w, ∃ g : l ⟶ w, X.map f = X.map p ≫ X.map g) →
          range (i.app k).hom = (range (i.app l).hom).comap (X.map p).hom) ∧
        (∀ j, range (i.app j).hom = ⨅ f : j ⟶ w, S.comap (X.map f).hom) ∧
        ∀ (Z : J ⥤ ModuleCat.{u} R) (g : Z ⟶ X),
          (∃ h : Z ⟶ Y, h ≫ i = g) ↔ range (g.app w).hom ≤ S := by
  constructor
  · intro hs
    obtain ⟨Y, i, hi, he, hf⟩ := X.exists_largest_subdiagram w S
    refine ⟨Y, i, hi, ?_, ?_, he, hf⟩
    · exact (he w).trans (X.iInf_comap_eq_of_invariant S hs)
    · intro k l p hp
      rw [he, he, X.iInf_comap_eq_comap_iInf S p hp]
  · rintro ⟨Y, i, _, rfl, _⟩ g
    exact i.range_app_mem_invtSubmodule g

end Functor

end CategoryTheory
