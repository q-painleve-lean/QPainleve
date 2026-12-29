/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # Stalk support in a short exact sequence -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The support of an extension is the union of the supports of its ends. -/
theorem stalkSupport_eq_union_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hs : S.ShortExact) : S.X₂.stalkSupport = S.X₁.stalkSupport ∪ S.X₃.stalkSupport := by
  have := hs.mono_f
  have := hs.epi_g
  ext x
  simp only [Set.mem_union, mem_stalkSupport]
  refine ⟨fun h ↦ ?_, Or.rec (fun hx ↦ S.f.setOf_nontrivial_stalk_subset_of_mono hx)
    (fun hx ↦ S.g.setOf_nontrivial_stalk_subset_of_epi hx)⟩
  by_contra! hz
  obtain ⟨h₁, h₃⟩ := hz
  obtain ⟨y, hy⟩ := exists_ne (0 : S.X₂.presheaf.stalk x)
  obtain ⟨z, rfl⟩ := (exact_stalkₗ_of_exact hs.exact x y).mp (Subsingleton.elim _ _)
  exact hy (by rw [Subsingleton.elim z 0, map_zero])

end AlgebraicGeometry.Scheme.Modules
