/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk

/-! # Lifting sections through epimorphisms on a local scheme -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M N : Y.Modules}

/-- If a point has no proper open neighbourhood, sections of a quotient
over the scheme lift globally. This applies in particular to the closed
point of a local scheme. No quasicoherence hypothesis is needed. -/
theorem Hom.appTop_surjective_of_epi_of_neighborhood (p : M ⟶ N) [Epi p] (x : Y)
    (hx : ∀ U : Y.Opens, x ∈ U → U = ⊤) : Function.Surjective (p.app ⊤) := by
  intro s
  obtain ⟨v, hv⟩ := p.stalkₗ_surjective_of_epi x (N.presheaf.germ ⊤ x trivial s)
  obtain ⟨U, hU, m, rfl⟩ := M.presheaf.exists_germ_eq v
  obtain rfl := hx U hU
  refine ⟨m, ?_⟩
  rw [Hom.stalkₗ_germ] at hv
  obtain ⟨V, hV, i, j, he⟩ := N.presheaf.germ_eq x hU trivial _ _ hv
  obtain rfl := hx V hV
  rw [Subsingleton.elim i (𝟙 _), Subsingleton.elim j (𝟙 _)] at he
  simpa using he

end AlgebraicGeometry.Scheme.Modules
