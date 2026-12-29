/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.FiniteLocus
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Flatness and finite support of graph lines -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {M : Core X.Modules}

namespace graphLineProperty

/-- The support in every fibre is finite. -/
theorem finiteSupportLocus_eq_univ (h : f.graphLineProperty M) :
    M.of.finiteSupportLocus f = Set.univ := by
  obtain ⟨_, hM, -⟩ := (f.graphLineProperty_iff M).mp h
  have := h.isIso_support hM
  exact (M.of.isFinite_annihilator_comp_iff f hM).mp inferInstance

/-- The family itself is flat over the base, even for an arbitrary
closed section of an ambient morphism which need not be flat. -/
theorem isFlatOver (h : f.graphLineProperty M) : M.of.IsFlatOver f := by
  obtain ⟨_, hM, ha, hL⟩ := (f.graphLineProperty_iff M).mp h
  have he := isFlatOver_pushforward_iff_of_affine_support f M.of hM (𝟙 S)
  rw [Category.comp_id] at he
  exact he.mp (isFlatOver_of_isFiniteLocallyFree (𝟙 S)
    (S.isInvertible_le_isFiniteLocallyFree _ hL))

end graphLineProperty

end AlgebraicGeometry.Scheme.Hom
