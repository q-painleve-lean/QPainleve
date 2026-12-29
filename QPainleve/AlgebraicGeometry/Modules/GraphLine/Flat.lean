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

/-- The direct image recovers the line, without having to pick a section. -/
theorem isInvertible_pushforward (h : f.graphLineProperty M) :
    SheafOfModules.isInvertible S ((pushforward f).obj M.of) := by
  obtain ⟨_, _, _, hL⟩ := (f.graphLineProperty_iff M).mp h
  exact hL

/-- The affine support in the defining condition is automatically a
section, including when the ambient morphism is not separated. -/
theorem isIso_support (h : f.graphLineProperty M) [M.of.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U)) :
    IsIso ((M.of.annihilator hM).subschemeι ≫ f) := by
  obtain ⟨_, _, ha, hL⟩ := (f.graphLineProperty_iff M).mp h
  exact f.isIso_support_of_invertible_pushforward M.of hM hL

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
  rw [← isVectorBundleOfRank_one, isVectorBundleOfRank_iff] at hL
  exact he.mp (isFlatOver_of_isFiniteLocallyFree (𝟙 S) hL.choose)

end graphLineProperty

end AlgebraicGeometry.Scheme.Hom
