/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Intertwiner
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Scalar
import QPainleve.CategoryTheory.Linear.IsomorphismSubspace
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! # The geometric bound on horizontal solutions

For the dimension bound only the chosen space of solutions needs to be
linear over the constant field. When the shift is defined over that field,
all horizontal maps are proportional if any one is nonzero.
Properness makes the ambient bundle endomorphisms finite dimensional.
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {E F : RationalDifferenceConnection σ}
    (k : Type u) [Field k] [IsAlgClosed k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)
    (hE : E.HasNonpositiveInvariantDegrees k hX)
    (hF : F.HasNonpositiveInvariantDegrees k hX)
    (hr : E.bundle.rank (genericPoint X) ≤ F.bundle.rank (genericPoint X))
    (hd : 0 < degree k E.bundle) (hle : degree k F.bundle ≤ degree k E.bundle)

local notation "U" => forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)

include hE hF hr hd hle

omit [IsAlgClosed k] in
/-- A nonzero underlying regular map of connections satisfying the degree
bounds is an isomorphism of sheaves. -/
theorem isIso_map_of_ne_zero (g : E ⟶ F) (hg : (U).map g ≠ 0) :
    IsIso ((U).map g) := by
  have := isIso_of_hasNonpositiveInvariantDegrees k hX hE hF hr hd hle g
    (mt (U).map_eq_zero_iff.mpr hg)
  exact (U).map_isIso g

/-- For a shift over the constant field, every horizontal map is a
unique multiple of any fixed nonzero horizontal map. Taking the identity
gives scalarity of all horizontal endomorphisms. -/
theorem existsUnique_smul_eq_of_horizontal [σ.hom.IsOver (Spec (.of k))]
    (f : E ⟶ F) (hf : f ≠ 0) (g : E ⟶ F) : ∃! c : k, c • f.hom.hom.hom = g.hom.hom.hom := by
  have : Module.Finite k ((U).obj E ⟶ (U).obj E) :=
    Scheme.Modules.moduleFinite_hom_of_isProper k E.bundle.obj E.bundle.obj
  have hn : (U).map f ≠ 0 := mt (U).map_eq_zero_iff.mp hf
  have := isIso_map_of_ne_zero k hX hE hF hr hd hle f hn
  refine Linear.existsUnique_smul_eq_of_isIso_sub (k := k) hn ((U).map g) ?_
  intro c
  obtain ⟨f', he⟩ := exists_hom_eq_smul f c
  change (U).map f' = c • (U).map f at he
  rw [← he, ← (U).map_sub]
  exact isIso_map_of_ne_zero k hX hE hF hr hd hle _

/-- Over algebraically closed constants any linear system of regular
horizontal maps between the two connections has rank at most one. Further
linear conditions on the bundle maps, such as flag inclusions, are allowed. -/
theorem rank_le_one_of_horizontal
    (S : Submodule k (E.bundle.obj ⟶ F.bundle.obj))
    (hs : ∀ f ∈ S, ∃ g : E ⟶ F, g.hom.hom.hom = f) : Module.rank k S ≤ 1 := by
  have := Scheme.Modules.moduleFinite_hom_of_isProper k E.bundle.obj E.bundle.obj
  apply S.rank_le_one_of_isIso_of_ne_zero
  intro f hmem hf
  obtain ⟨g, rfl⟩ := hs f hmem
  exact isIso_map_of_ne_zero k hX hE hF hr hd hle g hf

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
