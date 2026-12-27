/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Grothendieck
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Splitting line bundle extensions on the projective line

In an extension of one line bundle by another, a maximal-degree map from a twist
into the middle term forces the quotient degree to be at most the subbundle degree.
A lift of the quotient's identity then gives the splitting. For the degree argument,
see [McKernan, Splitting type, Theorem 4.1](https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Autumn/206A/l_4.pdf).
Every rank-two bundle on the projective line consequently splits as two twisting
sheaves, as used in the classification of ruled surfaces.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

/-- Every rank-two vector bundle on the projective line over a field splits as
`𝒪(a) ⊞ 𝒪(b)` with `b ≤ a`. -/
theorem exists_iso_biprod_twistingSheaf (E : FiniteLocallyFreeSheaf.FixedRank P 2) :
    ∃ (a b : ℤ), b ≤ a ∧ Nonempty (E.obj.obj ≅ 𝒪(a) ⊞ 𝒪(b)) := by
  obtain ⟨d, hd, ⟨e⟩⟩ := exists_iso_biproduct_twistingSheaf E
  let F := fun o : Option (Fin 1) ↦ 𝒪(d (o.elim 0 Fin.succ))
  let t := biproduct.whiskerEquiv (f := fun j ↦ 𝒪(d j)) (g := F) (finSuccEquiv 1)
    (Fin.cases (Iso.refl _) fun _ ↦ Iso.refl _)
  exact ⟨d 0, d 1, hd (by decide), ⟨e ≪≫ t ≪≫ TauCeti.biproductOptionIso F ≪≫
    biprod.mapIso (Iso.refl _) (biproductUniqueIso _)⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
