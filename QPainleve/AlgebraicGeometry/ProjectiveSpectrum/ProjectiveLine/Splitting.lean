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
/-- A fiberwise nonzero maximal twist in a rank-two bundle on `ℙ¹` is a direct
summand. The other summand is a twist of at most the same degree, and the splitting
identifies the given map with the first summand inclusion. -/
theorem exists_iso_biprod_twistingSheaf_of_maximal
    (E : FiniteLocallyFreeSheaf.FixedRank P 2) {a : ℤ} (i : 𝒪(a) ⟶ E.obj.obj)
    (hi : ∀ x : P, (Scheme.Modules.pullback ((projectiveLine k).fromSpecResidueField x)).map i ≠ 0)
    (hmax : ∀ b : ℤ, a < b → ∀ f : 𝒪(b) ⟶ E.obj.obj, f = 0) :
    ∃ (b : ℤ) (e : E.obj.obj ≅ 𝒪(a) ⊞ 𝒪(b)), b ≤ a ∧ i ≫ e.hom = biprod.inl := by
  obtain ⟨d, e, _, hd, he⟩ :=
    exists_iso_biproduct_twistingSheaf_of_maximal (n := 1) E i hi (hmax _ (by omega))
  let t := biproductUniqueIso (fun j ↦ 𝒪(d j))
  refine ⟨d default, e ≪≫ biprod.mapIso (Iso.refl _) t, hd _, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, he, biprod.mapIso_hom,
    biprod.inl_map, Iso.refl_hom, Category.id_comp]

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
