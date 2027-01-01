/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Translation.Basic
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Translation.Kernel

/-!
# Translation inertia obstructs descent of a marked surface

For descent to the period space the comparison must be invariant under
inertia and make a cartesian square. Its restriction to the marked torus
detects each translating character by cancellation. The group algebra of the
quotient of characters by the charges detects the full diagonalizable
stabilizer, even when the stabilizer has only one geometric point.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve.CharacterTorus

namespace TauCeti.Toric.IsIntegralLattice

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

local notation "Chars" => (Multiplicative (N →+ ℤ) →* Rˣ)
local notation "T" => affineChart R hi (⊥ : PointedCone ℝ V)

/-- A translation fixing the image of the marked torus under both projections of
a cartesian square is the identity character. -/
theorem eq_one_of_affineChartTranslationIso_bot_of_isPullback {Y X B : Scheme.{u}}
    (j : T ⟶ Y) [Mono j] {χ : Chars} {p : Y ⟶ X}
    {q : Y ⟶ Spec (CommRingCat.of R)} {f : X ⟶ B} {g : Spec (CommRingCat.of R) ⟶ B}
    (hc : IsPullback p q f g) (hq : j ≫ q = Spec.algebraMap R (affineChartRing R hi ⊥))
    (ht : (hi.affineChartTranslationIso R ⊥ χ).hom ≫ j ≫ p = j ≫ p) : χ = 1 := by
  apply hi.affineChartTranslationIso_bot_injective R
  rw [affineChartTranslationIso_one]
  apply Iso.ext
  apply (cancel_mono j).mp
  rw [Iso.refl_hom, Category.id_comp]
  apply hc.hom_ext
  · rw [Category.assoc, ht]
  rw [Category.assoc, hq]
  exact HomIsOver.comp_over (S := Spec (.of R)) (f := (hi.affineChartTranslationIso R ⊥ χ).hom)

variable {A : Type*} [AddGroup A] (v : A →+ (N →+ ℤ))

local notation "S" => MonoidAlgebra R (Multiplicative (N →+ ℤ) ⧸ v.range.toSubgroup)
local notation "Tₛ" => affineChart S hi (⊥ : PointedCone ℝ V)

/-- When the charges span a proper subgroup, no comparison invariant under
all stabilizing translations on the torus marking can be a base change square.
It suffices to test over the coordinate ring of the diagonalizable stabilizer. -/
theorem not_isPullback_of_translation_inertia [Nontrivial R] (hv : ¬Function.Surjective v)
    {Y X B : Scheme.{u}} (j : Tₛ ⟶ Y) [Mono j]
    {p : Y ⟶ X} {q : Y ⟶ Spec (CommRingCat.of S)}
    {f : X ⟶ B} {g : Spec (CommRingCat.of S) ⟶ B}
    (hq : j ≫ q = Spec.algebraMap S (affineChartRing S hi ⊥))
    (h : ∀ χ : (v.toMultiplicative.compHom' (P := Sˣ)).ker,
      (hi.affineChartTranslationIso S ⊥ χ.val).hom ≫ j ≫ p = j ≫ p) : ¬IsPullback p q f g := by
  intro hc
  have := (nontrivial_translationKernel_iff v R).mpr hv
  obtain ⟨χ, hχ⟩ := exists_ne (1 : (v.toMultiplicative.compHom' (P := Sˣ)).ker)
  exact hχ (Subtype.ext (hi.eq_one_of_affineChartTranslationIso_bot_of_isPullback S j hc hq (h χ)))

end TauCeti.Toric.IsIntegralLattice
