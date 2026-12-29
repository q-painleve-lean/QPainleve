/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TautologicalSequence
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-! # Rank induction using the tautological quotient -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles projectiveBundle FiniteLocallyFreeSheaf

universe u

/-- Induction on the rank of a vector bundle. It suffices to handle zero bundles,
extensions by a line bundle quotient, and descent along the projective bundle
projection in positive rank. -/
theorem FiniteLocallyFreeSheaf.induction_on_rank
    (P : ∀ {X : Scheme.{u}}, FiniteLocallyFreeSheaf X → ℕ → Prop)
    (zero : ∀ {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X), IsZero E.obj → P E 0)
    (step : ∀ {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {M : InvertibleSheaf X}
      {f : E.obj ⟶ F.obj} {g : F.obj ⟶ M.obj} {hz : f ≫ g = 0},
      (ShortComplex.mk f g hz).ShortExact → ∀ r, (∀ x, E.rank x = r) → P E r → P F (r + 1))
    (descend : ∀ {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (r : ℕ),
      (∀ x, E.rank x = r + 1) →
      P ((FiniteLocallyFreeSheaf.pullback (projection X E.obj)).obj E) (r + 1) → P E (r + 1))
    (E : FiniteLocallyFreeSheaf X) (r : ℕ) (h : ∀ x, E.rank x = r) : P E r := by
  induction r generalizing X with
  | zero => exact zero E ((isZero_obj_iff_forall_rank_eq_zero E).mpr h)
  | succ r ih =>
    let π := projection X E.obj
    let B : FiniteLocallyFreeSheaf (projectiveBundle X E.obj) :=
      ⟨kernel (universalQuotient X E.obj), isFiniteLocallyFree_kernel_universalQuotient E⟩
    let M := twistingSheaf X E.obj 1
    let F := (FiniteLocallyFreeSheaf.pullback π).obj E
    let e : (Scheme.Modules.pullback π).obj E.obj ≅ F.obj :=
      eqToIso (pullback_obj_obj π E).symm
    let g := universalQuotient X E.obj
    have hz : (kernel.ι g ≫ e.hom) ≫ (e.inv ≫ g) = 0 := by simp
    have hs : (ShortComplex.mk _ _ hz).ShortExact := by
      refine ShortComplex.shortExact_of_iso ?_ (shortExact_universalQuotient E.obj)
      exact ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [g]) (by simp [g])
    have hb (x : projectiveBundle X E.obj) : B.rank x = r := by
      have hh := rank_apply_of_shortExact (E := B) (F := F)
        (G := (InvertibleSheaf.toFiniteLocallyFree _).obj M) hs x
      rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply, show F.rank x = r + 1 from
        (rank_pullback_apply π E x).trans (h _)] at hh
      lia
    exact descend E r h (step (E := B) (F := F) (M := M) hs r hb (ih B hb))

end TauCeti.AlgebraicGeometry
