/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.Limit
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Limit
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Model.Twist
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration

/-! # Models of fixed-rank vector bundles on projective lines -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type*) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

local notation "B(" s ")" => Algebra.adjoin R (s : Set A)
local notation "P" => projectiveLine A

/-- A globally generated vector bundle of constant rank on the projective
line over an algebra descends to a finitely generated subalgebra, with
the same rank. -/
theorem exists_pullback_iso_adjoin_of_generatingSections
    (E : FiniteLocallyFreeSheaf P) {r : ℕ} (hr : ∀ x, E.rank x = r)
    (σ : E.obj.GeneratingSections) [σ.IsFiniteType] :
    ∃ (s : Finset A) (V : FiniteLocallyFreeSheaf (projectiveLine B(s))),
      (∀ x, V.rank x = r) ∧ Nonempty ((pullback (baseChangeProjection B(s) A)).obj V.obj ≅
        E.obj) := by
  obtain ⟨I, _, _, D, p, ⟨hc⟩, _, _, _, h⟩ := exists_isLimit_adjoinFinset R A
  obtain ⟨i, W, hW, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_generatingSections E hr σ
  obtain ⟨s, a, ha⟩ := h i
  let V := (FiniteLocallyFreeSheaf.pullback a.hom).obj W
  refine ⟨s, V, fun x ↦ ?_, ⟨?_⟩⟩
  · dsimp only [V]
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hW]
  · dsimp only [V]
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (pullbackComp _ _).app W.obj ≪≫ (pullbackCongr ha).app W.obj ≪≫ e

local notation "𝒪(" T "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)) n

/-- A bundle of constant rank on a projective line has a model of that rank
over a finitely generated subalgebra. The coefficient extension of the model
recovers the original bundle, without a generation or degree condition. -/
theorem exists_pullback_iso_adjoin_of_isConstantRank
    (E : FiniteLocallyFreeSheaf P) {r : ℕ} (hr : ∀ x, E.rank x = r) :
    ∃ (s : Finset A) (V : FiniteLocallyFreeSheaf (projectiveLine B(s))),
      (∀ x, V.rank x = r) ∧ Nonempty ((pullback (baseChangeProjection B(s) A)).obj V.obj ≅
        E.obj) := by
  let F : FiniteLocallyFreeSheaf.FixedRank P r :=
    ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E r).mpr hr⟩
  obtain ⟨n, hn⟩ := (Proj.eventually_exists_generatingSections_tensor_twistingSheaf
    (coord A) (coord_mem A) (iSup_basicOpen_coord_eq_top A) E.obj).exists
  let L : InvertibleSheaf P := ⟨𝒪(A,(n : ℤ)), inferInstance⟩
  have hσ : ∃ σ : (F.twist L).obj.obj.GeneratingSections, σ.IsFiniteType := by
    rw [FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj]
    exact hn
  obtain ⟨σ, _⟩ := hσ
  obtain ⟨s, W, hW, ⟨e⟩⟩ := exists_pullback_iso_adjoin_of_generatingSections R A
    (F.twist L).obj (F.twist L).rank_apply σ
  rw [FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj] at e
  exact ⟨s, exists_pullback_iso_of_twist A (M := E.obj) W hW (n : ℤ) e⟩

end TauCeti.AlgebraicGeometry.projectiveLine
