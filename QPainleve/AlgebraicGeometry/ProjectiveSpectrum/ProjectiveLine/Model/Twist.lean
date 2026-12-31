/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-! # Untwisting vector bundle models on the projective line -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

local notation "𝒪(" T "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)) n

variable (A : Type u) [CommRing A]

local notation "P" => projectiveLine A

/-- A model of a twist gives a model of the original sheaf by tensoring
with the opposite twist before extending coefficients. -/
theorem nonempty_pullback_tensor_twistingSheaf_neg_iso_of_iso
    {B : Type u} [CommRing B] [Algebra B A] {M : (P).Modules}
    {N : (projectiveLine B).Modules} (n : ℤ)
    (e : (pullback (baseChangeProjection B A)).obj N ≅ M ⊗ 𝒪(A,n)) :
    Nonempty ((pullback (baseChangeProjection B A)).obj (N ⊗ 𝒪(B,-n)) ≅ M) := by
  let a := twistingSheafTensorIsoUnit A (add_neg_cancel n)
  exact ⟨pullbackTensorTwistingSheafIso B A N (-n) ≪≫
    (tensorRight 𝒪(A,-n)).mapIso e ≪≫ α_ M _ _ ≪≫ (tensorLeft M).mapIso a ≪≫ ρ_ M⟩

/-- Untwist a fixed-rank model without changing its rank. -/
theorem exists_pullback_iso_of_twist
    {B : Type u} [CommRing B] [Algebra B A] {M : (P).Modules}
    {r : ℕ} (W : FiniteLocallyFreeSheaf (projectiveLine B)) (hW : ∀ x, W.rank x = r)
    (n : ℤ) (e : (pullback (baseChangeProjection B A)).obj W.obj ≅ M ⊗ 𝒪(A,n)) :
    ∃ V : FiniteLocallyFreeSheaf (projectiveLine B), (∀ x, V.rank x = r) ∧
      Nonempty ((pullback (baseChangeProjection B A)).obj V.obj ≅ M) := by
  let G : FiniteLocallyFreeSheaf.FixedRank (projectiveLine B) r :=
    ⟨W, (FiniteLocallyFreeSheaf.isConstantRank_iff W r).mpr hW⟩
  let K : InvertibleSheaf (projectiveLine B) := ⟨𝒪(B,-n), inferInstance⟩
  refine ⟨(G.twist K).obj, (G.twist K).rank_apply, ?_⟩
  rw [FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj]
  exact nonempty_pullback_tensor_twistingSheaf_neg_iso_of_iso A n e

end TauCeti.AlgebraicGeometry.projectiveLine
