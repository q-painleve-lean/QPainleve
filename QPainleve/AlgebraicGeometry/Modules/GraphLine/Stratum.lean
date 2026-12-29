/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.ClosedModel
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Stratum

/-! # The graph-line stratum of a family with finite support

The rank-one stratum of the direct image represents graph lines.
All test schemes are allowed, and the rank condition includes the
zeroth Fitting ideal as an equation.
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

/-- A locally closed subscheme of the base classifying the changes
of base on which the family is a line on a closed section. -/
def graphLineStratum : Subobject S := by
  have hF := M.isQuasicoherent_and_isFiniteType_pushforward_of_finite_support f hM
  have := hF.1
  have := hF.2
  exact ((pushforward f).obj M).rankStratum
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 1

/-- Compute the rank-one stratum from the finite support assumption alone. -/
theorem graphLineStratum_def :
    let hF := M.isQuasicoherent_and_isFiniteType_pushforward_of_finite_support f hM
    letI := hF.1
    letI := hF.2
    f.graphLineStratum M hM = ((pushforward f).obj M).rankStratum
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 1 := by rfl

/-- Compute the graph stratum directly on the pushforward using any
witnesses to its quasi-coherence and finite generation. -/
theorem graphLineStratum_eq_rankStratum [((pushforward f).obj M).IsQuasicoherent]
    (hF : ∀ U : S.affineOpens, Module.Finite Γ(S, U) Γ((pushforward f).obj M, U)) :
    f.graphLineStratum M hM = ((pushforward f).obj M).rankStratum hF 1 := by rfl

instance isImmersion_graphLineStratum : IsImmersion (f.graphLineStratum M hM).arrow := by
  rw [graphLineStratum_def]
  infer_instance

/-- The locally closed subscheme depends only on the isomorphism class
of the family. -/
theorem graphLineStratum_congr {N : X.Modules} [N.IsQuasicoherent]
    (hN : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(N, U))
    [IsFinite ((N.annihilator hN).subschemeι ≫ f)] (e : M ≅ N) :
    f.graphLineStratum M hM = f.graphLineStratum N hN := by
  rw [graphLineStratum_def, graphLineStratum_def]
  refine @rankStratum_congr _ _ ?_ _ _ ?_ _ ?_ _
  exact (pushforward f).mapIso e

variable {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

/-- Universal property on any cartesian test square. Neither the sheaf
nor the test morphism has to be flat. -/
theorem graphLineStratum_factors_iff (H : IsPullback p q f g) :
    (f.graphLineStratum M hM).Factors g ↔ q.graphLineProperty ((pullback p).core.obj ⟨M⟩) := by
  rw [graphLineStratum_def, rankStratum_factors_iff, isVectorBundleOfRank_one,
    f.graphLineProperty_pullback_iff_of_affine_support ⟨M⟩ hM H]

/-- On the stratum itself, the pullback is a graph line. -/
theorem graphLineProperty_graphLineStratum :
    let j := (f.graphLineStratum M hM).arrow
    (Limits.pullback.snd f j).graphLineProperty
      ((pullback (Limits.pullback.fst f j)).core.obj ⟨M⟩) := by
  exact (f.graphLineStratum_factors_iff M hM (.of_hasPullback f _)).mp (Subobject.factors_self _)

/-- On any base change the pulled back stratum represents the
corresponding graph condition for the pulled back family. -/
theorem graphLineStratum_pullback (H : IsPullback p q f g) :
    letI := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
    let hP := fun U : Y.affineOpens ↦
      ((pullback p).obj M).finite_sections_of_isAffineOpen _ U.property
    letI := M.isFinite_annihilator_pullback_comp f hM H hP
    q.graphLineStratum ((pullback p).obj M) hP =
      (Subobject.pullback g).obj (f.graphLineStratum M hM) := by
  intro hP
  have := isIso_pushforwardBaseChange_app_of_affine_support H M hM
  rw [graphLineStratum_def, graphLineStratum_def, ← rankStratum_pullback]
  refine @rankStratum_congr _ _ ?_ _ _ ?_ _ ?_ _
  exact (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm

end AlgebraicGeometry.Scheme.Hom
