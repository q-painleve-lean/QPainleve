/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Criterion
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.One

/-! # The direct image line of a family of point sheaves -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

variable (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

include hM

/-- An invertible direct image is equivalent to relative flatness and
one-dimensional geometric fibre direct images on finite support. -/
theorem isInvertible_pushforward_iff :
    isInvertible S ((pushforward f).obj M) ↔
      M.IsFlatOver f ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
          isInvertible _ ((pushforward (Limits.pullback.snd f g)).obj
            ((pullback (Limits.pullback.fst f g)).obj M)) := by
  simpa only [exists_fixedRank_one_iff_isInvertible] using
    (exists_fixedRank_pushforward_iff f M hM 1)

/-- For a family with geometric fibres given by lines on sections,
relative flatness is exactly the missing condition for the direct
image to be a line bundle. No choice of a global section is needed. -/
theorem isInvertible_pushforward_iff_flat_of_geometric_graph_lines
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ∃ (σ : SplitEpi (Limits.pullback.snd f g)) (L : InvertibleSheaf (Spec (.of K))),
        Nonempty ((pullback (Limits.pullback.fst f g)).obj M ≅
          (pushforward σ.section_).obj L.obj)) :
    isInvertible S ((pushforward f).obj M) ↔ M.IsFlatOver f := by
  rw [isInvertible_pushforward_iff f M hM]
  refine and_iff_left ?_
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := h K g
  let e' := (pushforward (Limits.pullback.snd f g)).mapIso e ≪≫
    (pushforwardComp σ.section_ (Limits.pullback.snd f g)).app L.obj ≪≫
    (pushforwardCongr σ.id).app L.obj ≪≫ (pushforwardId _).app L.obj
  exact (isInvertible _).prop_of_iso e'.symm L.property

end AlgebraicGeometry.Scheme.Modules
