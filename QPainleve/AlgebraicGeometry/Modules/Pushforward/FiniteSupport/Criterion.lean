/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Rank
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # The constant rank criterion for families with finite support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X}
    {g : S' ⟶ S} (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))

/-- A fixed rank presentation of the direct image pulls back along the
canonical comparison map. Only affineness of the support is used here. -/
theorem exists_fixedRank_pushforward_of_isPullback (H : IsPullback q f' f g)
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank S r) (e : E.obj.obj ≅ (pushforward f).obj M) :
    ∃ F : FiniteLocallyFreeSheaf.FixedRank S' r,
      Nonempty (F.obj.obj ≅ (pushforward f').obj ((pullback q).obj M)) := by
  have := isIso_pushforwardBaseChange_app_of_affine_support H M hM
  refine ⟨(FiniteLocallyFreeSheaf.FixedRank.pullback g).obj E, ⟨?_⟩⟩
  rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (pullback g).mapIso e ≪≫ asIso ((pushforwardBaseChange H.toCommSq).app M)

variable (f) [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

include hM in
/-- For finite support, the direct image has fixed rank r precisely when
the family is flat over the base and every geometric fibre direct image
has rank r. -/
theorem exists_fixedRank_pushforward_iff (r : ℕ) :
    (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
      Nonempty (E.obj.obj ≅ (pushforward f).obj M)) ↔
    M.IsFlatOver f ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        ∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r,
          Nonempty (E.obj.obj ≅ (pushforward (Limits.pullback.snd f g)).obj
            ((pullback (Limits.pullback.fst f g)).obj M)) := by
  refine ⟨?_, fun h ↦ exists_fixedRank_pushforward_of_finite_support f hM h.1 h.2⟩
  rintro ⟨E, ⟨e⟩⟩
  refine ⟨(isFlatOver_iff_pushforward_of_affine_support f M hM).mpr ?_, fun _ _ _ g ↦ ?_⟩
  · exact IsFlatOver.of_iso e (isFlatOver_of_isFiniteLocallyFree (𝟙 S) E.obj.property)
  · exact M.exists_fixedRank_pushforward_of_isPullback hM (.of_hasPullback f g) E e

end AlgebraicGeometry.Scheme.Modules
