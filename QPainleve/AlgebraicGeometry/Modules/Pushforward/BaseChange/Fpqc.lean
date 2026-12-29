/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.AffineSupport
import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport

/-! # Descent of fixed rank for direct images on affine support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {f : X ⟶ S} {I : Type v} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}

/-- A quasi-coherent direct image has rank `r` if and only if the
direct images on an fpqc cover have rank `r`, provided the base change
maps are invertible. No further condition on the individual arrows is needed. -/
theorem isVectorBundleOfRank_pushforward_iff_of_isIso_pushforwardBaseChange
    (w : ∀ i, CommSq (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    [∀ i, IsIso ((pushforwardBaseChange (w i)).app M)] (r : ℕ) :
    isVectorBundleOfRank S r ((pushforward f).obj M) ↔
      ∀ i, isVectorBundleOfRank (T i) r ((pushforward (q i)).obj ((pullback (p i)).obj M)) := by
  rw [isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology g hg]
  exact forall_congr' fun i ↦ (isVectorBundleOfRank _ _).prop_iff_of_iso
    (asIso ((pushforwardBaseChange (w i)).app M))

/-- On affine support over the base, descent of rank applies to any
choice of cartesian squares over an fpqc covering family. -/
theorem isVectorBundleOfRank_pushforward_iff_of_mem_fpqcTopology
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S)
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)] (r : ℕ) :
    isVectorBundleOfRank S r ((pushforward f).obj M) ↔
      ∀ i, isVectorBundleOfRank (T i) r ((pushforward (q i)).obj ((pullback (p i)).obj M)) := by
  let j := (M.annihilator hM).subschemeι
  let e : M ≅ (pushforward j).obj ((pullback j).obj M) :=
    asIso ((pullbackPushforwardAdjunction j).unit.app M)
  have := isQuasicoherent_pushforward_of_iso_pushforward f j e
  have (i : I) := isIso_pushforwardBaseChange_app_of_affine_support (H i) M hM
  exact isVectorBundleOfRank_pushforward_iff_of_isIso_pushforwardBaseChange
    (fun i ↦ (H i).toCommSq) hg M r

end AlgebraicGeometry.Scheme.Modules
