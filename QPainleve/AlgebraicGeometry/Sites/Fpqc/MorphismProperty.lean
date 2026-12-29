/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover

/-! # Descent of morphism properties along fpqc covering sieves -/

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Cover

/-- The coproduct of the members of an fpqc cover is a single fpqc cover,
even when the coproduct map need not be quasi-compact. -/
theorem isFpqcCover_sigmaDesc {S : Scheme.{u}}
    (𝒰 : Scheme.Cover.{v} (propQCPrecoverage @Flat) S) [Small.{u} 𝒰.I₀] :
    IsFpqcCover (Sigma.desc 𝒰.f) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  let Q : MorphismProperty Scheme.{u} := @Flat
  let V : Scheme.Cover.{v} (propQCPrecoverage Q) S := 𝒰
  refine ⟨IsZariskiLocalAtSource.sigmaDesc V.forgetQc.map_prop,
    .sigmaDesc_of_union_range_eq_univ V.forgetQc.iUnion_range, ?_⟩
  exact QuasiCompactCover.of_hom (𝒱 := V.forgetQc.toPreZeroHypercover)
    ⟨fun _ ↦ default, fun i ↦ Sigma.ι V.X i, fun _ ↦ Sigma.ι_comp_desc _ _⟩

end AlgebraicGeometry.Scheme.Cover

namespace CategoryTheory.MorphismProperty

variable {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong @IsFpqcCover] {X S : Scheme.{u}} (f : X ⟶ S)

/-- Descent along single fpqc covers and Zariski locality on the target
suffice for descent from every fpqc covering sieve. -/
theorem of_pullback_snd_of_mem_fpqcTopology {R : Sieve S} (hR : R ∈ Scheme.fpqcTopology S)
    (h : ∀ ⦃U : Scheme.{u}⦄ (g : U ⟶ S), R g → P (pullback.snd f g)) : P f := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨Q, hQ, hle⟩ := hR
  let A : MorphismProperty Scheme.{u} := @Flat
  obtain ⟨𝒲, rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover (J := Scheme.propQCPrecoverage A)).mp hQ
  let 𝒰 : Scheme.Cover.{u} (Scheme.propQCPrecoverage A) S := 𝒲.restrictIndexOfSmall
  let q := Sigma.desc 𝒰.f
  refine of_pullback_snd_of_descendsAlong 𝒰.isFpqcCover_sigmaDesc
    (IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover 𝒰.X) fun i ↦ ?_)
  have H := (IsPullback.of_hasPullback (pullback.snd f q) (Sigma.ι 𝒰.X i)).paste_horiz
    (IsPullback.of_hasPullback f q)
  rw [show Sigma.ι 𝒰.X i ≫ q = 𝒰.f i from Sigma.ι_comp_desc _ _] at H
  have key : P (pullback.snd (pullback.snd f q) (Sigma.ι 𝒰.X i)) := by
    rw [← H.isoPullback_hom_snd, P.cancel_left_of_respectsIso]
    exact h (𝒰.f i) (hle _ _ (Presieve.ofArrows.mk
      (Precoverage.ZeroHypercover.Small.restrictFun.{u} 𝒲 i)))
  exact key

/-- Test a base-change-stable property on arbitrary cartesian squares over a family
generating an fpqc covering sieve. The family members need not be flat. -/
theorem iff_of_mem_fpqcTopology [P.IsStableUnderBaseChange] {I : Type*}
    {T Y : I → Scheme.{u}} {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S) :
    P f ↔ ∀ i, P (q i) := by
  refine ⟨fun hf i ↦ P.of_isPullback (H i) hf, fun h ↦
    of_pullback_snd_of_mem_fpqcTopology f hg ?_⟩
  intro U r hr
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff T g r).mp hr
  have K := (IsPullback.of_hasPullback (q i) a).paste_horiz (H i)
  rw [← K.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
  exact P.pullback_snd _ _ (h i)

end CategoryTheory.MorphismProperty
