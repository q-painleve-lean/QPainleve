/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.BaseChange
import QPainleve.RingTheory.LaurentSeries.Rescale.Expansion
import QPainleve.RingTheory.Localization.Module.Separated
import TauCeti.LinearAlgebra.Span.ScalarTower
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Lattice slopes under coefficient extension

A generating horizontal map transports the witness for a slope by
taking the power series span of its image. Separatedness of the new
lattice follows from projectivity over the Laurent ring, without
Noetherianity or flatness of the change of coefficients.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti.LaurentSeries Submodule Function

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module S⟦X⟧ N] [Module S⸨X⸩ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    [Module R⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]
    {f : M →ₗ[R⸨X⸩] N} {s : ℚ}

private theorem fg_span_image (f : M →ₗ[R⸨X⸩] N) {P : Submodule R⟦X⟧ M} (hfg : P.FG) :
    (span S⟦X⟧ (f '' (P : Set M))).FG := by
  let := Module.compHom N (algebraMap R⟦X⟧ S⟦X⟧)
  have := IsScalarTower.of_compHom R⟦X⟧ S⟦X⟧ N
  have := IsScalarTower.to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  exact (hfg.map (f.restrictScalars R⟦X⟧)).span

private theorem span_image_unitX_zpow (f : M →ₗ[R⸨X⸩] N) (a : ℤ)
    (P : Submodule R⟦X⟧ M) :
    span S⟦X⟧ (f '' (↑((unitX : R⸨X⸩ˣ) ^ a • P) : Set M)) =
      (unitX : S⸨X⸩ˣ) ^ a • span S⟦X⟧ (f '' (P : Set M)) := by
  have he (x : M) : f ((unitX : R⸨X⸩ˣ) ^ a • x) = (unitX : S⸨X⸩ˣ) ^ a • f x := by
    have hu : Units.map (algebraMap R⸨X⸩ S⸨X⸩ : R⸨X⸩ →* S⸨X⸩) unitX = unitX := by
      rw [isScalarTower_iff_algebraMap_eq_mapRingHom.mp inferInstance]
      exact map_mapRingHom_unitX (algebraMap R S)
    rw [Units.smul_def, map_smul, ← algebraMap_smul S⸨X⸩, ← hu, ← map_zpow]
    rfl
  change span S⟦X⟧ (f '' ((unitX : R⸨X⸩ˣ) ^ a • (P : Set M))) = _
  rw [← Set.image_smul, Set.image_comm he, Set.image_smul, span_smul]
  rfl

variable {F : M → M} {G : N →+ N} {q : Sˣ}
    (h : HasLatticeSlope R F s) (hf : span S⸨X⸩ (Set.range f) = ⊤)
    (hG : ∀ c : S⸨X⸩, ∀ x, G (c • x) = rescale q c • G x)
    (he : Semiconj f F G)

include h hf hG he in
/-- A horizontal map whose image spans carries a slope to the target
as soon as the image spans of finite separated lattices remain separated. -/
theorem of_span_range_eq_top_of_isHausdorff
    (hh : ∀ P : Submodule R⟦X⟧ M, P.FG → span R⸨X⸩ (P : Set M) = ⊤ →
      IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) P →
      IsHausdorff (Ideal.span {(PowerSeries.X : S⟦X⟧)})
        (span S⟦X⟧ (f '' (P : Set M)))) :
    HasLatticeSlope S G s := by
  obtain ⟨P, m, a, hm, rfl, hfg, hsp, hsep, ht⟩ := hasLatticeSlope_iff.mp h
  have hQ := fg_span_image (S := S) f hfg
  refine of_rescale hm hQ (hh P hfg hsp hsep) ?_ hG ?_
  · rw [span_span_of_tower, ← span_image_span (S := S⸨X⸩) f, hsp, top_coe, Set.image_univ]
    exact hf
  · let g : N →ₛₗ[((rescale q).toRingEquiv : S⸨X⸩ →+* S⸨X⸩)] N :=
      { G with map_smul' := hG }
    let H (U : Set M) := (span S⟦X⟧ (f '' U) : Set N)
    have hc : Semiconj H (Set.image F) (Set.image G) := by
      intro U
      unfold H
      rw [Set.image_comm he]
      exact (image_span_powerSeries q g _).symm
    have hp := ht 0
    rw [zpow_zero, one_smul, zero_add] at hp
    have hQm := hc.iterate_right m (P : Set M)
    rw [← Set.image_iterate_eq, ← Set.image_iterate_eq, hp] at hQm
    exact hQm.symm.trans (congrArg SetLike.coe (span_image_unitX_zpow (S := S) f a P))

include h hf hG he in
/-- For projective targets over the Laurent ring, no further separation
hypothesis is needed. The map only has to generate the target. -/
theorem of_span_range_eq_top [Module.Projective S⸨X⸩ N] :
    HasLatticeSlope S G s := by
  refine h.of_span_range_eq_top_of_isHausdorff hf hG he fun P hP _ _ ↦ ?_
  exact (fg_span_image (S := S) f hP).isHausdorff_of_projective_localization (A := S⸨X⸩) _
    (Submonoid.powers (PowerSeries.X : S⟦X⟧))

section

variable [Module R M] [Module S N] [IsScalarTower S S⸨X⸩ N]
    {p : Rˣ} {T : M ≃ₗ[R] M}

/-- The unique coefficient extension of a rescaled operator on a
projective Laurent module carries the same slope, including when
the new coefficient ring has nilpotents. -/
theorem existsUnique_rescale_of_isBaseChange [Module.Projective R⸨X⸩ M]
    (hs : HasLatticeSlope R T s) (hb : IsBaseChange S⸨X⸩ f)
    (ht : ∀ c : R⸨X⸩, ∀ x, T (c • x) = rescale p c • T x) :
    ∃! U : N ≃ₗ[S] N, (∀ c : S⸨X⸩, ∀ y, U (c • y) =
      rescale (Units.map (algebraMap R S : R →* S) p) c • U y) ∧
        (∀ x, f (T x) = U (f x)) ∧ HasLatticeSlope S U s := by
  obtain ⟨U, ⟨hu, hc⟩, huniq⟩ := hb.existsUnique_rescale ht
  have : Module.Projective S⸨X⸩ N := Module.Projective.of_equiv hb.equiv
  refine ⟨U, ⟨hu, hc, ?_⟩, fun V hV ↦ huniq V ⟨hV.1, hV.2.1⟩⟩
  exact hs.of_span_range_eq_top (G := U.toLinearMap.toAddMonoidHom) hb.span_range_eq_top hu hc

end

end QPainleve.LaurentSeries.HasLatticeSlope
