/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Evaluation
public import TauCeti.RingTheory.RingHom.FaithfullyFlat
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Pi
import QPainleve.RingTheory.FittingIdeal.Kernel.Surjective
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Generator
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Kernel
import Mathlib.RingTheory.Flat.Equalizer
import QPainleve.RingTheory.FittingIdeal.Kernel.Relations
import QPainleve.LinearAlgebra.Dual.Annihilator
import TauCeti.RingTheory.FittingIdeal.Determinant

/-! # The closed locus of locally isomorphic solutions

A finite principal cover on which actual solutions act by isomorphisms
exists exactly on the closed solution locus. Local parameters are taken in
the kernels recomputed on the opens, with no global generator required.
-/

public section

open Function Module TauCeti TensorProduct

universe u

section

open LinearMap

variable {R M N V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]

/-- Package isomorphisms on the members of a finite principal cover as a
single isomorphism over a faithfully flat finitely presented algebra. -/
theorem LinearMap.exists_fppf_bijective_baseChange₂_apply_of_exists_finset
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    (h : ∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s,
      ∃ x ∈ ker (d.baseChange (Localization.Away r)),
        Bijective (b.baseChange₂ (Localization.Away r) x)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra R T)
      (_ : IsScalarTower R S T), Module.FaithfullyFlat S T ∧ Algebra.FinitePresentation S T ∧
        ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x) := by
  obtain ⟨s, hs, h⟩ := h
  let A : s → Type u := fun r ↦ Localization.Away r.val
  obtain ⟨hf, hp⟩ := AlgHom.faithfullyFlat_finitePresentation_pi_localizationAway S s hs
  refine ⟨∀ r, A r, inferInstance, inferInstance, inferInstance, inferInstance,
    RingHom.faithfullyFlat_algebraMap_iff.mp hf, RingHom.finitePresentation_algebraMap.mp hp,
    ?_⟩
  exact d.exists_bijective_baseChange₂_apply_pi A b fun r ↦ h r r.property

end

namespace LinearMap

variable {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (b.baseChange₂ K x))

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "Sol" => ker (d.baseChange S)
local notation "Eval" => LinearMap.comp (b.baseChange₂ S) (Submodule.subtype Sol)
local notation "I" => fittingIdeal R C 0

variable [Module.Finite S (S ⊗[R] V)] [Module.Finite S (S ⊗[R] W)]
    [Projective S (S ⊗[R] W)] [FaithfulSMul S (S ⊗[R] W)]

include hd hb

omit [FaithfulSMul S (S ⊗[R] W)] in
/-- Over the closed locus the evaluation becomes an actual isomorphism
on each member of some finite principal cover. -/
theorem exists_finset_bijective_baseChange₂_apply_of_fittingIdeal_le_ker
    (h : I ≤ RingHom.ker (algebraMap R S)) :
    ∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s,
      ∃ x ∈ ker (d.baseChange (Localization.Away r)),
        Bijective (b.baseChange₂ (Localization.Away r) x) := by
  have := d.invertible_ker_baseChange_of_geometric S hd h
  obtain ⟨s, hs, hb'⟩ := (Eval).exists_finset_bijective_baseChange₂_apply_of_bijective_lift
    (d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h)
  refine ⟨s, hs, fun r hr ↦ ?_⟩
  exact (d.exists_bijective_baseChange₂_apply_ker_iff b S (Localization.Away r)
    (ker_baseChange _ _)).mp (hb' r hr)

/-- A faithfully flat finitely presented algebra with an isomorphism as
solution exists exactly when the test algebra kills the Fitting ideal. -/
theorem exists_fppf_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker :
    (∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra R T)
      (_ : IsScalarTower R S T), Module.FaithfullyFlat S T ∧ Algebra.FinitePresentation S T ∧
        ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x)) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  constructor
  · rintro ⟨T, _, _, _, _, _, _, x, hx, hb'⟩
    apply d.fittingIdeal_coker_dualMap_le_ker_of_surjective_of_faithfullyFlat
      S T (TensorProduct.lift ((b.baseChange₂ T).comp (ker (d.baseChange T)).subtype))
    exact surjective_lift_of_surjective_apply _ (x := ⟨x, hx⟩) hb'.2
  · intro h
    exact d.exists_fppf_bijective_baseChange₂_apply_of_exists_finset b S
      (d.exists_finset_bijective_baseChange₂_apply_of_fittingIdeal_le_ker b S hd hb h)

/-- Over any test algebra with faithful target, a finite principal cover
admitting actual isomorphisms exists exactly when the test algebra kills
the zeroth Fitting ideal of the dual cokernel. -/
theorem exists_finset_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker :
    (∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s,
      ∃ x ∈ ker (d.baseChange (Localization.Away r)),
        Bijective (b.baseChange₂ (Localization.Away r) x)) ↔ I ≤ RingHom.ker (algebraMap R S) := by
  exact ⟨fun h ↦ (d.exists_fppf_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker b S hd hb).mp
    (d.exists_fppf_bijective_baseChange₂_apply_of_exists_finset b S h),
    d.exists_finset_bijective_baseChange₂_apply_of_fittingIdeal_le_ker b S hd hb⟩

end LinearMap

/-! ## Additional relations

The extra equations need not be finite. A single surjective solution
over a faithful target forces the augmented ideal to vanish. In the
other direction, once this ideal vanishes, *every* solution of the
original equations satisfies the extra conditions after any further
base change. Thus one can use the original local trivializations.
-/

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (B : Submodule R (Dual R M))

local notation "I" => fittingIdeal R (Dual R M ⧸ (range d.dualMap ⊔ B)) 0

/-- A single surjective solution satisfying extra equations forces the
augmented Fitting ideal to vanish, without a bound on fibre dimensions. -/
theorem fittingIdeal_range_dualMap_sup_le_ker_of_surjective_apply
    (S T : Type*) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T]
    {V W : Type*} [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W]
    [Module S W] [IsScalarTower S T W] [FaithfulSMul S W]
    (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W) {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T))
    (hb : Surjective (b x)) (h : ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0) :
    I ≤ RingHom.ker (algebraMap R S) := by
  refine fittingIdeal_zero_le_annihilator.trans
    (Submodule.annihilator_quotient_dual_le_ker_of_surjective S ?_ b hb)
  change range d.dualMap ⊔ B ≤ ker ((Module.Dual.baseChange T).flip x)
  refine sup_le ?_ h
  rintro _ ⟨φ, rfl⟩
  rw [mem_ker, flip_apply, dualMap_apply', ← Module.Dual.baseChangeEvaluation_one_tmul,
    ← Module.Dual.baseChangeEvaluation_one_tmul_baseChange, mem_ker.mp hx, map_zero]

variable [Projective R N] (S : Type u) [CommRing S] [Algebra R S]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

include hd

/-- After imposing the augmented ideal, all solutions over any further
test algebra satisfy every extra equation. No flatness is required. -/
theorem baseChange_eq_zero_of_fittingIdeal_range_dualMap_sup_le_ker
    (h : I ≤ RingHom.ker (algebraMap R S))
    (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    ∀ x ∈ ker (d.baseChange T), ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0 := by
  have ht : I ≤ RingHom.ker (algebraMap R T) := by
    intro r hr
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R S T,
      RingHom.mem_ker.mp (h hr), map_zero]
  refine ((d.fittingIdeal_range_dualMap_sup_le_ker_iff B T ?_).mp ht).2
  apply (d.map_fittingIdeal_coker_dualMap_eq_top_iff T 1).mp
  rw [IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map,
    (d.map_fittingIdeal_coker_dualMap_eq_top_iff S 1).mpr hd, Ideal.map_top]

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (b : M →ₗ[R] V →ₗ[R] W)
    [Module.Finite S (S ⊗[R] V)] [Module.Finite S (S ⊗[R] W)]
    [Projective S (S ⊗[R] W)]
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (b.baseChange₂ K x))

include hb

/-- The augmented ideal cuts out existence of an isomorphism satisfying
the extra relations on a single fppf cover. -/
theorem exists_fppf_bijective_iff_fittingIdeal_range_dualMap_sup_le_ker
    [FaithfulSMul S (S ⊗[R] W)] :
    (∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra R T)
      (_ : IsScalarTower R S T), Module.FaithfullyFlat S T ∧ Algebra.FinitePresentation S T ∧
        ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x) ∧
          ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  constructor
  · rintro ⟨T, _, _, _, _, hf, _, x, hx, hi, he⟩
    have := Module.FaithfullyFlat.faithfulSMul_tensorProduct R S T W
    exact d.fittingIdeal_range_dualMap_sup_le_ker_of_surjective_apply B S T
      (b.baseChange₂ T) hx hi.2 he
  · intro h
    obtain ⟨T, rt, st, at', tower, hf, hp, x, hx, hi⟩ :=
      (d.exists_fppf_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker b S hd hb).mpr
        ((d.fittingIdeal_range_dualMap_sup_le_ker_iff B S hd).mp h).1
    exact ⟨T, rt, st, at', tower, hf, hp, x, hx, hi,
      d.baseChange_eq_zero_of_fittingIdeal_range_dualMap_sup_le_ker B S hd h T x hx⟩

end LinearMap
