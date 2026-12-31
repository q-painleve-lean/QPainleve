/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Evaluation
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Kernel
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
import QPainleve.RingTheory.LocalProperties.Fiber.Geometric
import QPainleve.RingTheory.FittingIdeal.Kernel.Surjective
import QPainleve.RingTheory.FittingIdeal.Kernel.Uniqueness
import QPainleve.LinearAlgebra.TensorProduct.Basic
import QPainleve.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Equality of flag stages on the solution locus

On the locus where the original kernel is a line, the inclusion equations
identify the stages as soon as nonzero geometric solutions are injective
on the source stages and the target stages have no greater dimension.
Among the stages, only the targets must be finite over the test algebra.
-/

public section

open Function Module Submodule TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (S : Type u) [CommRing S] [Algebra R S]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "L" => ker (d.baseChange S)

section Stage

variable {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
    (b : M →ₗ[R] V →ₗ[R] W) (P : Submodule R V) (Q : Submodule R W)

include hd in
/-- On the line locus, an inclusion of stages is an equality if every
nonzero geometric solution is injective on the source stage and the target
stage has no greater dimension. Neither ambient module needs to be finite.
Dimensions refer to the images of the stages in the ambient fibres. -/
theorem map₂_ker_baseChange_eq_of_le
    [Module.Finite S (Q.baseChange S)]
    (hi : ∀ (m : Ideal S) [m.IsMaximal],
      Injective ((Q.baseChange S).subtype.lTensor m.ResidueField))
    (h : fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S))
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 →
        Injective ((b.baseChange₂ K x).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    (hle : map₂ (b.baseChange₂ S) L (P.baseChange S) ≤ Q.baseChange S) :
    map₂ (b.baseChange₂ S) L (P.baseChange S) = Q.baseChange S := by
  have := d.invertible_coker_dualMap_baseChange_of_geometric S hd h
  refine eq_of_le_of_baseChange_eq_geometric hle hi ?_
  intro K _ _ _
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  let e := AlgebraTensorModule.cancelBaseChange R S K K W
  have hi := d.map_cancelBaseChange_baseChange_map₂_ker b P
    ((d.baseChange S).ker_baseChange_of_projective_dual_coker K)
  have he := map_cancelBaseChange_baseChange_baseChange (K := S) Q K
  have hle' := Submodule.map_mono (f := e.toLinearMap) (baseChange_mono K hle)
  apply map_injective_of_injective (f := e.toLinearMap) e.injective
  rw [hi, he] at hle' ⊢
  have : Module.Finite K ((Q.baseChange S).baseChange K) := Module.Finite.range _
  have : Module.Finite K (Q.baseChange K) :=
    Module.Finite.equiv (e.ofSubmodules _ _ he)
  have hp : 0 < finrank K (ker (d.baseChange K)) := by
    rw [finrank_ker_baseChange_eq_finrank_coker_dualMap, ← fittingIdeal_map_eq_bot_iff_lt_finrank,
      IsScalarTower.algebraMap_eq R S K, ← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker _).mpr h,
      Ideal.map_bot]
  have := Module.nontrivial_of_finrank_pos hp
  obtain ⟨x, hx⟩ := exists_ne (0 : ker (d.baseChange K))
  obtain ⟨hinj, hr⟩ := hb K x x.property (by simpa using hx)
  have hm : (P.baseChange K).map (b.baseChange₂ K x) ≤
      map₂ (b.baseChange₂ K) (ker (d.baseChange K)) (P.baseChange K) := by
    rw [← map₂_span_singleton_eq_map]
    exact map₂_le_map₂_left ((span_singleton_le_iff_mem _ _).mpr x.property)
  refine le_antisymm hle' (le_trans ?_ hm)
  refine (Submodule.eq_of_le_of_finrank_le (hm.trans hle') ?_).ge
  rwa [← range_domRestrict, finrank_range_of_inj hinj]

include hd in
/-- A single solution acting surjectively at a faithful evaluation
identifies the stages it carries into one another. This applies over the
test algebra itself, including when it has nilpotents. -/
theorem map_baseChange₂_eq_of_surjective_eval_of_le
    {X Y : Type*} [AddCommMonoid X] [Module R X] [AddCommGroup Y] [Module R Y]
    (a : M →ₗ[R] X →ₗ[R] Y) [Module.Finite S (S ⊗[R] Y)]
    [FaithfulSMul S (S ⊗[R] Y)]
    [Module.Finite S (Q.baseChange S)]
    (hi : ∀ (m : Ideal S) [m.IsMaximal],
      Injective ((Q.baseChange S).subtype.lTensor m.ResidueField))
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 →
        Injective ((b.baseChange₂ K x).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    {x : S ⊗[R] M} (hx : x ∈ L) (hs : Surjective (a.baseChange₂ S x))
    (hle : (P.baseChange S).map (b.baseChange₂ S x) ≤ Q.baseChange S) :
    (P.baseChange S).map (b.baseChange₂ S x) = Q.baseChange S := by
  have h := d.fittingIdeal_coker_dualMap_le_ker_of_surjective_apply S S (a.baseChange₂ S) hx hs
  have := d.invertible_ker_baseChange_of_geometric S hd h
  let y : L := ⟨x, hx⟩
  have hg : span S {y} = ⊤ := by
    rw [span_singleton_eq_range, range_eq_top]
    refine surjective_of_lTensor_residueField_maximal (R := S) (M := S) (N := ↥L)
      (toSpanSingleton S ↥L y) ?_
    intro m _
    have ht : Nontrivial (m.ResidueField ⊗[S] (S ⊗[R] Y)) := by
      apply (mem_support_iff_nontrivial_residueField_tensorProduct
        (M := S ⊗[R] Y) (⟨m, inferInstance⟩ : PrimeSpectrum S)).mp
      rw [mem_support_iff_of_finite, annihilator_eq_bot.mpr inferInstance]
      exact bot_le
    have hn : (1 : m.ResidueField) ⊗ₜ[S] y ≠ 0 := by
      intro hz
      apply ne_zero_of_surjective (baseChange_surjective m.ResidueField hs)
      have he := congrArg (((a.baseChange₂ S).comp (L).subtype).baseChange₂ m.ResidueField) hz
      rw [baseChange₂_tmul, one_smul, map_zero] at he
      exact he
    change Surjective ((toSpanSingleton S ↥L y).baseChange m.ResidueField)
    rw [← range_eq_top, range_baseChange_toSpanSingleton]
    exact (finrank_eq_one_iff_of_ne_zero _ hn).mp (Module.Invertible.finrank_eq_one _ _)
  have he : span S {x} = L := by
    rw [← map_subtype_top L, ← hg, map_span_singleton]
    rfl
  rw [← map₂_span_singleton_eq_map, he] at hle ⊢
  exact d.map₂_ker_baseChange_eq_of_le S hd b P Q hi h hb hle

end Stage

section Family

variable {ι : Type*} {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (b : ∀ i, M →ₗ[R] V i →ₗ[R] W i) (P : ∀ i, Submodule R (V i)) (Q : ∀ i, Submodule R (W i))
    [∀ i, Projective R (W i ⧸ Q i)] [∀ i, Module.Finite S ((Q i).baseChange S)]
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 → ∀ i,
        Injective (((b i).baseChange₂ K x).domRestrict ((P i).baseChange K)) ∧
        finrank K ((Q i).baseChange K) ≤ finrank K ((P i).baseChange K))

local notation "D" => (Dual R M ⧸ (range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i)))

include hd hb

/-- Adding the inclusion relations cuts out exactly the locus on which
the solution line exists and identifies all the stages. Evaluations on
the different stages can take place in different ambient modules. -/
theorem fittingIdeal_sup_inclusionRelations_le_ker_iff_map₂_eq :
    fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) ∧
        ∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) = (Q i).baseChange S := by
  rw [fittingIdeal_sup_inclusionRelations_le_ker_iff d b P Q S hd]
  refine and_congr_right fun h ↦ ⟨fun hle i ↦ ?_, fun he i ↦ (he i).le⟩
  have := Projective.of_equiv (quotientBaseChangeEquiv S (Q i))
  exact d.map₂_ker_baseChange_eq_of_le S hd (b i) (P i) (Q i)
    (fun m _ ↦ (isPure_subtype_restrictScalars_of_flat_quotient
      ((Q i).baseChange S) (R := S)).lTensor_injective m.ResidueField) h
    (fun K _ _ _ _ _ x hx hn ↦ hb K x hx hn i) (hle i)

/-- The equalities persist over every further algebra, with the solution
module recomputed there. No geometric hypothesis in the larger universe
or flatness of the second extension is required. -/
theorem map₂_ker_baseChange_eq_of_fittingIdeal_sup_inclusionRelations_le_ker
    (h : fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S))
    (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (i : ι) :
    map₂ ((b i).baseChange₂ T) (ker (d.baseChange T)) ((P i).baseChange T) =
      (Q i).baseChange T := by
  obtain ⟨hc, he⟩ := (d.fittingIdeal_sup_inclusionRelations_le_ker_iff_map₂_eq S hd b P Q hb).mp h
  have := d.invertible_coker_dualMap_baseChange_of_geometric S hd hc
  rw [← d.map_cancelBaseChange_baseChange_map₂_ker (b i) (P i)
    ((d.baseChange S).ker_baseChange_of_projective_dual_coker T), he,
    map_cancelBaseChange_baseChange_baseChange]

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (a : M →ₗ[R] X →ₗ[R] Y) [Module.Finite S (S ⊗[R] X)] [Module.Finite S (S ⊗[R] Y)]
    [Projective S (S ⊗[R] Y)] [FaithfulSMul S (S ⊗[R] Y)]

/-- The augmented Fitting ideal detects the unique solution line which
acts by an isomorphism at one evaluation and identifies the flag stages
at the other evaluations. No generator of the line is needed. -/
theorem existsUnique_invertible_bijective_lift_map₂_eq_iff
    (ha : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 →
        Bijective (a.baseChange₂ K x)) :
    (∃! U : Submodule S (S ⊗[R] M), U ≤ L ∧ Module.Invertible S U ∧
      Bijective (TensorProduct.lift ((a.baseChange₂ S).comp U.subtype)) ∧
      ∀ i, map₂ ((b i).baseChange₂ S) U ((P i).baseChange S) = (Q i).baseChange S) ↔
      fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) := by
  rw [← existsUnique_invertible_bijective_lift_map₂_le_iff d a b P Q S hd ha]
  refine existsUnique_congr fun U ↦ and_congr_right fun hu ↦ and_congr_right fun _ ↦
    and_congr_right fun he ↦ ?_
  obtain rfl := d.eq_ker_baseChange_of_surjective_lift a S hd ha hu he.2
  have h := (d.bijective_lift_ker_baseChange_iff_fittingIdeal_le_ker a S hd ha).mp he
  refine ⟨fun he i ↦ (he i).le, fun hle ↦ ?_⟩
  have hf := (d.fittingIdeal_sup_inclusionRelations_le_ker_iff b P Q S hd).mpr ⟨h, hle⟩
  exact ((d.fittingIdeal_sup_inclusionRelations_le_ker_iff_map₂_eq S hd b P Q hb).mp hf).2

end Family

end LinearMap
