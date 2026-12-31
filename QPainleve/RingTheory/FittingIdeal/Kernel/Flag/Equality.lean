/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Evaluation
public import QPainleve.RingTheory.LocalProperties.Fiber.Bilinear
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Kernel
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Transport
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
import QPainleve.RingTheory.FittingIdeal.Kernel.Uniqueness
import QPainleve.RingTheory.Pure.Basic
import TauCeti.RingTheory.PicardGroup.Contraction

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

open TensorProduct.AlgebraTensorModule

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
  have := d.invertible_ker_baseChange_of_geometric S hd h
  refine map₂_eq_of_exists_of_le (b.baseChange₂ S) (P.baseChange S) (Q.baseChange S) hi L ?_ hle
  intro m _ K _ _ _ _ _
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  rw [← (d.baseChange S).ker_baseChange_of_projective_dual_coker K]
  have := Module.Invertible.nontrivial K (K ⊗[S] L)
  have := ((d.baseChange S).kerBaseChangeEquivOfProjectiveDualCoker K).injective.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : ker ((d.baseChange S).baseChange K))
  let e := cancelBaseChange R S K K M
  have hmem : e x ∈ ker (d.baseChange K) := by
    rw [← d.map_cancelBaseChange_ker_baseChange_baseChange S K]
    exact ⟨_, x.property, rfl⟩
  obtain ⟨hinj, hr⟩ := hb K _ hmem (e.map_ne_zero_iff.mpr (by simpa using hx))
  let eP := (cancelBaseChange R S K K V).ofSubmodules _ _
    (map_cancelBaseChange_baseChange_baseChange (K := S) P K)
  let eQ := (cancelBaseChange R S K K W).ofSubmodules _ _
    (map_cancelBaseChange_baseChange_baseChange (K := S) Q K)
  refine ⟨x, x.property, ?_, by rwa [eP.finrank_eq, eQ.finrank_eq]⟩
  intro y z hyz
  apply eP.injective
  apply hinj
  exact (b.baseChange₂_baseChange₂_apply (T := K) S x y).symm.trans
    ((congrArg (cancelBaseChange R S K K W) hyz).trans
      (b.baseChange₂_baseChange₂_apply (T := K) S x z))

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

private theorem forall_map₂_ker_baseChange_eq_iff_le
    (h : fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S)) :
    (∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) = (Q i).baseChange S) ↔
      ∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) ≤ (Q i).baseChange S := by
  refine ⟨fun he i ↦ (he i).le, fun hle i ↦ ?_⟩
  have := Projective.of_equiv (quotientBaseChangeEquiv S (Q i))
  exact d.map₂_ker_baseChange_eq_of_le S hd (b i) (P i) (Q i)
    (fun m _ ↦ (isPure_subtype_restrictScalars_of_flat_quotient
      ((Q i).baseChange S) (R := S)).lTensor_injective m.ResidueField) h
    (fun K _ _ _ _ _ x hx hn ↦ hb K x hx hn i) (hle i)

/-- Adding the inclusion relations cuts out exactly the locus on which
the solution line exists and identifies all the stages. Evaluations on
the different stages can take place in different ambient modules. -/
theorem fittingIdeal_sup_inclusionRelations_le_ker_iff_map₂_eq :
    fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) ∧
        ∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) = (Q i).baseChange S := by
  rw [fittingIdeal_sup_inclusionRelations_le_ker_iff d b P Q S hd]
  exact and_congr_right fun h ↦ (d.forall_map₂_ker_baseChange_eq_iff_le S hd b P Q hb h).symm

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
  exact d.forall_map₂_ker_baseChange_eq_iff_le S hd b P Q hb h

end Family

end LinearMap
