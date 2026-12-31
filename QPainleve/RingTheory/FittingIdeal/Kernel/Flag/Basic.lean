/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Family
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Inclusion
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
import QPainleve.RingTheory.FittingIdeal.Content

/-!
# Adding flag conditions to a presentation of a solution line

The source and target stages can belong to different modules at each
index. We allow any number of conditions, with projectivity only on the
target quotients of the flags. The flag conditions are tested on images
after extension, without flatness or an assumption on extending Hom.
-/

public section

open scoped TensorProduct
open Module TauCeti Submodule

universe u

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (d : M →ₗ[R] N) (b : ∀ i, M →ₗ[R] V i →ₗ[R] W i)
    (P : ∀ i, Submodule R (V i)) (Q : ∀ i, Submodule R (W i))
    [∀ i, Projective R (W i ⧸ Q i)] (S : Type u) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "D" => (Dual R M ⧸ (range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i)))
local notation "L" => ker (d.baseChange S)

/-- On the line locus, the equations are the entries of the images
of the source stages under evaluation against the kernel, taken modulo
the target stages. All images and quotients here are over the new base. -/
theorem map_fittingIdeal_sup_inclusionRelations [Module.Invertible S (S ⊗[R] C)] :
    Ideal.map (algebraMap R S) (fittingIdeal R D 0) =
      ⨆ i, ((map₂ ((b i).baseChange₂ S) L ((P i).baseChange S)).map
        ((Q i).baseChange S).mkQ).minorsIdeal 1 := by
  rw [iSup_inclusionRelations_eq_iSup_range_dualMap b Q (fun i ↦ (P i).subtype) (by simp),
    map_fittingIdeal_sup_iSup_range_dualMap, iSup_sigma]
  refine iSup_congr fun i ↦ ?_
  have h := map₂_baseChange₂_span_range (b i) (P i).subtype L
  simp only [coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq, span_eq] at h
  rw [h, ← quotientBaseChangeEquiv_comp_mkQ, Submodule.map_comp, minorsIdeal_map_equiv,
    Submodule.map_iSup, minorsIdeal_one_iSup]
  simp only [baseChange_comp, Submodule.map_comp, subtype_apply]

variable (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

include hd

/-- Adding the flag equations requires the original line to exist
and every solution to carry each extended stage into its target. -/
theorem fittingIdeal_sup_inclusionRelations_le_ker_iff :
    fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) ∧
        ∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) ≤ (Q i).baseChange S := by
  rw [fittingIdeal_range_dualMap_sup_le_ker_iff d _ S hd]
  refine and_congr_right fun _ ↦ ?_
  simp_rw [← forall_mem_inclusionRelations_baseChange_eq_zero_iff]
  have he (x : S ⊗[R] M) :
      (∀ φ ∈ ⨆ i, (b i).inclusionRelations (P i) (Q i), Module.Dual.baseChange S φ x = 0) ↔
        ∀ i, ∀ φ ∈ (b i).inclusionRelations (P i) (Q i), Module.Dual.baseChange S φ x = 0 :=
    iSup_le_iff (a := ker ((Module.Dual.baseChange S).flip x))
  simp_rw [he]
  exact ⟨fun h i x hx ↦ h x hx i, fun h x hx i ↦ h i x hx⟩

end LinearMap
