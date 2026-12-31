/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Invertible
import TauCeti.RingTheory.PicardGroup.Contraction
import TauCeti.RingTheory.Ideal.Colon
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic

/-!
# Content of submodules and quotients of lines

On a base where a module becomes invertible, the zeroth Fitting
ideal of a finite quotient consists of the entries of the new relations.
The original module need not be invertible or flat.
-/

public section

open scoped TensorProduct
open Module TauCeti

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Content takes arbitrary sums of submodules to sums of ideals. -/
theorem minorsIdeal_one_iSup {ι : Sort*} (P : ι → Submodule R M) :
    (⨆ i, P i).minorsIdeal 1 = ⨆ i, (P i).minorsIdeal 1 := by
  apply eq_of_forall_ge_iff
  intro I
  rw [minorsIdeal_one_le_iff, iSup_le_iff]
  simp_rw [minorsIdeal_one_le_iff]
  change (∀ φ : Dual R M, (⨆ i, P i) ≤ Submodule.comap φ I) ↔ _
  simp_rw [iSup_le_iff]
  exact ⟨fun h i φ _ hx ↦ h φ i hx, fun h φ i x hx ↦ h i φ x hx⟩

/-- The content of a submodule of a line is the annihilator of its quotient. -/
theorem minorsIdeal_one_eq_annihilator_quotient_of_invertible [Module.Invertible R M]
    (P : Submodule R M) :
    P.minorsIdeal 1 = Module.annihilator R (M ⧸ P) := by
  refine le_antisymm (minorsIdeal_one_le_iff.mpr fun φ x hx ↦ ?_) fun r hr ↦ ?_
  · rw [mem_annihilator_quotient_iff]
    intro y
    rw [Module.Invertible.apply_smul_comm]
    exact P.smul_mem _ hx
  · obtain ⟨s, hs⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := R) (M := M)
    have h : r = ∑ q ∈ s, q.1 (r • q.2) := by
      simp only [_root_.map_smul, smul_eq_mul, ← Finset.mul_sum, hs, mul_one]
    rw [h]
    exact Ideal.sum_mem _ fun q _ ↦
      q.1.apply_mem_minorsIdeal_one (mem_annihilator_quotient_iff.mp hr q.2)

/-- The zeroth Fitting ideal of a quotient of a line is the content
of the relation submodule, with no finiteness assumption on the relations. -/
theorem fittingIdeal_quotient_of_invertible [Module.Invertible R M] (P : Submodule R M) :
    fittingIdeal R (M ⧸ P) 0 = P.minorsIdeal 1 := by
  rw [minorsIdeal_one_eq_annihilator_quotient_of_invertible]
  apply fittingIdeal_zero_eq_annihilator_of_fittingIdeal_one_eq_top
  have h := invertible_iff_fittingIdeal.mp (inferInstance : Module.Invertible R M)
  exact top_unique (h.1.ge.trans
    (fittingIdeal_le_of_surjective P.mkQ_surjective 1))

/-- After any extension making the original module a line, compute
the Fitting ideal of its quotient on the extended image of the relations. -/
theorem map_fittingIdeal_quotient_of_invertible (P : Submodule R M)
    [Module.Finite R (M ⧸ P)] (S : Type*) [CommRing S] [Algebra R S]
    [Module.Invertible S (S ⊗[R] M)] :
    Ideal.map (algebraMap R S) (fittingIdeal R (M ⧸ P) 0) = (P.baseChange S).minorsIdeal 1 := by
  rw [← fittingIdeal_baseChange, fittingIdeal_congr (quotientBaseChangeEquiv S P),
    fittingIdeal_quotient_of_invertible]

end Submodule
