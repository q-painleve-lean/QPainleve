/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Interval
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Jet
public import QPainleve.RingTheory.FittingIdeal.Vanishing
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Length
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# The closed condition of carrying one cyclic flag into another

For a fixed map commuting with the chart variables, clear a pole of order
at most `b` and take jets to precision `b + 1`. The entries of the resulting
maps cut out, on test algebras where the target lattice stays embedded,
the simultaneous inclusions of the lattices and all their flag stages.
-/

public noncomputable section

open scoped Pointwise TensorProduct
open Submodule LinearMap

namespace QPainleve.ToricQConnection.HasCyclicFlag

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {r m n : ℕ} {a u v a' u' v' : ℤ} {p q : Rˣ} {z F : M ≃ₗ[R] M} {w G : N ≃ₗ[R] N}
    {L : Submodule R M} {P : Submodule R N}
    {C : Fin (r + 1) → Submodule R M} {D : Fin (r + 1) → Submodule R N}
    {t t' : Fin r → R} {d d' : Fin r → ℕ}
    (h : HasCyclicFlag p z F m a u v t d L C)

section

variable (g : HasCyclicFlag q w G n a' u' v' t' d' P D) (hn : 0 < n)
    {f : M →ₗ[R] N} (hf : Function.Semiconj f z w) {b : ℕ}
    (hb : L ≤ P.comap ((w ^ b).toLinearMap ∘ₗ f))

/-- The sum of the ideals of entries of the cleared jet maps, including
the map at the last stage, which tests the lattice inclusion. -/
def jetIdeal : Ideal R :=
  ⨆ i : Fin (r + 1),
    (clearedJetMap hf hb (h.flag.mem_Icc i).2 (g.variable_smul_le hn i)).range.minorsIdeal 1

/-- The jet ideal is the supremum of the individual stage ideals. -/
theorem jetIdeal_def :
    h.jetIdeal g hn hf hb = ⨆ i : Fin (r + 1),
      (clearedJetMap hf hb (h.flag.mem_Icc i).2 (g.variable_smul_le hn i)).range.minorsIdeal 1 := by
  rfl

/-- Membership amounts to a sum with one summand from each stage ideal. -/
theorem mem_jetIdeal_iff (x : R) :
    x ∈ h.jetIdeal g hn hf hb ↔
      ∃ y : ∀ i, (clearedJetMap hf hb (h.flag.mem_Icc i).2
        (g.variable_smul_le hn i)).range.minorsIdeal 1, ∑ i, (y i : R) = x := by
  rw [jetIdeal_def]
  simpa only [Finset.mem_univ, iSup_pos] using
    Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) (fun i ↦
      (clearedJetMap hf hb (h.flag.mem_Icc i).2 (g.variable_smul_le hn i)).range.minorsIdeal 1) x

/-- Finite generation holds over arbitrary coefficient rings. -/
theorem jetIdeal_fg : (h.jetIdeal g hn hf hb).FG := by
  rw [jetIdeal]
  refine Submodule.fg_iSup _ fun i ↦ ?_
  have hC := h.finite_projective_subquotient_variable i (Fin.last r) (b + 1)
  rw [h.flag.last] at hC
  obtain ⟨_, _⟩ := hC
  have hD := g.finite_projective_subquotient_variable (Fin.last r) i b
  rw [g.flag.last] at hD
  obtain ⟨_, _⟩ := hD
  exact (Submodule.fg_range _).minorsIdeal_one

/-- The jet ideal represents simultaneous inclusion, including over
nonflat test algebras whenever the target lattice stays embedded. -/
theorem jetIdeal_le_ker_iff {S : Type*} [CommRing S] [Algebra R S]
    (hi : Function.Injective (P.subtype.lTensor S)) :
    h.jetIdeal g hn hf hb ≤ RingHom.ker (algebraMap R S) ↔
      ∀ i, ((C i).baseChange S).map (f.baseChange S) ≤ (D i).baseChange S := by
  rw [jetIdeal_def, iSup_le_iff]
  apply forall_congr'
  intro i
  have hD := g.finite_projective_subquotient_variable (Fin.last r) i b
  rw [g.flag.last] at hD
  obtain ⟨_, _⟩ := hD
  have hle : w ^ b • D i ≤ P := (smul_mono_right _ (g.flag.mem_Icc i).2).trans
    (pow_smul_le ((g.variable_smul_le hn i).trans (g.flag.mem_Icc i).2) b)
  rw [minorsIdeal_one_range_le_ker_iff, baseChange_clearedJetMap_eq_zero_iff _ _ _ _ hi
    (by rw [inf_eq_right.mpr hle, inf_eq_right.mpr (baseChange_mono S hle)])]

/-- For a pure target lattice the ideal itself is independent of the
choice of pole bound. -/
theorem jetIdeal_eq_of_isPure (hp : P.subtype.IsPure) {k : ℕ}
    (hk : L ≤ P.comap ((w ^ k).toLinearMap ∘ₗ f)) :
    h.jetIdeal g hn hf hb = h.jetIdeal g hn hf hk := by
  have he (J : Ideal R) : h.jetIdeal g hn hf hb ≤ J ↔ h.jetIdeal g hn hf hk ≤ J := by
    have hi := hp.lTensor_injective (R ⧸ J)
    simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using
      (h.jetIdeal_le_ker_iff g hn hf hb hi).trans (h.jetIdeal_le_ker_iff g hn hf hk hi).symm
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end

variable (g : HasCyclicFlag q w G n a' u' v' t' d P D) (hn : 0 < n)
    {f : M →ₗ[R] N} (hf : Function.Semiconj f z w) {b : ℕ}
    (hb : L ≤ P.comap ((w ^ b).toLinearMap ∘ₗ f))

/-- On a fibre where the target lattice stays embedded, equal flag ranks and
equal finite colength in a common overmodule upgrade every inclusion to
an equality. The one-sided bound on colength suffices. -/
theorem jetIdeal_le_ker_iff_map_eq
    {S : Type*} [CommRing S] [Algebra R S]
    (hj : Function.Injective (P.subtype.lTensor S))
    {W : Submodule S (S ⊗[R] N)} (hu : P.baseChange S ≤ W)
    (hfin : Module.length S (W.Subquotient (P.baseChange S)) ≠ ⊤)
    (hlen : Module.length S (W.Subquotient ((L.baseChange S).map (f.baseChange S))) ≤
      Module.length S (W.Subquotient (P.baseChange S))) :
    h.jetIdeal g hn hf hb ≤ RingHom.ker (algebraMap R S) ↔
      ∀ i, ((C i).baseChange S).map (f.baseChange S) = (D i).baseChange S := by
  rw [h.jetIdeal_le_ker_iff g hn hf hb hj]
  refine ⟨fun hle ↦ ?_, fun he i ↦ (he i).le⟩
  have htop := hle (Fin.last r)
  rw [h.flag.last, g.flag.last] at htop
  have hp := eq_of_le_of_length_subquotient_le htop hu hfin hlen
  have H := g.flag.baseChange S (fun _ ↦ hj)
  refine Submodule.map_eq_of_map_last H.monotone hle (by rwa [h.flag.last, g.flag.last]) ?_
  intro i φ hs
  have := h.flag.finite i
  have := h.flag.projective i
  have := H.finite i
  have := H.projective i
  let π := Subquotient.baseChangeMap S (C i.succ) (C i.castSucc)
  have hπ := Subquotient.baseChangeMap_surjective S (C i.succ) (C i.castSucc)
  refine Function.Injective.of_comp_right (g := π) ?_ hπ
  refine (Module.bijective_of_surjective_of_rankAtStalk_eq (φ := φ ∘ₗ π)
    (hs.comp hπ) ?_).1
  intro m hm
  rw [Module.rankAtStalk_baseChange]
  exact (h.flag.rank i _).trans (H.rank i _).symm

end QPainleve.ToricQConnection.HasCyclicFlag
