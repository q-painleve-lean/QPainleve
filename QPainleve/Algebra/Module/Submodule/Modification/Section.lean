/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.LinearAlgebra.TensorProduct.Koszul.Diff
import TauCeti.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.Algebra.Module.Submodule.Modification.Basic
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.Algebra.Module.Submodule.ChainDenominator
import TauCeti.Algebra.Module.Torsion.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-!
# Lattice modification by section quotients

A section supports a finite sequence of elementary modifications of either sign.
Each elementary quotient is projective over the base and killed by a
local parameter. Finiteness and projectivity pass from the upper lattice to the
lower lattice. Elementwise power bounds make the quotient torsion over the ambient ring.
-/

public section

namespace Submodule

open scoped Pointwise

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {t : A} {L N : Submodule A M} {k : ℕ}

/-- Projectivity passes to the kernel of a projective section quotient,
including for infinitely generated lattices. -/
theorem projective_of_section_quotient (L : Submodule A M)
    [Module.Projective A M] [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x : M, ∃ k : ℕ, t ^ k • x ∈ L) : Module.Projective A L := by
  have htor := (L.isTorsion'_quotient_iff (Submonoid.powers t)).mpr (by
    simpa only [Submonoid.mem_powers_iff, exists_exists_eq_and] using ht)
  have ht' := (isTorsion'_powers_iff t).mp htor
  exact TauCeti.projective_of_koszulDiff_injective
    (LinearMap.koszulDiff_injective_of_pow_smul_eq_zero hr.isSMulRegular_of_projective ht')
    (LinearMap.range_koszulDiff_of_section hs ht')

/-- A submodule of a finite projective module with projective section quotient is
again finite projective. This is the one-step negative modification. -/
theorem finite_projective_of_section_quotient (L : Submodule A M)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x : M, ∃ k : ℕ, t ^ k • x ∈ L) :
    Module.Finite A L ∧ Module.Projective A L := by
  have := projective_of_section_quotient L hr hs ht
  have htor := (L.isTorsion'_quotient_iff (Submonoid.powers t)).mpr (by
    simpa only [Submonoid.mem_powers_iff, exists_exists_eq_and] using ht)
  have hd := Submonoid.powers_le.mpr (isLeftRegular_iff_isRegular.mp hr).mem_nonZeroDivisors
  exact ⟨Module.Finite.of_projective_submodule_of_isTorsion_quotient L (htor.mono hd), ‹_›⟩

/-- A step between submodules in a common ambient space preserves finite
projectivity by testing just the section quotient. -/
theorem finite_projective_of_le_section {N L : Submodule A M} (h : N ≤ L)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Projective R (L ⧸ N.comap L.subtype)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x ∈ L, ∃ k : ℕ, t ^ k • x ∈ N) :
    Module.Finite A N ∧ Module.Projective A N := by
  have hg (x : L) : ∃ k : ℕ, t ^ k • x ∈ N.comap L.subtype := ht x x.property
  obtain ⟨hfin, hp⟩ := finite_projective_of_section_quotient _ hr hs hg
  have he := Submodule.comapSubtypeEquivOfLe h
  exact ⟨Module.Finite.equiv he, Module.Projective.of_equiv he⟩

/-- Descending elementary modifications give a finite projective modification
bounded below by the indicated parameter power. -/
theorem finite_projective_of_section_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, t • x ∈ L (i + 1))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L d ≤ L 0 ∧ t ^ d • L 0 ≤ L d := by
  have hb (x : M) (hx : x ∈ L 0) : t ^ d • x ∈ L d :=
    Submodule.pow_smul_mem_of_chain (m := d) (V := fun _ ↦ M)
      (fun j ↦ (L j.val).restrictScalars (⊤ : Subsemiring A)) (fun _ ↦ x)
      (fun _ ↦ LinearMap.id) t hx (fun _ ↦ rfl) (fun j ↦ ht j.val j.isLt) (Fin.last d)
  obtain ⟨hl, hp'⟩ := projective_subquotient_flag L d hle hp
  obtain ⟨hF, hP⟩ := finite_projective_of_le_section hl hr hs
    (fun x hx ↦ ⟨d, hb x hx⟩)
  exact ⟨hF, hP, isModificationAlong_span_singleton_iff.mpr ⟨d,
    hb, fun x hx ↦ (L 0).smul_mem _ (hl hx)⟩, hl,
    Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ hb _ hx⟩

/-- A positive modification can be tested after multiplying the enlarged lattice
by the section parameter. Its complementary section quotient has to be a vector
bundle on the base. Multiplication need only be injective on the larger lattice. -/
theorem finite_projective_of_section_enlargement (hle : L ≤ N)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Projective R (L ⧸ (t ^ k • N).comap L.subtype)]
    (hr : IsLeftRegular t) (hreg : Set.InjOn (fun x : M ↦ t ^ k • x) N)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : t ^ k • N ≤ L) : Module.Finite A N ∧ Module.Projective A N := by
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section ht hr hs
    (fun x hx ↦ ⟨k, smul_mem_pointwise_smul x (t ^ k) _ (hle hx)⟩)
  let f := DistribSMul.toLinearMap A M (t ^ k)
  let he := LinearEquiv.ofBijective (f.submoduleMap N)
    ⟨LinearMap.submoduleMap_injective_of_injOn hreg, f.submoduleMap_surjective N⟩
  exact ⟨Module.Finite.equiv he.symm, Module.Projective.of_equiv he.symm⟩

/-- Ascending elementary modifications tested on the complementary quotients
preserve finite projectivity and stay within the predicted parameter powers. -/
theorem finite_projective_of_section_enlargement_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L i ≤ L (i + 1))
    (ht : ∀ i < d, t • L (i + 1) ≤ L i)
    (hreg : Set.InjOn (fun x : M ↦ t • x) (L d))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (t • L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L 0 ≤ L d ∧ t ^ d • L d ≤ L 0 := by
  induction d with
  | zero => exact ⟨inferInstance, inferInstance, .refl _ _, le_rfl, by simp⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hfin, hp', _, hinc, hb⟩ := ih (fun i hi ↦ hle i (hi.trans hd))
      (fun i hi ↦ ht i (hi.trans hd)) (hreg.mono (hle d hd))
      (fun i hi ↦ hp i (hi.trans hd))
    let _ : Module.Projective R (L d ⧸ (t ^ 1 • L (d + 1)).comap (L d).subtype) := by
      rw [pow_one]
      exact hp d hd
    obtain ⟨hF, hP⟩ := finite_projective_of_section_enlargement (hle d hd) hr
      (k := 1) (by simpa using hreg) hs (by simpa using ht d hd)
    have hpow : t ^ (d + 1) • L (d + 1) ≤ L 0 := by
      rw [pow_succ, mul_smul]
      exact (smul_mono_right _ (ht d hd)).trans hb
    have hh := hinc.trans (hle d hd)
    exact ⟨hF, hP, isModificationAlong_span_singleton_iff.mpr ⟨d + 1,
      fun x hx ↦ (L (d + 1)).smul_mem _ (hh hx),
      fun _ hx ↦ Submodule.map_le_iff_le_comap.mp hpow hx⟩, hh, hpow⟩

end Submodule
