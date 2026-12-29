/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Gluing
import TauCeti.Algebra.Exact.Coprod
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Gluing and simultaneous quotients

Projecting a section to its common value gives a surjection from the
kernel of the gluing difference to the kernel of the quotient diagonal.
Its kernel is the product of the local kernels. The two cokernels are
canonically isomorphic. These comparisons work for arbitrary families.
-/

public noncomputable section

open Function Module Submodule

namespace LinearMap

universe u v w z

variable {ι : Type z} {R : Type u} {W : Type v} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (LinearMap.range (p i)))
local notation "G" => gluingDifference p

local notation "Δ" => (LinearMap.const : W →ₗ[R] (ι → W))
local notation "Q" => (LinearMap.piMap fun i ↦ mkQ (LinearMap.range (p i)))

private theorem exact_neg_piMap_mkQ : Exact (-(piMap p)) (Q) := by
  rw [LinearMap.exact_iff, range_neg, ker_piMap, range_piMap]
  simp only [ker_mkQ]

/-- A tuple represents zero in the simultaneous obstruction space exactly
when it is the difference of a common value and local restrictions. -/
theorem exact_gluingDifference_mkQ :
    Exact (G) ((range D).mkQ ∘ₗ piMap fun i ↦ (range (p i)).mkQ) := by
  rw [LinearMap.exact_iff, ker_comp, ker_mkQ, gluingDifference_eq_coprod]
  exact ((exact_neg_piMap_mkQ p).range_coprod_eq_comap
    (f₂ := LinearMap.id) (i₃ := D) (i₂ := Δ) Function.surjective_id rfl).symm

/-- Componentwise reduction modulo the local images identifies the
obstructions to gluing with the cokernel of the quotient diagonal. -/
def cokernelGluingDifferenceEquiv :
    ((ι → W) ⧸ range (G)) ≃ₗ[R] (∀ i, W ⧸ range (p i)) ⧸ range D :=
  (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (gluingDifference_eq_coprod p))).trans
    ((exact_neg_piMap_mkQ p).cokerCoprodEquiv (f₂ := LinearMap.id) (i₃ := D)
      Function.surjective_id (Surjective.piMap fun i ↦ (range (p i)).mkQ_surjective) rfl)

@[simp] theorem cokernelGluingDifferenceEquiv_mk (y : ι → W) :
    cokernelGluingDifferenceEquiv p (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i ↦ Submodule.Quotient.mk (p := range (p i)) (y i)) := by
  rw [cokernelGluingDifferenceEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (exact_neg_piMap_mkQ p).cokerCoprodEquiv_mk (f₂ := LinearMap.id) (i₃ := D)
    (i₂ := Δ) Function.surjective_id (Surjective.piMap fun i ↦ (range (p i)).mkQ_surjective) rfl y

@[simp] theorem cokernelGluingDifferenceEquiv_symm_mk (y : ι → W) :
    (cokernelGluingDifferenceEquiv p).symm
      (Submodule.Quotient.mk (fun i ↦ Submodule.Quotient.mk (p := range (p i)) (y i))) =
        Submodule.Quotient.mk y :=
  (cokernelGluingDifferenceEquiv p).symm_apply_eq.mpr (cokernelGluingDifferenceEquiv_mk p y).symm

local notation "π" => (domRestrict (fst R W _) (ker (G)))

private theorem range_fst_eq_ker_diagonal : range (π) = ker D := by
  rw [range_fst_ker_gluingDifference, ker_pi, iInf_congr fun i ↦ ker_mkQ (range (p i))]

/-- Project a global section to its value in the simultaneous kernel. -/
def gluingProjection : ker (G) →ₗ[R] ker D :=
  (LinearEquiv.ofEq _ _ (range_fst_eq_ker_diagonal p)).toLinearMap ∘ₗ (π).rangeRestrict

@[simp] theorem coe_gluingProjection (x : ker (G)) :
    (gluingProjection p x).val = x.val.1 := by rfl

theorem surjective_gluingProjection : Surjective (gluingProjection p) :=
  (LinearEquiv.ofEq _ _ (range_fst_eq_ker_diagonal p)).surjective.comp
    (π).surjective_rangeRestrict

/-- All ambiguity in the choice of local lifts comes from local kernels. -/
theorem exact_gluingKerInclusion_gluingProjection :
    Exact (gluingKerInclusion p) (gluingProjection p) := by
  intro x
  constructor
  · intro hx
    have hz : x.val.1 = 0 := congrArg Subtype.val hx
    have hv (i : ι) : x.val.2 i ∈ ker (p i) :=
      mem_ker.mpr (((mem_ker_gluingDifference p).mp x.property i).symm.trans hz)
    refine ⟨fun i ↦ ⟨_, hv i⟩, Subtype.ext ?_⟩
    rw [coe_gluingKerInclusion]
    exact Prod.ext hz.symm rfl
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp

@[simp] theorem gluingProjection_gluingKerInclusion (x : ∀ i, ker (p i)) :
    gluingProjection p (gluingKerInclusion p x) = 0 :=
  (exact_gluingKerInclusion_gluingProjection p).apply_apply_eq_zero x

/-- If all restrictions are injective the common value alone determines the section. -/
def kerGluingDifferenceEquiv (hp : ∀ i, Injective (p i)) :
    ker (G) ≃ₗ[R] ker D :=
  LinearEquiv.ofBijective (gluingProjection p) ⟨by
    apply (injective_iff_eq_zero_of_exact (exact_gluingKerInclusion_gluingProjection p)).2
    have (i : ι) : Subsingleton (ker (p i)) :=
      Submodule.subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr (hp i))
    exact Subsingleton.elim _ _, surjective_gluingProjection p⟩

@[simp] theorem kerGluingDifferenceEquiv_apply (hp : ∀ i, Injective (p i)) (x : ker (G)) :
    kerGluingDifferenceEquiv p hp x = gluingProjection p x := by rfl

@[simp] theorem fst_kerGluingDifferenceEquiv_symm_apply (hp : ∀ i, Injective (p i)) (w : ker D) :
    ((kerGluingDifferenceEquiv p hp).symm w).val.1 = w.val := by
  rw [← coe_gluingProjection, ← kerGluingDifferenceEquiv_apply p hp, LinearEquiv.apply_symm_apply]

@[simp] theorem apply_snd_kerGluingDifferenceEquiv_symm_apply
    (hp : ∀ i, Injective (p i)) (w : ker D) (i : ι) :
    p i (((kerGluingDifferenceEquiv p hp).symm w).val.2 i) = w.val := by
  rw [← (mem_ker_gluingDifference p).mp ((kerGluingDifferenceEquiv p hp).symm w).property,
    fst_kerGluingDifferenceEquiv_symm_apply]

/-- Finiteness of global sections for monic restrictions can be tested
on the kernel of the quotient diagonal. -/
theorem finite_ker_gluingDifference_iff_of_injective (hp : ∀ i, Injective (p i)) :
    Module.Finite R (ker (G)) ↔ Module.Finite R (ker D) :=
  let e := kerGluingDifferenceEquiv p hp
  ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- Finiteness of obstructions depends only on the local images. -/
theorem finite_cokernel_gluingDifference_iff :
    Module.Finite R ((ι → W) ⧸ range (G)) ↔
      Module.Finite R ((∀ i, W ⧸ range (p i)) ⧸ range D) :=
  let e := cokernelGluingDifferenceEquiv p
  ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- For injections, replacing gluing with the simultaneous quotient
preserves the index without any finiteness hypothesis. -/
theorem index_gluingDifference_of_injective (hp : ∀ i, Injective (p i)) :
    (G).index = (D).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, (kerGluingDifferenceEquiv p hp).finrank_eq,
    (cokernelGluingDifferenceEquiv p).finrank_eq]

/-- Without injectivity the product of the local kernels contributes
exactly its rank to the index. The obstruction space need not be finite. -/
theorem index_gluingDifference_eq_add_finrank_ker [StrongRankCondition R]
    [HasRankNullity.{max v w z, u} R] [Module.Finite R (ker (G))] :
    (G).index = (D).index + finrank R (∀ i, ker (p i)) := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    (exact_gluingKerInclusion_gluingProjection p).finrank_eq_add (injective_gluingKerInclusion p)
      (surjective_gluingProjection p), (cokernelGluingDifferenceEquiv p).finrank_eq]
  omega

end LinearMap
