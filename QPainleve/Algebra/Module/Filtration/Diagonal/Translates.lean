/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Opposite
import QPainleve.LinearAlgebra.Pi.Subtype
import QPainleve.Order.OppositeChains
import Mathlib.Order.SuccPred.Int

/-!
# Generators and relations from a surjective filtration diagonal

Group the rows by the sign of a simultaneous shift. At a cut where the
positive rows can be tightened by one shift while retaining simultaneous
lifting, the two resulting chains cover across every adjacent pair.
Consequently one intersection generates the module under translation and
all relations come from a single overlap. No eigenvalue conditions are used.
-/

public section

open scoped Pointwise
open Function Submodule

namespace QPainleve

section Semiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b c : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) {T : M ≃ₗ[R] M}
    (ht : ∀ i n, (P i n).map T.toLinearMap = P i (n + b i))

private def chain (P : ι → ℤ → Submodule R M) (b c : ι → ℤ) (p : ι → Prop) (j : ℤ) :=
  intersectionStep (fun i : Subtype p ↦ P i) (fun i ↦ c i + j * b i)

private theorem mem_chain {p : ι → Prop} {j : ℤ} {x : M} :
    x ∈ chain P b c p j ↔ ∀ i, p i → x ∈ P i (c i + j * b i) := by
  simp only [chain, mem_intersectionStep, Subtype.forall]

include ht in
private theorem shift_chain (p : ι → Prop) (j : ℤ) :
    T • chain P b c p j = chain P b c p (j + 1) := by
  unfold chain
  change Submodule.map T.toLinearMap _ = _
  rw [map_intersectionStep (b := fun i : Subtype p ↦ b i) (fun i ↦ ht i)]
  congr 1
  ext i
  simp [add_mul, add_assoc]

local notation "A" => chain P b c (fun i ↦ 0 < b i)
local notation "B" => chain P b c (fun i ↦ b i < 0)

include ha in
private theorem monotone_chains : Antitone A ∧ Monotone B := by
  refine ⟨fun _ _ h x hx ↦ mem_chain.mpr fun i hi ↦
      ha i (add_le_add_right (mul_le_mul_of_nonneg_right h hi.le) _) (mem_chain.mp hx i hi),
    fun _ _ h x hx ↦ mem_chain.mpr fun i hi ↦
      ha i (add_le_add_right (mul_le_mul_of_nonpos_right h hi.le) _) (mem_chain.mp hx i hi)⟩

private theorem inf_zero_chain (hb : ∀ i, b i ≠ 0) : A 0 ⊓ B 0 = intersectionStep P c := by
  ext x
  simp only [mem_inf, mem_chain, zero_mul, add_zero, mem_intersectionStep]
  exact ⟨fun h i ↦ (hb i).lt_or_gt.elim (h.2 i) (h.1 i),
    fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩⟩

end Semiring

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b c d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) {T : M ≃ₗ[R] M}
    (ht : ∀ i n, (P i n).map T.toLinearMap = P i (n + b i))

local notation "A" => chain P b c (fun i ↦ 0 < b i)
local notation "B" => chain P b c (fun i ↦ b i < 0)

variable (hb : ∀ i, b i ≠ 0) (hd : c ⊔ (c + b) ≤ d)
    (hs : Surjective (filtrationDiagonal P d))

include ha ht hd hs in
private theorem cover_chain (j : ℤ) : A (j + 1) ⊔ B j = ⊤ := by
  have h : A 1 ⊔ B 0 = ⊤ := by
    let p : ι → Prop := fun i ↦ 0 < b i
    let F := filtrationDiagonal (fun i : Subtype p ↦ P i.val) (fun i ↦ d i.val)
    let G := filtrationDiagonal (fun i : {i // ¬p i} ↦ P i.val) (fun i ↦ d i.val)
    rw [filtrationDiagonal_def, LinearMap.surjective_pi_iff_subtype _ p,
      ← filtrationDiagonal_def (fun i : Subtype p ↦ P i.val) (fun i ↦ d i.val),
      ← filtrationDiagonal_def (fun i : {i // ¬p i} ↦ P i.val) (fun i ↦ d i.val)] at hs
    have hsG : Surjective (G ∘ₗ (LinearMap.ker F).subtype) := hs.2
    have hG : Surjective G := fun y ↦ let ⟨x, hx⟩ := hsG y; ⟨x.val, hx⟩
    have hmap : (LinearMap.ker F).map G = ⊤ := by
      rw [← Submodule.range_subtype (LinearMap.ker F), ← LinearMap.range_comp,
        LinearMap.range_eq_top]
      exact hsG
    have hsup : LinearMap.ker F ⊔ LinearMap.ker G = ⊤ :=
      (LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr hG)).mp hmap
    rw [ker_filtrationDiagonal, ker_filtrationDiagonal] at hsup
    refine top_unique (hsup.ge.trans (sup_le_sup ?_ ?_))
    · intro x hx
      refine mem_chain.mpr fun i hi ↦ ?_
      simpa only [one_mul, Pi.add_apply] using
        ha i ((sup_le_iff.mp hd).2 i) ((mem_intersectionStep _).mp hx ⟨i, hi⟩)
    · intro x hx
      refine mem_chain.mpr fun i hi ↦ ?_
      simpa only [zero_mul, add_zero] using
        ha i ((sup_le_iff.mp hd).1 i) ((mem_intersectionStep _).mp hx ⟨i, hi.not_gt⟩)
  simpa only [add_comm 1 j, zero_add] using
    sup_eq_top_of_shift (shift_chain ht _) (shift_chain ht _) h j

variable [Finite ι] (he : ∀ i, ⨆ n, P i n = ⊤)

include ha he in
private theorem iSup_chain (p : ι → Prop) (s : ℤ) (hn : ∀ i, p i → s * b i < 0) :
    ⨆ j, chain P b c p j = ⊤ := by
  have h := iSup_intersectionStep_add_nsmul (F := fun i : Subtype p ↦ P i)
    (b := fun i ↦ s * b i) (fun i ↦ ha i) (fun i ↦ hn i i.prop) (fun i ↦ c i)
  rw [iInf_eq_top.mpr (fun i : Subtype p ↦ he i.val)] at h
  refine top_unique (h.ge.trans (iSup_le fun n ↦ le_iSup_of_le ((n : ℤ) * s) ?_))
  simp only [chain, nsmul_eq_mul, mul_assoc]
  exact le_rfl

include ha ht hd hs he

private theorem chains :
    Antitone A ∧ Monotone B ∧ (∀ j, A (j + 1) ⊔ B j = ⊤) ∧
      (⨆ i, A i) = ⊤ ∧ (⨆ i, B i) = ⊤ := by
  obtain ⟨hA, hB⟩ := monotone_chains (b := b) (c := c) ha
  refine ⟨hA, hB, cover_chain ha ht hd hs, iSup_chain ha he _ (-1) ?_, iSup_chain ha he _ 1 ?_⟩
  · intro i hi
    simpa using hi
  · intro i hi
    simpa using hi

include hb

/-- A common cut generates the ambient module if the diagonal is onto
after advancing its positive bounds by one shift. -/
theorem iSup_zpow_smul_intersectionStep_eq_top_of_surjective :
    ⨆ j : ℤ, T ^ j • intersectionStep P c = ⊤ := by
  obtain ⟨hp, hq, hu, hl, hr⟩ := chains ha ht hd hs he
  rw [← inf_zero_chain (P := P) hb]
  simp_rw [zpow_smul_inf_of_shift (shift_chain ht _) (shift_chain ht _)]
  exact hp.iSup_inf_eq_top hq hu hl hr

/-- A semilinear map from the generating cut extends uniquely to an
intertwiner precisely when it respects the shift on the overlap. -/
theorem existsUnique_semiconj_of_surjective_filtrationDiagonal_iff
    {S N : Type*} [Ring S] [AddCommGroup N] [Module S N] {σ : R →+* S}
    (G : N ≃ₗ[S] N) (f : intersectionStep P c →ₛₗ[σ] N) :
    (∃! g : M →ₛₗ[σ] N, (∀ x : intersectionStep P c, g x.val = f x) ∧ Semiconj g T G) ↔
      ∀ x y : intersectionStep P c, T x = y.val → f y = G (f x) := by
  obtain ⟨hp, hq, hu, hl, hr⟩ := chains ha ht hd hs he
  revert f
  rw [← inf_zero_chain (P := P) hb]
  exact existsUnique_semiconj_of_opposite_iff hp hq hu hl hr
    (shift_chain ht _) (shift_chain ht _) G

/-- Preserving one intersection is enough for an intertwiner to
respect the simultaneous bounds at either end. Neither exhaustivity
nor simultaneous lifting is required in the target. -/
theorem mapsTo_halfSpaces_of_mapsTo_intersectionStep
    {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    {Q : ι → ℤ → Submodule S N} {G : N ≃ₗ[S] N}
    (ha' : ∀ i, Antitone (Q i))
    (ht' : ∀ i n, (Q i n).map G.toLinearMap = Q i (n + b i))
    {g : M →ₛₗ[σ] N} (hg : Semiconj g T G) {c' : ι → ℤ}
    (h : Set.MapsTo g (intersectionStep P c) (intersectionStep Q c')) :
    Set.MapsTo g {x | ∀ i, 0 < b i → x ∈ P i (c i)} {x | ∀ i, 0 < b i → x ∈ Q i (c' i)} ∧
    Set.MapsTo g {x | ∀ i, b i < 0 → x ∈ P i (c i)} {x | ∀ i, b i < 0 → x ∈ Q i (c' i)} := by
  obtain ⟨hp, hq, hu, hl, hr⟩ := chains ha ht hd hs he
  obtain ⟨hp', hq'⟩ := monotone_chains (b := b) (c := c') ha'
  have H := le_comap_and_le_comap_iff_inf_zero_le_comap hp hq hu hl hr
    (shift_chain ht _) (shift_chain ht _) hp' hq' (shift_chain ht' _) (shift_chain ht' _) hg
  rw [inf_zero_chain hb, inf_zero_chain hb] at H
  obtain ⟨h₁, h₂⟩ := H.mpr h
  constructor
  · intro x hx
    simpa [mem_chain] using
      mem_comap.mp (h₁ 0 (show x ∈ A 0 by simpa [mem_chain] using hx))
  · intro x hx
    simpa [mem_chain] using
      mem_comap.mp (h₂ 0 (show x ∈ B 0 by simpa [mem_chain] using hx))

end QPainleve
