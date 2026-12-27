/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Coefficient
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Filtration by vanishing of coefficients

A family of linear coefficients determines a decreasing filtration by
requiring all coefficients below the given degree to vanish. The induced
graded piece is exactly the image of the corresponding coefficient on
that step, regardless of surjectivity.
-/

public section

namespace LinearMap

variable {R M V : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid V] [Module R V] (e : ℤ → M →ₗ[R] V)

/-- The simultaneous vanishing of all coefficients below s. -/
def vanishingStep (s : ℤ) : Submodule R M := ⨅ n < s, ker (e n)

@[simp] theorem mem_vanishingStep {s : ℤ} {x : M} :
    x ∈ vanishingStep e s ↔ ∀ n < s, e n x = 0 := by
  simp [vanishingStep]

theorem antitone_vanishingStep : Antitone (vanishingStep e) := by
  intro s t h x hx
  exact (mem_vanishingStep e).mpr fun n hn ↦ (mem_vanishingStep e).mp hx n (hn.trans_le h)

/-- The next step is the kernel of the current coefficient inside this step. -/
theorem vanishingStep_succ (s : ℤ) :
    vanishingStep e (s + 1) = vanishingStep e s ⊓ ker (e s) := by
  ext x
  simp only [mem_vanishingStep, Submodule.mem_inf, mem_ker, Int.lt_add_one_iff]
  exact ⟨fun h ↦ ⟨fun n hn ↦ h n hn.le, h s le_rfl⟩,
    fun h n hn ↦ hn.eq_or_lt.elim (fun h' ↦ h' ▸ h.2) (h.1 n)⟩

theorem iInf_vanishingStep :
    (⨅ s, vanishingStep e s) = ⨅ n, ker (e n) := by
  ext x
  simp only [Submodule.mem_iInf, mem_vanishingStep, mem_ker]
  exact ⟨fun h n ↦ h (n + 1) n (by omega), fun h _ n _ ↦ h n⟩

/-- Exhaustivity only requires a lower bound for each individual support. -/
theorem iSup_vanishingStep_eq_top_iff :
    ⨆ s, vanishingStep e s = ⊤ ↔ ∀ x, BddBelow (Function.support fun n ↦ e n x) := by
  rw [Submodule.eq_top_iff']
  refine forall_congr' fun x ↦ ?_
  rw [Submodule.mem_iSup_of_directed _ (antitone_vanishingStep e).directed_le]
  exact exists_congr fun s ↦ (mem_vanishingStep e).trans
    ⟨fun h n hn ↦ le_of_not_gt fun hlt ↦ hn (h n hlt),
      fun h n hn ↦ by_contra fun hx ↦ hn.not_ge (h hx)⟩

section Grade

variable {R M V : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] (e : ℤ → M →ₗ[R] V)

/-- The grade embeds in the coefficient space with the indicated image. -/
noncomputable def vanishingGradeEquiv (s : ℤ) :
    (vanishingStep e s).Subquotient (vanishingStep e (s + 1)) ≃ₗ[R]
      range ((e s).domRestrict (vanishingStep e s)) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [Submodule.mem_comap, vanishingStep_succ, Submodule.mem_inf, mem_ker, mem_ker]
    exact and_iff_right x.property)).trans (quotKerEquivRange _)

@[simp] theorem vanishingGradeEquiv_mk (s : ℤ) (x : vanishingStep e s) :
    (vanishingGradeEquiv e s (Submodule.Quotient.mk x)).val = e s x := by
  rw [vanishingGradeEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotKerEquivRange_apply_mk]
  rfl

end Grade

/-- Transporting coefficients by injective maps shifts all vanishing conditions. -/
theorem mem_vanishingStep_shift {T : M →ₗ[R] M} {b : ℤ}
    (ht : ∀ n x, e n (T x) = 0 ↔ e (n - b) x = 0) (s : ℤ) (x : M) :
    T x ∈ vanishingStep e (s + b) ↔ x ∈ vanishingStep e s := by
  simp only [mem_vanishingStep, ht]
  exact ⟨fun h n hn ↦ by simpa using h (n + b) (by omega),
    fun h n hn ↦ h (n - b) (by omega)⟩

end LinearMap

namespace LinearMap

open Module.End

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] {e : ℤ → M →ₗ[R] V}
  {D : Module.End R M} {c : ℤ → R} (hd : ∀ n x, e n (D x) = c n • e n x)

include hd

/-- Scalar actions on coefficient values induce the same scalar actions on grades. -/
theorem sub_smul_mem_vanishingStep (s : ℤ) (x : M) (hx : x ∈ vanishingStep e s) :
    D x - c s • x ∈ vanishingStep e (s + 1) := by
  rw [mem_vanishingStep]
  intro n hn
  rw [map_sub, hd, map_smul]
  rcases (Int.lt_add_one_iff.mp hn).eq_or_lt with rfl | h
  · exact sub_self _
  · simp [(mem_vanishingStep e).mp hx n h]

/-- With separated eigenvalues the original coefficients recover the canonical
equivariant projection, including its values below the chosen step. -/
theorem vanishingGradeEquiv_filtrationCoeff (hex : ⨆ n, vanishingStep e n = ⊤)
    (s : ℤ) (hu : ∀ i < s, IsUnit (c s - c i)) (x : M) :
    (vanishingGradeEquiv e s
      (filtrationCoeff (antitone_vanishingStep e) hex
        (fun n _ ↦ sub_smul_mem_vanishingStep hd n) hu x)).val = e s x := by
  let L := (range ((e s).domRestrict (vanishingStep e s))).subtype ∘ₗ
    (vanishingGradeEquiv e s).toLinearMap
  let p := filtrationCoeff (antitone_vanishingStep e) hex
    (fun n _ ↦ sub_smul_mem_vanishingStep hd n) hu
  suffices hh : L ∘ₗ p = e s from DFunLike.congr_fun hh x
  apply eq_of_apply_eq_smul_of_eqOn_filtration (antitone_vanishingStep e) hex hu
    (fun n _ ↦ sub_smul_mem_vanishingStep hd n) _ (hd s)
  · intro y hy
    rw [comp_apply, show p y = Submodule.Quotient.mk (⟨y, hy⟩ : vanishingStep e s) from
      filtrationCoeff_apply_coe (antitone_vanishingStep e) hex
        (fun n _ ↦ sub_smul_mem_vanishingStep hd n) hu ⟨y, hy⟩]
    exact vanishingGradeEquiv_mk _ _ _
  · intro y
    simp [p]

/-- Every value of the coefficient at s is realized by a vector vanishing
in all smaller degrees. This needs no surjectivity of the coefficient. -/
theorem range_domRestrict_vanishingStep (hex : ⨆ n, vanishingStep e n = ⊤)
    (s : ℤ) (hu : ∀ i < s, IsUnit (c s - c i)) :
    range ((e s).domRestrict (vanishingStep e s)) = range (e s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact (vanishingGradeEquiv_filtrationCoeff hd hex s hu x) ▸
      (vanishingGradeEquiv e s (filtrationCoeff (antitone_vanishingStep e) hex
        (fun n _ ↦ sub_smul_mem_vanishingStep hd n) hu x)).property

end LinearMap
