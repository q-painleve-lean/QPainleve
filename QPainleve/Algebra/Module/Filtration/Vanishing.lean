/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Coefficient
import QPainleve.LinearAlgebra.Quotient.Coefficients
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Module.Submodule.Map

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

/-- The step as an infimum of kernels indexed by all preceding degrees. -/
theorem vanishingStep_def (s : ℤ) :
    vanishingStep e s = ⨅ n < s, ker (e n) := by rfl

@[simp] theorem mem_vanishingStep {s : ℤ} {x : M} :
    x ∈ vanishingStep e s ↔ ∀ n < s, e n x = 0 := by
  simp [vanishingStep]

theorem antitone_vanishingStep : Antitone (vanishingStep e) := by
  intro s t h
  exact biInf_mono fun _ hn ↦ hn.trans_le h

/-- The next step is the kernel of the current coefficient inside this step. -/
theorem vanishingStep_succ (s : ℤ) :
    vanishingStep e (s + 1) = vanishingStep e s ⊓ ker (e s) := by
  change (⨅ n ∈ Set.Iio (Order.succ s), ker (e n)) = _
  rw [Order.Iio_succ_eq_insert, iInf_insert, inf_comm]
  rfl

theorem iInf_vanishingStep :
    (⨅ s, vanishingStep e s) = ⨅ n, ker (e n) := by
  simp only [vanishingStep_def]
  rw [iInf_comm]
  apply iInf_congr
  intro n
  change (⨅ s ∈ Set.Ioi n, ker (e n)) = ker (e n)
  exact biInf_const Set.nonempty_Ioi

/-- Exhaustivity only requires a lower bound for each individual support. -/
theorem iSup_vanishingStep_eq_top_iff :
    ⨆ s, vanishingStep e s = ⊤ ↔ ∀ x, BddBelow (Function.support fun n ↦ e n x) := by
  rw [Submodule.eq_top_iff']
  refine forall_congr' fun x ↦ ?_
  rw [Submodule.mem_iSup_of_directed _ (antitone_vanishingStep e).directed_le]
  simp only [mem_vanishingStep, bddBelow_iff_subset_Ici, Function.support_subset_iff',
    Set.mem_Ici, not_le]

section Diagonal

variable {e : ℤ → M →ₗ[R] V} {A : Module.End R M} {c : ℤ → R}

/-- A coefficientwise scalar action preserves every lower bound. -/
theorem step_le_comap_of_diagonal (ha : ∀ i x, e i (A x) = c i • e i x) (s : ℤ) :
    vanishingStep e s ≤ (vanishingStep e s).comap A := by
  intro x hx
  exact (mem_vanishingStep _).mpr fun i hi ↦ by
    rw [ha, (mem_vanishingStep _).mp hx i hi, smul_zero]

end Diagonal

section Interval

variable {R M V : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    (e : ℤ → M →ₗ[R] V) (s t : ℤ)
    (hs : ∀ v : ℤ → V, ∃ x ∈ vanishingStep e s, ∀ i ∈ Set.Ico s t, e i x = v i)

/-- If arbitrary coefficients on an interval can be realized without earlier terms,
these coefficients give coordinates on the corresponding subquotient. -/
noncomputable def vanishingIntervalEquiv :
    (vanishingStep e s).Subquotient (vanishingStep e t) ≃ₗ[R] (Set.Ico s t → V) := by
  refine Submodule.quotientEquivPi (c := fun i ↦
    (e i).comp (vanishingStep e s).subtype) _ ?_ ?_
  · intro x
    change x.val ∈ vanishingStep e t ↔ ∀ i ∈ Set.Ico s t, e i x.val = 0
    rw [mem_vanishingStep]
    refine ⟨fun h i hi ↦ h i hi.2, fun h i hit ↦ ?_⟩
    exact (lt_or_ge i s).elim (fun hi ↦ (mem_vanishingStep _).mp x.property i hi)
      fun hi ↦ h i ⟨hi, hit⟩
  · intro v
    obtain ⟨x, hx, h⟩ := hs v
    exact ⟨⟨x, hx⟩, h⟩

@[simp] theorem vanishingIntervalEquiv_mk (x : vanishingStep e s) (i : Set.Ico s t) :
    vanishingIntervalEquiv e s t hs (Submodule.Quotient.mk x) i = e i x.val := by
  rw [vanishingIntervalEquiv, Submodule.quotientEquivPi_mk]
  rfl

/-- Coefficientwise scalar actions descend diagonally in the interval coordinates. -/
theorem vanishingIntervalEquiv_map_of_diagonal {A : Module.End R M} {c : ℤ → R}
    (ha : ∀ i x, e i (A x) = c i • e i x)
    (x : (vanishingStep e s).Subquotient (vanishingStep e t)) (i : Set.Ico s t) :
    vanishingIntervalEquiv e s t hs (Submodule.Subquotient.map A
      (step_le_comap_of_diagonal ha s) (step_le_comap_of_diagonal ha t) x) i =
      c i • vanishingIntervalEquiv e s t hs x i := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Subquotient.map_mk, vanishingIntervalEquiv_mk, vanishingIntervalEquiv_mk]
  exact ha i y.val

end Interval

section Grade

variable {R M V : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] (e : ℤ → M →ₗ[R] V)

/-- The grade embeds in the coefficient space with the indicated image. -/
noncomputable def vanishingGradeEquiv (s : ℤ) :
    (vanishingStep e s).Subquotient (vanishingStep e (s + 1)) ≃ₗ[R]
      range ((e s).domRestrict (vanishingStep e s)) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [ker_domRestrict, vanishingStep_succ, Submodule.comap_inf, Submodule.comap_subtype_self,
      top_inf_eq])).trans (quotKerEquivRange _)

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

/-- A linear automorphism translating coefficient vanishing by a fixed shift
transports filtration steps by exactly that shift. -/
theorem map_vanishingStep_shift {T : M ≃ₗ[R] M} {b : ℤ}
    (ht : ∀ n x, e n (T x) = 0 ↔ e (n - b) x = 0) (s : ℤ) :
    (vanishingStep e s).map T.toLinearMap = vanishingStep e (s + b) := by
  rw [Submodule.map_equiv_eq_iff]
  exact mem_vanishingStep_shift e (T := T.toLinearMap) ht s

open Module.End

section Scalar

variable {R M V : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] {e : ℤ → M →ₗ[R] V}
  {D : Module.End R M} {c : ℤ → R} {s : ℤ}
  (hd : ∀ n ≤ s, ∀ x, e n (D x) = c n • e n x)

include hd

/-- Scalar actions on coefficient values induce the same scalar actions on grades. -/
theorem sub_smul_mem_vanishingStep (x : M) (hx : x ∈ vanishingStep e s) :
    D x - c s • x ∈ vanishingStep e (s + 1) := by
  rw [mem_vanishingStep]
  intro n hn
  rw [map_sub, hd n (Int.lt_add_one_iff.mp hn), map_smul]
  rcases (Int.lt_add_one_iff.mp hn).eq_or_lt with rfl | h
  · exact sub_self _
  · simp [(mem_vanishingStep e).mp hx n h]

end Scalar

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] {e : ℤ → M →ₗ[R] V}
  {D : Module.End R M} {c : ℤ → R}
  (hex : ⨆ n, vanishingStep e n = ⊤)
  (s : ℤ) (hd : ∀ n ≤ s, ∀ x, e n (D x) = c n • e n x)
  (hu : ∀ i < s, IsUnit (c s - c i))

include hex hd hu

/-- With separated eigenvalues the original coefficients recover the canonical
equivariant projection, including its values below the chosen step. -/
theorem vanishingGradeEquiv_filtrationCoeff (x : M) :
    (vanishingGradeEquiv e s
      (filtrationCoeff (antitone_vanishingStep e) hex
        (fun _ hn ↦ sub_smul_mem_vanishingStep (fun i hi ↦ hd i (hi.trans hn))) hu x)).val =
        e s x := by
  let L := (range ((e s).domRestrict (vanishingStep e s))).subtype ∘ₗ
    (vanishingGradeEquiv e s).toLinearMap
  let p := filtrationCoeff (antitone_vanishingStep e) hex
    (fun _ hn ↦ sub_smul_mem_vanishingStep (fun i hi ↦ hd i (hi.trans hn))) hu
  suffices hh : L ∘ₗ p = e s from DFunLike.congr_fun hh x
  apply eq_of_apply_eq_smul_of_eqOn_filtration (antitone_vanishingStep e) hex hu
    (fun _ hn ↦ sub_smul_mem_vanishingStep (fun i hi ↦ hd i (hi.trans hn.le))) _ (hd s le_rfl)
  · intro y hy
    rw [comp_apply, show p y = Submodule.Quotient.mk (⟨y, hy⟩ : vanishingStep e s) from
      filtrationCoeff_apply_coe (antitone_vanishingStep e) hex
        (fun _ hn ↦ sub_smul_mem_vanishingStep (fun i hi ↦ hd i (hi.trans hn))) hu
        ⟨y, hy⟩]
    exact vanishingGradeEquiv_mk _ _ _
  · intro y
    simp [p]

/-- Every value of the coefficient at s is realized by a vector vanishing
in all smaller degrees. This needs no surjectivity of the coefficient. -/
theorem range_domRestrict_vanishingStep :
    range ((e s).domRestrict (vanishingStep e s)) = range (e s) := by
  refine le_antisymm ((e s).range_domRestrict_le_range _) ?_
  rintro _ ⟨x, rfl⟩
  exact (vanishingGradeEquiv_filtrationCoeff hex s hd hu x) ▸
    (vanishingGradeEquiv e s (filtrationCoeff (antitone_vanishingStep e) hex
        (fun _ hn ↦ sub_smul_mem_vanishingStep (fun i hi ↦ hd i (hi.trans hn))) hu x)).property

end LinearMap
