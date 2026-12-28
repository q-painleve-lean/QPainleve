/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Localization.Away.Translation
public import QPainleve.RingTheory.LaurentSeries.Rescale.Lattice
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Lattice slopes for arbitrary Laurent modules

A slope is witnessed by a finite separated lattice and a translation
of its chain. A rescaled operator on a finite separated lattice only
needs to be checked on that lattice. Distinct slopes exclude all
horizontal maps, also over coefficient rings with nilpotents.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries Function Submodule

namespace QPainleve.LaurentSeries

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

/-- A rational translation rate of a full, finitely generated,
separated lattice under a positive iterate of an operator. -/
def HasLatticeSlope (F : M → M) (s : ℚ) : Prop :=
  ∃ (P : Submodule R⟦X⟧ M) (m : ℕ) (a : ℤ),
    0 < m ∧ s = (a : ℚ) / m ∧ P.FG ∧ span R⸨X⸩ (P : Set M) = ⊤ ∧
    IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) P ∧
    ∀ i : ℤ, F^[m] '' (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set M) =
      ↑((unitX : R⸨X⸩ˣ) ^ (i + a) • P)

variable {R} {F : M → M} {s : ℚ}

/-- The witnesses for a lattice slope. -/
theorem hasLatticeSlope_iff :
    HasLatticeSlope R F s ↔
      ∃ (P : Submodule R⟦X⟧ M) (m : ℕ) (a : ℤ),
        0 < m ∧ s = (a : ℚ) / m ∧ P.FG ∧ span R⸨X⸩ (P : Set M) = ⊤ ∧
        IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) P ∧
        ∀ i : ℤ, F^[m] '' (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set M) =
          ↑((unitX : R⸨X⸩ˣ) ^ (i + a) • P) := by rfl

namespace HasLatticeSlope

/-- The existence of a lattice slope forces finiteness over the Laurent ring. -/
theorem finite (h : HasLatticeSlope R F s) : Module.Finite R⸨X⸩ M := by
  obtain ⟨P, _, _, _, _, hfg, hsp, _⟩ := hasLatticeSlope_iff.mp h
  rw [Module.finite_def, ← hsp]
  exact hfg.span

/-- A positive period acts surjectively because every vector belongs
to some lattice translate. Hence the original operator is surjective. -/
theorem surjective (h : HasLatticeSlope R F s) : Surjective F := by
  obtain ⟨P, m, a, hm, _, _, hsp, _, ht⟩ := hasLatticeSlope_iff.mp h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hz : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X := by
    exact congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm
  intro x
  obtain ⟨i, hi⟩ := (fg_span_singleton (R := R⟦X⟧) x).exists_le_zpow_smul (Q := P) hz
    (by rw [hsp]; exact Set.subset_univ _)
  have hx : x ∈ (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set M) := hi (mem_span_singleton_self x)
  rw [← sub_add_cancel i a, ← ht] at hx
  obtain ⟨y, _, hy⟩ := hx
  rw [iterate_succ_apply'] at hy
  exact ⟨_, hy⟩

/-- A single equality on a finite separated power series lattice gives
the slope of an operator semilinear for rescaling by a unit. -/
theorem of_rescale {P : Submodule R⟦X⟧ M} {p : Rˣ} {m : ℕ} {a : ℤ} (hm : 0 < m)
    (hfg : P.FG) (hsep : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) P)
    (hP : span R⸨X⸩ (P : Set M) = ⊤)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (hp : F^[m] '' (P : Set M) = ↑((unitX : R⸨X⸩ˣ) ^ a • P)) :
    HasLatticeSlope R F ((a : ℚ) / m) := by
  exact ⟨P, m, a, hm, rfl, hfg, hP, hsep, image_iterate_unitX_zpow hF hp⟩

variable {N : Type*} [AddCommGroup N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] {G : N → N} {t : ℚ}

/-- A horizontal surjection transports a slope provided the images of
finite separated lattices remain separated. -/
theorem of_surjective_of_isHausdorff (h : HasLatticeSlope R F s) {f : M →ₗ[R⸨X⸩] N}
    (hf : Surjective f) (he : Semiconj f F G)
    (hh : ∀ P : Submodule R⟦X⟧ M, P.FG →
      IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) P →
      IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (P.map (f.restrictScalars R⟦X⟧))) :
    HasLatticeSlope R G s := by
  obtain ⟨P, m, a, hm, hs, hfg, hsp, hsep, ht⟩ := h
  let g := f.restrictScalars R⟦X⟧
  refine ⟨P.map g, m, a, hm, hs, hfg.map g, ?_, hh P hfg hsep, ?_⟩
  · change span R⸨X⸩ (f '' (P : Set M)) = ⊤
    rw [← map_span, hsp, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  · have hut (i : ℤ) : (↑((unitX : R⸨X⸩ˣ) ^ i • P.map g) : Set N) =
        f '' (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set M) := by
      exact (Set.image_smul_comm f ((unitX : R⸨X⸩ˣ) ^ i) (P : Set M)
        (fun x ↦ by rw [Units.smul_def, Units.smul_def, map_smul])).symm
    intro i
    rw [hut, hut, ← ht]
    exact ((he.iterate_right m).set_image _).symm

private theorem transport (e : M ≃ₗ[R⸨X⸩] N) (he : Semiconj e F G)
    (h : HasLatticeSlope R F s) : HasLatticeSlope R G s := by
  refine h.of_surjective_of_isHausdorff (f := e.toLinearMap) e.surjective he fun P _ hsep ↦ ?_
  let u := P.equivMapOfInjective (e.toLinearMap.restrictScalars R⟦X⟧) e.injective
  exact IsHausdorff.of_injective _ u.symm.toLinearMap u.symm.injective

/-- A horizontal equivalence preserves and reflects lattice slopes. -/
theorem congr (e : M ≃ₗ[R⸨X⸩] N) (he : Semiconj e F G) :
    HasLatticeSlope R F s ↔ HasLatticeSlope R G s := by
  exact ⟨transport e he, transport e.symm
    (he.inverse_left e.symm_apply_apply e.apply_symm_apply)⟩

/-- A horizontal Laurent-linear map between unequal slopes is zero.
Injectivity is required only of the operator on the target. -/
theorem eq_zero_of_ne (hF : HasLatticeSlope R F s) (hG : HasLatticeSlope R G t)
    (hg : Injective G) {f : M →ₗ[R⸨X⸩] N} (hf : Semiconj f F G) (hne : s ≠ t) :
    f = 0 := by
  obtain ⟨P, m, a, hm, rfl, hP, hsp, -, h₁⟩ := hF
  obtain ⟨Q, n, b, hn, rfl, -, hsq, hQ, h₂⟩ := hG
  have hne' : (n : ℤ) * a ≠ (m : ℤ) * b := by
    intro he
    apply hne
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm (b : ℚ)]
    exact_mod_cast he
  have hz : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X := by
    exact congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm
  have he := LinearMap.map_eq_bot_of_shift_ne (f := f) (Q := Q) hz hP
    (by rw [hsq]; exact Set.subset_univ _) hQ hf hg h₁ h₂ hne'
  apply LinearMap.ext_on hsp
  intro x hx
  have hy : f x ∈ P.map (f.restrictScalars R⟦X⟧) := ⟨x, hx, rfl⟩
  rwa [he, mem_bot] at hy

/-- An injective operator on a nonzero Laurent module has at most one
lattice slope, independently of the witnessing lattice and period. -/
theorem unique [Nontrivial M] (hF : HasLatticeSlope R F s)
    (hF' : HasLatticeSlope R F t) (hf : Injective F) : s = t := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (LinearMap.congr_fun (hF.eq_zero_of_ne hF' hf
    (f := LinearMap.id) (fun _ ↦ rfl) hne) x)

end HasLatticeSlope

end QPainleve.LaurentSeries
