/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Localization.Away.Translation
public import QPainleve.RingTheory.LaurentSeries.Rescale.Lattice
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.LinearAlgebra.Span.ScalarTower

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
  intro x
  obtain ⟨i, hi⟩ := (fg_span_singleton (R := R⟦X⟧) x).exists_le_zpow_smul (Q := P)
    (z := unitX) (r := PowerSeries.X) (val_unitX.trans PowerSeries.coe_X.symm)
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

/-- A horizontal Laurent-linear map across a change of coefficient rings
vanishes between distinct slopes. On the target, the source disc must
act through the target disc, preserving the local parameter. -/
theorem eq_zero_of_ne_of_map_X
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S⟦X⟧ V] [Module S⸨X⸩ V]
    [IsScalarTower S⟦X⟧ S⸨X⸩ V] [Module R⸨X⸩ V] {H : V → V}
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hφ : ∀ c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : V))
    (hF : HasLatticeSlope R F s) (hG : HasLatticeSlope S H t)
    (hg : Injective H) {f : M →ₗ[R⸨X⸩] V} (hf : Semiconj f F H) (hne : s ≠ t) :
    f = 0 := by
  obtain ⟨P, m, a, hm, rfl, hP, hsp, -, h₁⟩ := hF
  obtain ⟨Q, n, b, hn, rfl, -, hsq, hQ, h₂⟩ := hG
  have hne' : (n : ℤ) * a ≠ (m : ℤ) * b := by
    intro he
    apply hne
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm (b : ℚ)]
    exact_mod_cast he
  have he (x : V) : (unitX : R⸨X⸩ˣ) • x = (unitX : S⸨X⸩ˣ) • x := by
    have h := hφ PowerSeries.X x
    rw [hx, ← algebraMap_smul S⸨X⸩ (PowerSeries.X : S⟦X⟧) x] at h
    simpa only [Units.smul_def, val_unitX, _root_.LaurentSeries.coe_algebraMap,
      HahnSeries.ofPowerSeries_X] using h
  let g : M →ₛₗ[φ] V :=
    { f.toAddMonoidHom with
      map_smul' c x := by
        change f (c • x) = φ c • f x
        rw [← algebraMap_smul R⸨X⸩ c x, map_smul, hφ] }
  have hfg : (span S⟦X⟧ (f '' (P : Set M))).FG := by
    obtain ⟨u, hu, rfl⟩ := fg_def.mp hP
    change (span S⟦X⟧ (g '' (span R⟦X⟧ u : Set M))).FG
    rw [span_image_span]
    exact fg_span (hu.image g)
  have h := LinearMap.span_image_eq_bot_of_shift_ne (f := f) (Q := Q)
    (z := (unitX : S⸨X⸩ˣ)) (r := PowerSeries.X) (w := unitX)
    (val_unitX.trans PowerSeries.coe_X.symm) he hfg
    (by rw [hsq]; exact Set.subset_univ _) hQ hf hg h₁ h₂ hne'
  apply LinearMap.ext_on hsp
  intro x hx'
  exact (show f x ∈ (⊥ : Submodule S⟦X⟧ V) from h ▸ subset_span ⟨x, hx', rfl⟩)

/-- A horizontal Laurent-linear map between unequal slopes is zero.
Injectivity is required only of the operator on the target. -/
theorem eq_zero_of_ne (hF : HasLatticeSlope R F s) (hG : HasLatticeSlope R G t)
    (hg : Injective G) {f : M →ₗ[R⸨X⸩] N} (hf : Semiconj f F G) (hne : s ≠ t) :
    f = 0 :=
  eq_zero_of_ne_of_map_X (φ := RingHom.id R⟦X⟧) rfl
    (fun c x ↦ algebraMap_smul R⸨X⸩ c x) hF hG hg hf hne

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
