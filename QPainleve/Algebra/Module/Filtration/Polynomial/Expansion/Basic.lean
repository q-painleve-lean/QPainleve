/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Order.Int
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Expansion of an exhaustive positive row

A single cut of a positive row is enough to expand the entire module
into a punctured completion. The expansion can have a kernel. It consists
exactly of the vectors that belong to every step of this row.
-/

public noncomputable section

open scoped Pointwise PowerSeries
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z₀" => (X : R[X])
local notation "I" => Ideal.span (singleton z₀ : Set R[X])
local notation "row" => positiveStep ha hs

variable (i : {i // 0 < b i}) (n : ℤ)
    (hex : ⨆ l, F i l = ⊤)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)

include hex hz in
/-- Each cut of a single exhaustive positive row localizes to the
ambient module, even with infinitely many other rows. -/
theorem isLocalizedModule_positiveStep :
    IsLocalizedModule (Submonoid.powers z₀) (row i n).subtype := by
  have := hz.isLocalizedModule_id_powers
  have he := localized₀_eq_top_of_exhaustive (Submonoid.powers z₀) LinearMap.id
    (antitone_positiveStep ha hs i) ((iSup_positiveStep_eq_top_iff ha hs i).mpr hex)
    (fun l x hx ↦ ⟨⟨z₀, Submonoid.mem_powers _⟩, (mem_positiveStep ha hs).mpr
      (ha i i.prop (add_le_add_right (show 1 ≤ b i by exact i.prop) l)
        ((hs i i.prop l x).mpr ((mem_positiveStep ha hs).mp hx)))⟩) n
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers z₀)
    ((row i n).toLocalized₀ _ LinearMap.id) (LinearEquiv.ofTop _ he)

/-- Arbitrary positive powers shift membership by the corresponding
multiple of the weight, without a surjectivity assumption. -/
theorem X_pow_smul_mem_positiveStep_iff (k : ℕ) (x : M) :
    z₀ ^ k • x ∈ row i (n + k • b i) ↔ x ∈ row i n := by
  have h := pow_smul_mem_intersectionStep_iff (F := fun _ : Unit ↦ row i)
    (b := fun _ ↦ b i) (z := (X : R[X])) (fun _ l y ↦ by
      simp only [mem_positiveStep, hs i i.prop]) (fun _ ↦ n) k x
  simpa only [mem_intersectionStep, Pi.add_apply, Pi.smul_apply, forall_const] using h

/-- Kernel of completion on a single cut of the row. The sequence of
cuts obtained by adding whole periods is cofinal among all deeper cuts. -/
theorem of_positiveStep_eq_zero_iff
    (hsur : Function.Surjective fun x : M ↦ z₀ • x) (x : row i n) :
    of I _ x = 0 ↔ ∀ l, x.val ∈ F i l := by
  constructor
  · intro hx l
    have hl := antitone_positiveStep ha hs i (le_max_left n l)
    apply ha i i.prop (le_max_right n l)
    rw [← of_mem_range_map_inclusion_positiveStep_iff ha hs i hl, hx]
    exact Submodule.zero_mem _
  · intro hx
    rw [← LinearMap.mem_ker, ker_of_span_singleton, Submodule.mem_iInf]
    intro k
    have hx' := (mem_positiveStep ha hs (i := i)).mpr (hx (n + k • b i))
    rw [← X_pow_smul_positiveStep ha hs hsur] at hx'
    obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx'
    exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨y, hy⟩, mem_top, Subtype.ext he⟩

variable {W : Type*} [AddCommGroup W] [Module R[X] W]
    (j : AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n) →ₗ[R[X]] W)
    (hw : Function.Bijective fun w : W ↦ (X : R[X]) • w)

include hex hz hw in
/-- In a module where the coordinate acts invertibly, a map from the
completion of one cut prescribes a unique expansion of all vectors. -/
theorem existsUnique_comp_subtype_eq_comp_of_positiveStep :
    ∃! e : M →ₗ[R[X]] W, e.comp (row i n).subtype = j.comp (of I _) := by
  have := isLocalizedModule_positiveStep ha hs i n hex hz
  exact IsLocalizedModule.is_universal (Submonoid.powers z₀) (row i n).subtype _
    hw.isLocalizedModule_id_powers.map_units

variable {n} {e : M →ₗ[R[X]] W}
    (hj : Function.Injective j)
    (he : e.comp (positiveStep ha hs i n).subtype =
      j.comp (of (Ideal.span {(X : R[X])}) _))

include hex hj he in
/-- The expansion vanishes on precisely the infinite intersection of this row. -/
theorem ker_eq_iInf_positiveStep
    (hsur : Function.Surjective fun x : M ↦ z₀ • x) :
    LinearMap.ker e = ⨅ l, row i l := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, mem_positiveStep]
  have hr (y : row i n) : e y.val = 0 ↔ ∀ l, y.val ∈ F i l := by
    rw [← of_positiveStep_eq_zero_iff ha hs i n hsur]
    have hy : e y.val = j (of I _ y) := LinearMap.congr_fun he y
    rw [hy, ← map_zero j, hj.eq_iff]
  constructor
  · intro hx
    obtain ⟨l, hl⟩ := (mem_iSup_of_directed _ (ha i i.prop).directed_le (x := x)).mp
      (by rw [hex]; exact mem_top)
    let k := (n - l).toNat
    have hu : z₀ ^ k • x ∈ row i n := antitone_positiveStep ha hs i
      (Int.le_add_toNat_sub_nsmul l n i.prop)
      ((X_pow_smul_mem_positiveStep_iff ha hs i l k x).mpr ((mem_positiveStep ha hs).mpr hl))
    have ht := (hr ⟨_, hu⟩).mp (by simp only [map_smul, hx, smul_zero])
    intro t
    rw [← mem_positiveStep ha hs (i := i), ← X_pow_smul_mem_positiveStep_iff ha hs i t k]
    exact (mem_positiveStep ha hs).mpr (ht _)
  · exact fun h ↦ (hr ⟨x, (mem_positiveStep ha hs).mpr (h n)⟩).mpr h

end QPainleve
