/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Laurent
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Projective
import QPainleve.Order.Int
import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.PrimaryComponent
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Recovering every integral cut in a single punctured row

Every integral cut defines a power series submodule of the punctured
completion at an arbitrary reference cut `n`, without any finiteness or
projectivity hypothesis. When the period beginning at `l` is finite
projective over the coefficients, this submodule upgrades to a
projective lattice.
-/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries Pointwise
open Polynomial AdicCompletion Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : {i // 0 < b i})
    (hex : ⨆ n, F i n = ⊤) (n : ℤ)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "P" => positiveStep ha hs i
local notation "V(" l ")" => puncturedCompletion R ↥(P l)
local notation "A(" k ")" => AdicCompletion I (P k)
local notation "g(" k ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(k) 1
local notation "φ(" h ")" => AdicCompletion.map I (Submodule.inclusion h)
local notation "j(" l ")" => positiveStepLaurentExpansion ha hs hz i hex l

open TauCeti

section Submodule

variable (l : ℤ)

/-- The completed cut at level `l`, transported into the punctured
completion at level `n`, without finiteness or projectivity hypotheses. -/
def positiveStepPuncturedSubmodule : Submodule R⟦X⟧ V(n) :=
  (LinearMap.range (g(l))).map
    ((positiveStepExpansionEquiv ha hs i l n).restrictScalars R⟦X⟧).toLinearMap

local notation "Λ₀" => positiveStepPuncturedSubmodule ha hs i n l

/-- At its own defining cut, the transported submodule is the image of
the completion in the punctured module. -/
theorem positiveStepPuncturedSubmodule_self :
    positiveStepPuncturedSubmodule ha hs i n n = LinearMap.range (g(n)) := by
  rw [positiveStepPuncturedSubmodule, positiveStepExpansionEquiv_self]
  exact Submodule.map_id _

/-- Test any Laurent element by transporting it to its defining completion. -/
theorem mem_positiveStepPuncturedSubmodule_iff (x : V(n)) :
    x ∈ Λ₀ ↔ positiveStepExpansionEquiv ha hs i n l x ∈ LinearMap.range (g(l)) := by
  rw [positiveStepPuncturedSubmodule, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, positiveStepExpansionEquiv_symm]

/-- All integral bounds are recovered on the original module. -/
@[simp↓] theorem positiveStepLaurentExpansion_mem_positiveStepPuncturedSubmodule (x : M) :
    j(n) x ∈ Λ₀ ↔ x ∈ F i l := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  have hc := SetLike.ext_iff.mp (LinearMap.comap_range_puncturedExpansion (P l).subtype) x
  rw [range_subtype, mem_positiveStep,
    puncturedExpansion_subtype_positiveStep ha hs hz i hex l] at hc
  rw [mem_positiveStepPuncturedSubmodule_iff,
    positiveStepExpansionEquiv_positiveStepLaurentExpansion]
  exact hc

/-- Each reference cut gives the same submodule under the canonical comparison. -/
@[simp] theorem map_positiveStepPuncturedSubmodule (k : ℤ) :
    (Λ₀).map ((positiveStepExpansionEquiv ha hs i n k).toLinearMap.restrictScalars R⟦X⟧) =
      positiveStepPuncturedSubmodule ha hs i k l := by
  ext x
  rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, positiveStepExpansionEquiv_symm,
    mem_positiveStepPuncturedSubmodule_iff, mem_positiveStepPuncturedSubmodule_iff,
    ← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans]

/-- Every transported cut spans the punctured Laurent module. -/
theorem span_positiveStepPuncturedSubmodule_eq_top :
    span R⸨X⸩ (Λ₀ : Set V(n)) = ⊤ := by
  change span R⸨X⸩
    (positiveStepExpansionEquiv ha hs i l n '' (LinearMap.range (g(l)) : Set V(l))) = ⊤
  rw [Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]
  rw [LinearMap.coe_range]
  exact (TensorProduct.isBaseChange R⟦X⟧ A(l) R⸨X⸩).span_range_eq_top

/-- In any model containing the defining step, the transported cut is the image
of the completed inclusion followed by the canonical map to the punctured module. -/
theorem positiveStepPuncturedSubmodule_eq_map_range (h : P l ≤ P n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
    Λ₀ = (LinearMap.range ((φ(h)).restrictScalars R⟦X⟧)).map (g(n)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
  rw [positiveStepPuncturedSubmodule, ← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  have he := positiveStepExpansionEquiv_tmul ha hs i (le_refl (P l)) h x
  rw [show Submodule.inclusion (le_refl (P l)) = LinearMap.id from rfl,
    AdicCompletion.map_id, LinearMap.id_apply] at he
  exact he

/-- Inclusion of transported cuts is equivalent to inclusion of the
corresponding bounds on the original module, even with coordinate torsion. -/
@[simp] theorem positiveStepPuncturedSubmodule_le_iff (k : ℤ) :
    Λ₀ ≤ positiveStepPuncturedSubmodule ha hs i n k ↔ F i l ≤ F i k := by
  let r := min l k
  have hl : r ≤ l := min_le_left _ _
  have hk : r ≤ k := min_le_right _ _
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P r)
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P k) ↥(P r)
  have ht := antitone_positiveStep ha hs i
  rw [← Submodule.map_le_map_iff_of_injective
      (f := (positiveStepExpansionEquiv ha hs i n r).toLinearMap.restrictScalars R⟦X⟧)
      (positiveStepExpansionEquiv ha hs i n r).injective,
    map_positiveStepPuncturedSubmodule, map_positiveStepPuncturedSubmodule,
    positiveStepPuncturedSubmodule_eq_map_range ha hs i r l (ht hl),
    positiveStepPuncturedSubmodule_eq_map_range ha hs i r k (ht hk)]
  let c := (k - r).toNat
  have hb := pow_smul_top_le_range_inclusion_positiveStep ha hs i (ht hk)
    (Int.le_add_toNat_sub_nsmul r k i.prop)
  have hker : LinearMap.ker (g(r)) ≤ LinearMap.range ((φ(ht hk)).restrictScalars R⟦X⟧) := by
    intro y hy
    let := isLocalizedModule_puncturedCompletion R ↥(P r)
    obtain ⟨d, hd⟩ := (IsLocalizedModule.Away.eq_zero_iff (f := z)
      ((g(r)).restrictScalars R[X])).mp (LinearMap.mem_ker.mp hy)
    obtain ⟨u, hu, he⟩ := exists_pow_smul_eq_zero_and_mkQ_eq_eval y hd c
    have hu_mem : u ∈ LinearMap.range (Submodule.inclusion (ht hk)) := by
      rw [range_inclusion, mem_comap, coe_subtype,
        ← X_pow_smul_mem_positiveStep_iff ha hs i k d,
        show z ^ d • u.val = 0 from congrArg Subtype.val hu]
      exact zero_mem _
    exact (mem_range_map_iff_of_eval_eq hb he.symm).mpr hu_mem
  rw [map_le_iff_le_comap, Submodule.comap_map_eq_self hker]
  change LinearMap.range (φ(ht hl)) ≤ LinearMap.range (φ(ht hk)) ↔ F i l ≤ F i k
  refine (range_map_le_iff_of_pow_smul_top_le_range hb (Submodule.inclusion (ht hl))).trans ?_
  rw [range_inclusion, range_inclusion, comap_subtype_le_iff, inf_eq_right.mpr (ht hl),
    inf_eq_right.mpr (ht hk), ← restrictScalars_le R, restrictScalars_positiveStep,
    restrictScalars_positiveStep]

/-- Advancing a period multiplies the transported cut by the coordinate. -/
theorem positiveStepPuncturedSubmodule_add_eq_X_smul (hzs : Function.Surjective fun x : M ↦ z • x) :
    positiveStepPuncturedSubmodule ha hs i n (l + b i) = (PowerSeries.X : R⟦X⟧) • Λ₀ := by
  let T := positiveStepExpansionEquiv ha hs i n l
  apply map_injective_of_injective (f := T.toLinearMap.restrictScalars R⟦X⟧) T.injective
  have h : l ≤ l + b i := le_add_of_nonneg_right i.prop.le
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P (l + b i)) ↥(P l)
  have he := range_map_inclusion_positiveStep_powerSeries ha hs hzs i l 1
  rw [one_smul] at he
  rw [map_pointwise_smul, map_positiveStepPuncturedSubmodule, map_positiveStepPuncturedSubmodule,
    positiveStepPuncturedSubmodule_eq_map_range ha hs i l (l + b i)
      (antitone_positiveStep ha hs i h),
    he (antitone_positiveStep ha hs i h), pow_one, Submodule.map_pointwise_smul, Submodule.map_top,
    positiveStepPuncturedSubmodule_self]

include hex in
/-- Under Laurent generation by the expansion, the filtration bound determines
the entire power series submodule, even when the expansion has a kernel or the
completion is not finite. -/
theorem eq_positiveStepPuncturedSubmodule_iff (hsp : span R⸨X⸩ (Set.range j(n)) = ⊤)
    (K : Submodule R⟦X⟧ V(n)) :
    K = Λ₀ ↔ ∀ x, j(n) x ∈ K ↔ x ∈ F i l := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  let T := (positiveStepExpansionEquiv ha hs i n l).restrictScalars R⟦X⟧
  have hspl : span R⸨X⸩ (Set.range (P l).subtype.puncturedExpansion) = ⊤ := by
    rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex l]
    exact (span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex n l).mp hsp
  rw [← (Submodule.map_injective_of_injective (f := T.toLinearMap) T.injective).eq_iff,
    show (Λ₀).map T.toLinearMap = LinearMap.range (g(l)) by
      simpa only [T, LinearEquiv.restrictScalars_toLinearMap,
        positiveStepPuncturedSubmodule_self] using
          map_positiveStepPuncturedSubmodule ha hs i n l l,
    LinearMap.eq_range_mk_one_iff_of_span_range_puncturedExpansion (P l).subtype hspl]
  refine forall_congr' fun x ↦ ?_
  rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex l, range_subtype, mem_positiveStep,
    Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply,
    positiveStepExpansionEquiv_symm, positiveStepExpansionEquiv_positiveStepLaurentExpansion]

/-- The transported completion is generated by the original step exactly
when the Laurent expansions span the punctured module. This criterion does
not require a finite completion or an injective expansion. -/
theorem positiveStepPuncturedSubmodule_eq_span_iff :
    Λ₀ = span R⟦X⟧ (j(n) '' (F i l : Set M)) ↔ span R⸨X⸩ (Set.range j(n)) = ⊤ := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  let T := (positiveStepExpansionEquiv ha hs i n l).restrictScalars R⟦X⟧
  have hmap : (span R⟦X⟧ (j(n) '' (F i l : Set M))).map T.toLinearMap =
      span R⟦X⟧ ((P l).subtype.puncturedExpansion '' Set.range (P l).subtype) := by
    rw [Submodule.map_span, ← Set.image_comp,
      show (F i l : Set M) = Set.range (P l).subtype by
        rw [← LinearMap.coe_range, Submodule.range_subtype]
        exact Set.ext fun _ ↦ (mem_positiveStep ha hs).symm]
    congr 1
    ext y
    simp only [Set.mem_image, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, T,
      positiveStepExpansionEquiv_positiveStepLaurentExpansion,
      puncturedExpansion_subtype_positiveStep ha hs hz i hex l]
  rw [← (Submodule.map_injective_of_injective (f := T.toLinearMap) T.injective).eq_iff,
    show (Λ₀).map T.toLinearMap = LinearMap.range (g(l)) by
      simpa only [T, LinearEquiv.restrictScalars_toLinearMap,
        positiveStepPuncturedSubmodule_self] using
          map_positiveStepPuncturedSubmodule ha hs i n l l,
    hmap, eq_comm,
    LinearMap.span_image_puncturedExpansion_range_eq_range_mk_one_iff (P l).subtype,
    puncturedExpansion_subtype_positiveStep ha hs hz i hex l,
    span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex l n]

end Submodule

variable (l : ℤ)
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]
    [Module.Projective R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- Under the finite projective hypotheses, the projective lattice has
`positiveStepPuncturedSubmodule` as its underlying power series submodule. -/
theorem toSubmodule_positiveStepLaurentLattice_eq_positiveStepPuncturedSubmodule :
    (positiveStepLaurentLattice ha hs hz i hex n l).toSubmodule =
      positiveStepPuncturedSubmodule ha hs i n l := by
  rw [toSubmodule_positiveStepLaurentLattice,
    ← (positiveStepPuncturedSubmodule_eq_span_iff ha hs hz i hex n l).mpr
      (span_range_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)]

/-- For an exhaustive row, the lattice from the completed model agrees
with the lattice obtained by expanding all sections at any reference cut. -/
theorem map_puncturedCompletionLattice_eq_positiveStepLaurentLattice :
    (puncturedCompletionLattice R ↥(P l)).map (positiveStepExpansionEquiv ha hs i l n) =
      positiveStepLaurentLattice ha hs hz i hex n l := by
  apply ProjectiveLattice.toSubmodule_injective
  rw [ProjectiveLattice.toSubmodule_map, toSubmodule_puncturedCompletionLattice,
    toSubmodule_positiveStepLaurentLattice_eq_positiveStepPuncturedSubmodule,
    positiveStepPuncturedSubmodule]

/-- The projective lattice at every step is independent of the reference
cut. Neither reference completion is required to be finite. -/
@[simp] theorem map_positiveStepLaurentLattice (k : ℤ) :
    (positiveStepLaurentLattice ha hs hz i hex n l).map (positiveStepExpansionEquiv ha hs i n k) =
      positiveStepLaurentLattice ha hs hz i hex k l := by
  rw [← map_puncturedCompletionLattice_eq_positiveStepLaurentLattice,
    ← map_puncturedCompletionLattice_eq_positiveStepLaurentLattice,
    ← ProjectiveLattice.map_trans, positiveStepExpansionEquiv_trans]

end QPainleve
