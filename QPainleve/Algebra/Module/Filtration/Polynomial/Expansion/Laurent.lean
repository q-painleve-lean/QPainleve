/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Localization
public import TauCeti.RingTheory.Patching.Polynomial
public import TauCeti.Algebra.Module.ProjectiveLattice
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.Order.Int

/-! # The expansion over Laurent series and its power series lattices -/

public noncomputable section

open scoped Pointwise PowerSeries LaurentSeries TensorProduct
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "Pos" => {i // 0 < b i}
local notation "P" => positiveStep ha hs

attribute [local instance] powerSeriesModuleAdicCompletion
  isScalarTower_powerSeriesModuleAdicCompletion

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)


private theorem isUnit_X : IsUnit (algebraMap R[X] R⸨X⸩ z) := by
  rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩]
  exact IsLocalization.Away.algebraMap_isUnit _

section Single

variable (i : {i // 0 < b i}) (hex : ⨆ l, F i l = ⊤) (n : ℤ)
local notation "C₀" => AdicCompletion I (P i n)
local notation "W" => R⸨X⸩ ⊗[R⟦X⟧] C₀
local notation "j" => TensorProduct.mk R⟦X⟧ R⸨X⸩ C₀ 1
local notation "base" => TensorProduct.isBaseChange R⟦X⟧ C₀ R⸨X⸩

private theorem bijective_X_smul :
    Function.Bijective fun w : W ↦ z • w := by
  simpa only [algebraMap_smul] using (isUnit_X (R := R)).smul_bijective (β := W)

/-- Laurent expansion of an arbitrary vector using one completed row. -/
def positiveStepLaurentExpansion : M →ₗ[R[X]] W :=
  positiveStepExpansion ha hs hz i hex n j (bijective_X_smul ha hs i n)

local notation "e" => positiveStepLaurentExpansion ha hs hz i hex n
local notation "L(" l ")" => span R⟦X⟧ (e '' (F i l : Set M))

@[simp] theorem positiveStepLaurentExpansion_apply_coe (x : P i n) :
    e x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x :=
  positiveStepExpansion_apply_coe ha hs hz i hex n j (bijective_X_smul ha hs i n) x

local notation "extn" => positiveStepExpansion_comp_subtype ha hs hz i hex n j
  (bijective_X_smul ha hs i n)

include hz in
private theorem injective_tmul : Function.Injective (j) := by
  have hr : IsSMulRegular M z := hz.1
  exact IsLocalizedModule.injective_of_isSMulRegular_powers _
    ((isSMulRegular_algebraMap_iff R⟦X⟧).mpr (hr.submodule (P i n) z).adicCompletion)

/-- Pulling back the span of any step recovers that step exactly. -/
@[simp] theorem positiveStepLaurentExpansion_mem_span_image_iff (l : ℤ) (x : M) :
    e x ∈ L(l) ↔ x ∈ F i l :=
  positiveStepExpansion_mem_span_image_iff ha hs hz i hex n j _ (injective_tmul ha hs hz i n) l x

/-- Only the infinite intersection of this ray is lost in Laurent expansion. -/
theorem ker_positiveStepLaurentExpansion :
    LinearMap.ker (e) = ⨅ l, P i l :=
  ker_eq_iInf_positiveStep ha hs i hex ((j).restrictScalars R[X])
    (injective_tmul ha hs hz i n) extn hz.2

/-- Each cut spans the same punctured module, however far it lies from
the cut used to construct the expansion. -/
theorem span_image_positiveStepLaurentExpansion_eq_top
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i n))] (l : ℤ) :
    span R⸨X⸩ (e '' (F i l : Set M)) = ⊤ := by
  have hn : span R⸨X⸩ (e '' (F i n : Set M)) = ⊤ := by
    unfold positiveStepLaurentExpansion
    rw [← span_span_of_tower R⟦X⟧, span_image_positiveStep_eq_range ha hs i extn,
      LinearMap.coe_range]
    exact (base).span_range_eq_top
  apply top_unique
  rw [← hn]
  apply span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  let k := (l - n).toNat
  rw [SetLike.mem_coe, ← smul_mem_iff_of_isUnit _ ((isUnit_X (R := R)).pow k),
    ← map_pow, algebraMap_smul, ← map_smul]
  apply subset_span
  exact Set.mem_image_of_mem _ (ha i i.prop (Int.le_add_toNat_sub_nsmul n l i.prop)
    ((mem_positiveStep ha hs).mp ((X_pow_smul_mem_positiveStep_iff ha hs i n k x).mpr
      ((mem_positiveStep ha hs).mpr hx))))

/-- Multiplication by a coordinate power carries the span of a step
onto the span of the corresponding translated step. -/
theorem map_smulOfUnit_span_image_positiveStepLaurentExpansion (l : ℤ) (k : ℕ) :
    let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
    (L(l)).map (u.restrictScalars R⟦X⟧).toLinearMap = L(l + k • b i) := by
  intro u
  rw [Submodule.map_span, Set.image_image]
  congr 1
  have hu (x : M) : u (e x) = e (z ^ k • x) := by
    change (↑((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k) : R⸨X⸩) • e x = _
    rw [Units.val_pow_eq_pow_val, ← TauCeti.LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX,
      IsUnit.unit_spec]
    have he : algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X = algebraMap R[X] R⸨X⸩ z := by
      rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩,
        show algebraMap R[X] R⟦X⟧ z = PowerSeries.X from Polynomial.coe_X]
    rw [he, ← map_pow, algebraMap_smul, map_smul]
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (mem_positiveStep ha hs).mp ((X_pow_smul_mem_positiveStep_iff ha hs i l k x).mpr
      ((mem_positiveStep ha hs).mpr hx)), (hu x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, ← mem_positiveStep ha hs (i := i),
      ← X_pow_smul_positiveStep ha hs hz.2] at hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨y, (mem_positiveStep ha hs).mp hy, hu y⟩

private theorem finite_projective_span_of_le
    {l : ℤ} (hl : P i l ≤ P i n)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i l))]
    [Module.Projective R⟦X⟧ (AdicCompletion I (P i l))] :
    Module.Finite R⟦X⟧ ↥L(l) ∧ Module.Projective R⟦X⟧ ↥L(l) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  unfold positiveStepLaurentExpansion
  rw [span_image_positiveStep_eq_range_map_inclusion ha hs i extn hl]
  let g := (j).comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)
  let f := LinearEquiv.ofInjective g ((injective_tmul ha hs hz i n).comp
    (injective_map_inclusion_positiveStep ha hs i hl))
  exact ⟨Module.Finite.equiv f, Module.Projective.of_equiv f⟩

section Lattice

variable [hfin : ∀ l, Module.Finite R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]
    [hproj : ∀ l, Module.Projective R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- If all cuts have finite projective completions, their spans are
finite projective even outside the cut used for Laurent expansion. -/
theorem finite_projective_span_image_positiveStepLaurentExpansion (l : ℤ) :
    Module.Finite R⟦X⟧ ↥L(l) ∧ Module.Projective R⟦X⟧ ↥L(l) := by
  let k := (n - l).toNat
  have hl := antitone_positiveStep ha hs i (Int.le_add_toNat_sub_nsmul l n i.prop)
  obtain ⟨hf, hp⟩ := finite_projective_span_of_le ha hs hz i hex n hl
  let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
  let f := (u.restrictScalars R⟦X⟧).ofSubmodules L(l) L(l + k • b i)
    (map_smulOfUnit_span_image_positiveStepLaurentExpansion ha hs hz i hex n l k)
  exact ⟨Module.Finite.equiv f.symm, Module.Projective.of_equiv f.symm⟩

/-- All cuts of the row as projective lattices in one Laurent module. -/
@[expose] def positiveStepLaurentLattice (l : ℤ) : TauCeti.ProjectiveLattice R⟦X⟧ R⸨X⸩ W where
  toSubmodule := L(l)
  fg := Module.Finite.iff_fg.mp
    (finite_projective_span_image_positiveStepLaurentExpansion ha hs hz i hex n l).1
  projective := (finite_projective_span_image_positiveStepLaurentExpansion ha hs hz i hex n l).2
  span_eq_top := (span_span_of_tower _ _ _).trans
    (span_image_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)

@[simp] theorem toSubmodule_positiveStepLaurentLattice (l : ℤ) :
    (positiveStepLaurentLattice ha hs hz i hex n l).toSubmodule = L(l) := by rfl

@[simp] theorem positiveStepLaurentExpansion_mem_lattice_iff (l : ℤ) (x : M) :
    e x ∈ positiveStepLaurentLattice ha hs hz i hex n l ↔ x ∈ F i l :=
  positiveStepLaurentExpansion_mem_span_image_iff ha hs hz i hex n l x

/-- The projective lattices decrease with the cut. -/
theorem antitone_positiveStepLaurentLattice :
    Antitone (positiveStepLaurentLattice ha hs hz i hex n) := by
  intro l m hl
  rw [← TauCeti.ProjectiveLattice.toSubmodule_le_toSubmodule,
    toSubmodule_positiveStepLaurentLattice, toSubmodule_positiveStepLaurentLattice]
  exact span_mono (Set.image_mono (ha i i.prop hl))

/-- Multiplication by the Laurent coordinate realizes the prescribed
weight of the filtration on its projective lattices. -/
theorem map_smulOfUnit_positiveStepLaurentLattice (l : ℤ) (k : ℕ) :
    (positiveStepLaurentLattice ha hs hz i hex n l).map
      (LinearEquiv.smulOfUnit ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)) =
        positiveStepLaurentLattice ha hs hz i hex n (l + k • b i) := by
  apply TauCeti.ProjectiveLattice.toSubmodule_injective
  rw [TauCeti.ProjectiveLattice.toSubmodule_map, toSubmodule_positiveStepLaurentLattice,
    toSubmodule_positiveStepLaurentLattice]
  exact map_smulOfUnit_span_image_positiveStepLaurentExpansion ha hs hz i hex n l k

end Lattice

end Single

variable [Finite {i // 0 < b i}] (hex : ∀ i : {i // 0 < b i}, ⨆ l, F i l = ⊤)
    (c : {i // 0 < b i} → ℤ)
    {H : Submodule R[X] M} (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "row(" i ")" => P i (c i)

local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans (Eq.le hH) (iInf_le (fun l : Pos ↦ row(l)) i))
local notation "E(" i ")" => positiveStepLaurentExpansion ha hs hz i (hex i) (c i)

omit [Finite {i // 0 < b i}] in
include hH in
/-- The expanded chart spans the product of the power series spans of
the corresponding cuts. No flatness assumption is necessary. -/
theorem span_image_pi_positiveStepLaurentExpansion
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi fun i ↦ E(i)) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ span R⟦X⟧ (E(i) '' (F i (c i) : Set M))) := by
  have hspl := span_image_pi_positiveStepExpansion ha hs hz hex c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1)
    (fun i ↦ bijective_X_smul ha hs i (c i)) hH h
  refine le_antisymm (span_le.mpr ?_) (le_trans ?_ hspl.ge)
  · rintro _ ⟨x, hx, rfl⟩ i _
    exact subset_span ⟨x, (mem_positiveStep ha hs).mp ((hH.le.trans (iInf_le _ i)) hx), rfl⟩
  · intro y hy i _
    refine span_le.mpr ?_ (hy i (Set.mem_univ _))
    rintro _ ⟨x, hx, rfl⟩
    let u : row(i) := ⟨x, (mem_positiveStep ha hs).mpr hx⟩
    exact ⟨of I _ u, (positiveStepLaurentExpansion_apply_coe ha hs hz i (hex i) (c i) u).symm⟩

include hH in
/-- The Laurent expansions at the different rays jointly exhibit scalar
extension of the whole module whenever the chart splits on completion. -/
theorem isBaseChange_pi_positiveStepLaurentExpansion
    (h : IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i))) :
    IsBaseChange R⸨X⸩ (LinearMap.pi fun i ↦ E(i)) :=
  isBaseChange_pi_positiveStepExpansion ha hs hz hex c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1)
    (fun i ↦ bijective_X_smul ha hs i (c i)) _ hH isUnit_X
    (fun _ ↦ TensorProduct.isBaseChange _ _ _) h

end QPainleve
