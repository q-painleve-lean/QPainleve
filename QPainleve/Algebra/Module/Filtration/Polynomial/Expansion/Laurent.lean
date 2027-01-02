/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Localization
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Variable
public import TauCeti.RingTheory.Patching.Polynomial
public import TauCeti.Algebra.Module.ProjectiveLattice
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import QPainleve.Algebra.Module.LocalizedModule.Denominator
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

section Single

variable (i : {i // 0 < b i}) (hex : ⨆ l, F i l = ⊤) (n : ℤ)
local notation "C₀" => AdicCompletion I (P i n)
local notation "W" => R⸨X⸩ ⊗[R⟦X⟧] C₀
local notation "j" => TensorProduct.mk R⟦X⟧ R⸨X⸩ C₀ 1
local notation "base" => TensorProduct.isBaseChange R⟦X⟧ C₀ R⸨X⸩

/-- Laurent expansion of an arbitrary vector using one completed row. -/
def positiveStepLaurentExpansion : M →ₗ[R[X]] W :=
  positiveStepExpansion ha hs hz i hex n j
    (TauCeti.LaurentSeries.bijective_X_smul (R := R) W)

local notation "e" => positiveStepLaurentExpansion ha hs hz i hex n
local notation "L(" l ")" => span R⟦X⟧ (e '' (F i l : Set M))

theorem positiveStepLaurentExpansion_def :
    e = positiveStepExpansion ha hs hz i hex n j
      (TauCeti.LaurentSeries.bijective_X_smul (R := R) W) := by rfl

@[simp] theorem positiveStepLaurentExpansion_apply_coe (x : P i n) :
    e x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x :=
  positiveStepExpansion_apply_coe ha hs hz i hex n j
    (TauCeti.LaurentSeries.bijective_X_smul (R := R) W) x

/-- The prescribed values on the completed cut determine the Laurent expansion. -/
theorem eq_positiveStepLaurentExpansion {f : M →ₗ[R[X]] W}
    (hf : ∀ x : P i n, f x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x) : f = e :=
  eq_positiveStepExpansion ha hs hz i hex n j
    (TauCeti.LaurentSeries.bijective_X_smul (R := R) W) hf

local notation "extn" => positiveStepExpansion_comp_subtype ha hs hz i hex n j
  (TauCeti.LaurentSeries.bijective_X_smul (R := R) W)

include hz in
private theorem injective_tmul : Function.Injective (j) := by
  have hr : IsSMulRegular M z := hz.1
  exact IsLocalizedModule.injective_of_isSMulRegular_powers _
    ((isSMulRegular_algebraMap_iff R⟦X⟧).mpr (hr.submodule (P i n) z).adicCompletion)

/-- Pulling back the span of any step recovers that step exactly. -/
@[simp↓] theorem positiveStepLaurentExpansion_mem_span_image_iff (l : ℤ) (x : M) :
    e x ∈ L(l) ↔ x ∈ F i l :=
  positiveStepExpansion_mem_span_image_iff ha hs hz i hex n j _ (injective_tmul ha hs hz i n) l x

/-- Only the infinite intersection of this ray is lost in Laurent expansion. -/
theorem ker_positiveStepLaurentExpansion :
    LinearMap.ker (e) = ⨅ l, P i l :=
  ker_positiveStepExpansion ha hs hz i hex n j
    (TauCeti.LaurentSeries.bijective_X_smul (R := R) W) (injective_tmul ha hs hz i n)

include hz in
private theorem exists_deeper_shift (l : ℤ) :
    ∃ k : ℕ, n ≤ l + k • b i ∧
      Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] AdicCompletion I (P i (l + k • b i))) := by
  refine ⟨(n - l).toNat, Int.le_add_toNat_sub_nsmul l n i.prop, ?_⟩
  rw [← natCast_zsmul]
  exact nonempty_completion_positiveStep_add_zsmul ha hs hz i l _

/-- Each cut spans the punctured module once any cut has finite completion.
By default the finite cut is the one whose span is being computed. -/
theorem span_image_positiveStepLaurentExpansion_eq_top (l : ℤ) (m : ℤ := l)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i m))] :
    span R⸨X⸩ (e '' (F i l : Set M)) = ⊤ := by
  obtain ⟨k, hk, ⟨g⟩⟩ := exists_deeper_shift ha hs hz i (max n l) m
  have := Module.Finite.equiv g
  let t := m + k • b i
  have ht := antitone_positiveStep ha hs i ((le_max_left n l).trans hk)
  have hlt : l ≤ t := (le_max_right n l).trans hk
  refine top_unique (le_trans ?_ (span_mono (Set.image_mono (ha i i.prop hlt))))
  have := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i t) ↥(P i n)
  rw [positiveStepLaurentExpansion_def, ← span_span_of_tower R⟦X⟧,
    span_image_positiveStep_eq_range_map_inclusion ha hs i extn ht]
  have hu : ∀ s : Submonoid.powers z, IsUnit (algebraMap R[X] R⸨X⸩ (s : R[X])) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact (TauCeti.LaurentSeries.isUnit_X (R := R)).pow k
  rw [LinearMap.coe_range, LinearMap.coe_comp, Set.range_comp]
  refine le_of_eq (Eq.symm ?_)
  refine (span_image_eq_of_subset_of_exists_smul_mem (Submonoid.powers z)
    ((j).restrictScalars R[X]) R⸨X⸩ hu (Set.subset_univ _) ?_).trans ?_
  · intro x _
    let d := (t - n).toNat
    have hd := pow_smul_top_le_range_inclusion_positiveStep ha hs i ht
      (Int.le_add_toNat_sub_nsmul n t i.prop)
    have hy : z ^ d • x ∈ LinearMap.range (AdicCompletion.map I (Submodule.inclusion ht)) := by
      apply ker_eval_le_range_map hd
      apply pow_smul_top_le_ker_eval
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self z) d) mem_top
    exact ⟨⟨z ^ d, d, rfl⟩, hy⟩
  · rw [Set.image_univ]
    exact (base).span_range_eq_top

private theorem map_smulOfUnit_span_image_positiveStepLaurentExpansion_nat (l : ℤ) (k : ℕ) :
    let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
    (L(l)).map (u.restrictScalars R⟦X⟧).toLinearMap = L(l + k • b i) := by
  intro u
  rw [Submodule.map_span, Set.image_image]
  congr 1
  have hu (x : M) : u (e x) = e (z ^ k • x) := by
    change (↑((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k) : R⸨X⸩) • e x = _
    rw [Units.val_pow_eq_pow_val, ← TauCeti.LaurentSeries.algebraMap_X_eq_unitX,
      ← map_pow, algebraMap_smul, map_smul]
  have hrow (t : ℤ) : (F i t : Set M) = (P i t : Set M) :=
    Set.ext fun _ ↦ (mem_positiveStep ha hs).symm
  rw [hrow (l + k • b i), ← X_pow_smul_positiveStep ha hs hz.2,
    Submodule.coe_pointwise_smul, ← Set.image_smul, Set.image_image, hrow l]
  exact congrArg (fun g : M → W ↦ g '' (P i l : Set M)) (funext hu)

/-- Multiplication by a coordinate power carries the span of a step
onto the span of the corresponding translated step. -/
theorem map_smulOfUnit_span_image_positiveStepLaurentExpansion (l : ℤ) (k : ℤ) :
    let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
    (L(l)).map (u.restrictScalars R⟦X⟧).toLinearMap = L(l + k • b i) := by
  obtain ⟨t, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, natCast_zsmul]
    exact map_smulOfUnit_span_image_positiveStepLaurentExpansion_nat ha hs hz i hex n l t
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ t)
    apply (Submodule.map_symm_eq_iff (u.restrictScalars R⟦X⟧)).mpr
    simpa only [add_assoc, neg_add_cancel, add_zero] using
      map_smulOfUnit_span_image_positiveStepLaurentExpansion_nat ha hs hz i hex n
        (l + -(t • b i)) t

private theorem nonempty_completion_equiv_span_of_le
    {l : ℤ} (hl : P i l ≤ P i n)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i l))] :
    Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] ↥L(l)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  rw [positiveStepLaurentExpansion_def,
    span_image_positiveStep_eq_range_map_inclusion ha hs i extn hl]
  let g := (j).comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)
  let f := LinearEquiv.ofInjective g ((injective_tmul ha hs hz i n).comp
    (injective_map_inclusion_positiveStep ha hs i hl))
  exact ⟨f⟩

section Lattice

variable (l : ℤ) [Module.Finite R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- The completion at a cut is isomorphic to its span in the punctured module.
Only this completion needs to be finite, even if the expansion uses a different cut. -/
theorem nonempty_completion_equiv_span_image_positiveStepLaurentExpansion :
    Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] ↥L(l)) := by
  obtain ⟨k, hk, ⟨g⟩⟩ := exists_deeper_shift ha hs hz i n l
  have hl := antitone_positiveStep ha hs i hk
  have := Module.Finite.equiv g
  obtain ⟨u₀⟩ := nonempty_completion_equiv_span_of_le ha hs hz i hex n hl
  let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
  let f := (u.restrictScalars R⟦X⟧).ofSubmodules L(l) L(l + k • b i)
    (map_smulOfUnit_span_image_positiveStepLaurentExpansion_nat ha hs hz i hex n l k)
  exact ⟨(g.trans u₀).trans f.symm⟩

/-- Finiteness of the completed cut implies finiteness of its span. -/
theorem finite_span_image_positiveStepLaurentExpansion : Module.Finite R⟦X⟧ ↥L(l) :=
  Module.Finite.equiv
    (nonempty_completion_equiv_span_image_positiveStepLaurentExpansion ha hs hz i hex n l).some

variable [Module.Projective R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- Projectivity also passes from the finite completed cut to its span. -/
theorem projective_span_image_positiveStepLaurentExpansion : Module.Projective R⟦X⟧ ↥L(l) :=
  Module.Projective.of_equiv
    (nonempty_completion_equiv_span_image_positiveStepLaurentExpansion ha hs hz i hex n l).some

/-- The projective lattice of a single cut in the Laurent module. -/
def positiveStepLaurentLattice : TauCeti.ProjectiveLattice R⟦X⟧ R⸨X⸩ W where
  toSubmodule := L(l)
  fg := Module.Finite.iff_fg.mp
    (finite_span_image_positiveStepLaurentExpansion ha hs hz i hex n l)
  projective := projective_span_image_positiveStepLaurentExpansion ha hs hz i hex n l
  span_eq_top := (span_span_of_tower _ _ _).trans
    (span_image_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)

@[simp] theorem toSubmodule_positiveStepLaurentLattice :
    (positiveStepLaurentLattice ha hs hz i hex n l).toSubmodule = L(l) := by rfl

@[simp↓] theorem positiveStepLaurentExpansion_mem_lattice_iff (x : M) :
    e x ∈ positiveStepLaurentLattice ha hs hz i hex n l ↔ x ∈ F i l :=
  positiveStepLaurentExpansion_mem_span_image_iff ha hs hz i hex n l x

/-- Multiplication by the Laurent coordinate realizes the prescribed
weight of the filtration on its projective lattices. -/
theorem map_smulOfUnit_positiveStepLaurentLattice (k : ℤ) :
    let g := (nonempty_completion_positiveStep_add_zsmul ha hs hz i l k).some
    letI := Module.Finite.equiv g
    letI := Module.Projective.of_equiv g
    (positiveStepLaurentLattice ha hs hz i hex n l).map
      (LinearEquiv.smulOfUnit ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)) =
        positiveStepLaurentLattice ha hs hz i hex n (l + k • b i) := by
  intro g
  apply TauCeti.ProjectiveLattice.toSubmodule_injective
  rw [TauCeti.ProjectiveLattice.toSubmodule_map, toSubmodule_positiveStepLaurentLattice,
    toSubmodule_positiveStepLaurentLattice]
  exact map_smulOfUnit_span_image_positiveStepLaurentExpansion ha hs hz i hex n l k

end Lattice

variable [hfin : ∀ l, Module.Finite R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]
    [hproj : ∀ l, Module.Projective R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- The projective lattices decrease with the cut. -/
theorem antitone_positiveStepLaurentLattice :
    Antitone (fun l ↦ positiveStepLaurentLattice ha hs hz i hex n l) := by
  intro l m hl
  rw [← TauCeti.ProjectiveLattice.toSubmodule_le_toSubmodule,
    toSubmodule_positiveStepLaurentLattice, toSubmodule_positiveStepLaurentLattice]
  exact span_mono (Set.image_mono (ha i i.prop hl))

end Single

variable [Finite {i // 0 < b i}] (hex : ∀ i : {i // 0 < b i}, ⨆ l, F i l = ⊤)
    (c : {i // 0 < b i} → ℤ) {H : Submodule R[X] M}

local notation "row(" i ")" => P i (c i)
local notation "E(" i ")" => positiveStepLaurentExpansion ha hs hz i (hex i) (c i)

section Span

variable (hH : H ≤ ⨅ i, positiveStep ha hs i (c i))

local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans hH (iInf_le (fun l : Pos ↦ row(l)) i))

omit [Finite {i // 0 < b i}] in
include hH in
/-- The expanded chart spans the product of the power series spans of
the corresponding cuts. No flatness assumption is necessary. -/
theorem span_image_pi_positiveStepLaurentExpansion
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi fun i ↦ E(i)) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ span R⟦X⟧ (E(i) '' (F i (c i) : Set M))) :=
  span_image_pi_positiveStepExpansion_eq_pi_span ha hs c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1) hH
    (fun i ↦ E(i)) (fun i ↦ positiveStepExpansion_comp_subtype ha hs hz i (hex i) (c i) _ _) h

end Span

variable (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans (Eq.le hH) (iInf_le (fun l : Pos ↦ row(l)) i))

include hH in
/-- The Laurent expansions at the different rays jointly exhibit scalar
extension of the whole module whenever the chart splits on completion. -/
theorem isBaseChange_pi_positiveStepLaurentExpansion
    (h : IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i))) :
    IsBaseChange R⸨X⸩ (LinearMap.pi fun i ↦ E(i)) :=
  isBaseChange_pi_positiveStepExpansion ha hs hz hex c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1)
    _ hH TauCeti.LaurentSeries.isUnit_X
    (fun _ ↦ TensorProduct.isBaseChange _ _ _) h

end QPainleve
