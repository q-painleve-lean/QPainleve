/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.ChangeCut
public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Basic
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Projective
import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
import QPainleve.Order.Int
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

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
local notation "j(" l ")" => positiveStepExpansion ha hs hz i hex l

open TauCeti

section Submodule

variable (l : ℤ)

/-- The completed cut at level `l`, transported into the punctured
completion at level `n`, without finiteness or projectivity hypotheses. -/
def positiveStepSubmodule : Submodule R⟦X⟧ V(n) :=
  (LinearMap.range (g(l))).map
    ((positiveStepExpansionEquiv ha hs i l n).restrictScalars R⟦X⟧).toLinearMap

local notation "Λ₀" => positiveStepSubmodule ha hs i n l

/-- Test any Laurent element by transporting it to its defining completion. -/
theorem mem_positiveStepSubmodule_iff (x : V(n)) :
    x ∈ Λ₀ ↔ positiveStepExpansionEquiv ha hs i n l x ∈ LinearMap.range (g(l)) := by
  rw [positiveStepSubmodule, Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply,
    positiveStepExpansionEquiv_symm]

/-- All integral bounds are recovered on the original module. -/
@[simp↓] theorem positiveStepExpansion_mem_positiveStepSubmodule (x : M) :
    j(n) x ∈ Λ₀ ↔ x ∈ F i l := by
  rw [mem_positiveStepSubmodule_iff, positiveStepExpansionEquiv_apply,
    positiveStepExpansion_mem_range_iff]

/-- Each reference cut gives the same submodule under the canonical comparison. -/
@[simp] theorem map_positiveStepSubmodule (k : ℤ) :
    (Λ₀).map ((positiveStepExpansionEquiv ha hs i n k).toLinearMap.restrictScalars R⟦X⟧) =
      positiveStepSubmodule ha hs i k l := by
  ext x
  rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, positiveStepExpansionEquiv_symm,
    mem_positiveStepSubmodule_iff, mem_positiveStepSubmodule_iff,
    ← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans]

/-- Every transported cut spans the punctured Laurent module. -/
theorem span_positiveStepSubmodule_eq_top :
    span R⸨X⸩ (Λ₀ : Set V(n)) = ⊤ := by
  change span R⸨X⸩
    (positiveStepExpansionEquiv ha hs i l n '' (LinearMap.range (g(l)) : Set V(l))) = ⊤
  rw [Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]
  simpa only [Set.image_univ, LinearMap.coe_range] using
    span_eq_top_of_isLocalizedModule R⸨X⸩ (.powers (PowerSeries.X : R⟦X⟧)) (g(l)) span_univ

/-- In any model containing the defining step, the transported cut is the image
of the completed inclusion followed by the canonical map to the punctured module. -/
theorem positiveStepSubmodule_eq_map_range (h : P l ≤ P n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
    Λ₀ = (LinearMap.range ((φ(h)).restrictScalars R⟦X⟧)).map (g(n)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
  rw [positiveStepSubmodule, ← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  have he := positiveStepExpansionEquiv_tmul ha hs i (le_refl (P l)) h x
  rw [show Submodule.inclusion (le_refl (P l)) = LinearMap.id from rfl,
    AdicCompletion.map_id, LinearMap.id_apply] at he
  exact he

/-- Inclusion of transported cuts is equivalent to inclusion of the
corresponding bounds on the original module. -/
@[simp] theorem positiveStepSubmodule_le_iff (hzi : Function.Injective fun x : M ↦ z • x) (k : ℤ) :
    Λ₀ ≤ positiveStepSubmodule ha hs i n k ↔ F i l ≤ F i k := by
  let r := min l k
  have hl : r ≤ l := min_le_left _ _
  have hk : r ≤ k := min_le_right _ _
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P r)
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P k) ↥(P r)
  have ht := antitone_positiveStep ha hs i
  rw [← Submodule.map_le_map_iff_of_injective
      (f := (positiveStepExpansionEquiv ha hs i n r).toLinearMap.restrictScalars R⟦X⟧)
      (positiveStepExpansionEquiv ha hs i n r).injective,
    map_positiveStepSubmodule, map_positiveStepSubmodule,
    positiveStepSubmodule_eq_map_range ha hs i r l (ht hl),
    positiveStepSubmodule_eq_map_range ha hs i r k (ht hk),
    map_le_map_iff_of_injective
      (injective_mk_one_puncturedCompletion (IsSMulRegular.submodule (P r) z hzi))]
  have hb := pow_smul_top_le_range_inclusion_positiveStep ha hs i (ht hk)
    (Int.le_add_toNat_sub_nsmul r k i.prop)
  refine (range_map_le_iff_of_pow_smul_top_le_range hb (Submodule.inclusion (ht hl))).trans ?_
  rw [range_inclusion, range_inclusion, comap_subtype_le_iff, inf_eq_right.mpr (ht hl),
    inf_eq_right.mpr (ht hk), ← restrictScalars_le R, restrictScalars_positiveStep,
    restrictScalars_positiveStep]

/-- Advancing a period multiplies the transported cut by the coordinate. -/
theorem positiveStepSubmodule_add_eq_X_smul (hzs : Function.Surjective fun x : M ↦ z • x) :
    positiveStepSubmodule ha hs i n (l + b i) = (PowerSeries.X : R⟦X⟧) • Λ₀ := by
  let T := positiveStepExpansionEquiv ha hs i n l
  apply map_injective_of_injective (f := T.toLinearMap.restrictScalars R⟦X⟧) T.injective
  have h : l ≤ l + b i := le_add_of_nonneg_right i.prop.le
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P (l + b i)) ↥(P l)
  have he := range_map_inclusion_positiveStep_powerSeries ha hs hzs i l 1
  rw [one_smul] at he
  rw [map_pointwise_smul, map_positiveStepSubmodule, map_positiveStepSubmodule,
    positiveStepSubmodule_eq_map_range ha hs i l (l + b i) (antitone_positiveStep ha hs i h),
    he (antitone_positiveStep ha hs i h), pow_one, Submodule.map_pointwise_smul, Submodule.map_top,
    positiveStepSubmodule, positiveStepExpansionEquiv_self]
  rw [show ((LinearEquiv.refl R⸨X⸩ V(l)).restrictScalars R⟦X⟧).toLinearMap = LinearMap.id from rfl,
    Submodule.map_id]

/-- When the completion at the defining cut is finite, the transported cut
is generated by sections meeting its bound. -/
theorem positiveStepSubmodule_eq_span
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))] :
    Λ₀ = span R⟦X⟧ (j(n) '' (F i l : Set M)) := by
  rw [positiveStepSubmodule, ← span_image_positiveStepExpansion ha hs hz i hex l,
    Submodule.map_span, Set.image_image]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    positiveStepExpansionEquiv_apply]

include hex in
/-- Under Laurent generation by the expansion, the filtration bound determines
the entire power series submodule, even when the expansion has a kernel or the
completion is not finite. -/
theorem eq_positiveStepSubmodule_iff (hsp : span R⸨X⸩ (Set.range j(n)) = ⊤)
    (K : Submodule R⟦X⟧ V(n)) :
    K = Λ₀ ↔ ∀ x, j(n) x ∈ K ↔ x ∈ F i l := by
  refine ⟨fun h x ↦ h ▸ positiveStepExpansion_mem_positiveStepSubmodule ha hs hz i hex n l x,
    fun h ↦ ?_⟩
  have he (y : M) : j(n) (z • y) = (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) • j(n) y := by
    rw [positiveStepExpansion_X_smul, Units.smul_def,
      ← TauCeti.LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX,
      IsUnit.unit_spec, IsScalarTower.algebraMap_smul]
  have hpow (k : ℕ) (y : M) :
      j(n) (z ^ k • y) = (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k • j(n) y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, he, ih, pow_succ', mul_smul]
  have hK : span R⸨X⸩ (K : Set V(n)) = ⊤ := by
    rw [eq_top_iff, ← hsp, span_le]
    rintro _ ⟨x, rfl⟩
    let := isLocalizedModule_positiveStep ha hs hz i hex l
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalizedModule.mk'_surjective (.powers z) (P l).subtype x
    obtain ⟨k, hk⟩ := s.prop
    dsimp only at hk
    have hxk : z ^ k • x ∈ F i l := by
      rw [← mem_positiveStep ha hs, hk, ← hy]
      change s • IsLocalizedModule.mk' (P l).subtype y s ∈ P l
      rw [IsLocalizedModule.mk'_cancel']
      exact y.prop
    have hmem : (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k • j(n) x ∈ K := by
      rw [← hpow]
      exact (h _).mpr hxk
    have hspan := (span R⸨X⸩ (K : Set V(n))).smul_mem
      (((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)⁻¹ : R⸨X⸩ˣ) (subset_span hmem)
    exact SetLike.mem_coe.mpr (by simpa only [← Units.smul_def, inv_smul_smul] using hspan)
  have h1 := (j(n)).span_image_preimage_eq_of_span_eq (L := K)
    (unitX_smul_range_positiveStepExpansion ha hs hz i hex n) (hK.trans hsp.symm)
  have h2 := (j(n)).span_image_preimage_eq_of_span_eq (L := Λ₀)
    (unitX_smul_range_positiveStepExpansion ha hs hz i hex n)
    ((span_positiveStepSubmodule_eq_top ha hs i n l).trans hsp.symm)
  have hpre : j(n) ⁻¹' (K : Set V(n)) = j(n) ⁻¹' (Λ₀ : Set V(n)) :=
    Set.ext fun x ↦ (h x).trans
      (positiveStepExpansion_mem_positiveStepSubmodule ha hs hz i hex n l x).symm
  rw [← h1, hpre, h2]

end Submodule

section Lattice

variable (l : ℤ)
    [Module.Finite R ((F i l).Subquotient (F i (l + b i)))]
    [Module.Projective R ((F i l).Subquotient (F i (l + b i)))]

/-- The projective lattice at level `l`, transported into the punctured
completion at level `n`. -/
def positiveStepLattice : ProjectiveLattice R⟦X⟧ R⸨X⸩ V(n) := by
  have h := finite_projective_positiveStepCompletion ha hs hz i l
  letI := h.1
  letI := h.2
  exact (puncturedCompletionLattice R ↥(P l)).map (positiveStepExpansionEquiv ha hs i l n)

local notation "Λ" => positiveStepLattice ha hs hz i n l

/-- The underlying power series submodule of the projective lattice is the
unconditional transported cut. -/
@[simp] theorem toSubmodule_positiveStepLattice_eq_positiveStepSubmodule :
    (Λ).toSubmodule = positiveStepSubmodule ha hs i n l := by
  obtain ⟨hfin, hp⟩ := finite_projective_positiveStepCompletion ha hs hz i l
  rw [positiveStepLattice, ProjectiveLattice.toSubmodule_map,
    toSubmodule_puncturedCompletionLattice, positiveStepSubmodule]

/-- Test any Laurent element by transporting it to its defining completion. -/
theorem mem_positiveStepLattice_iff (x : V(n)) :
    x ∈ Λ ↔ positiveStepExpansionEquiv ha hs i n l x ∈ LinearMap.range (g(l)) := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    mem_positiveStepSubmodule_iff]

/-- All integral bounds are recovered on the original module. -/
@[simp↓] theorem positiveStepExpansion_mem_positiveStepLattice (x : M) :
    j(n) x ∈ Λ ↔ x ∈ F i l := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    positiveStepExpansion_mem_positiveStepSubmodule]

/-- Every recovered lattice is generated by sections meeting its own bound. -/
theorem toSubmodule_positiveStepLattice :
    (Λ).toSubmodule = span R⟦X⟧ (j(n) '' (F i l : Set M)) := by
  obtain ⟨hfin, hp⟩ := finite_projective_positiveStepCompletion ha hs hz i l
  rw [toSubmodule_positiveStepLattice_eq_positiveStepSubmodule, positiveStepSubmodule_eq_span]

/-- Each reference cut gives the same lattice under the canonical
comparison. No finiteness at either reference index is required. -/
@[simp] theorem map_positiveStepLattice (k : ℤ) :
    (Λ).map (positiveStepExpansionEquiv ha hs i n k) = positiveStepLattice ha hs hz i k l := by
  rw [positiveStepLattice, positiveStepLattice, ← ProjectiveLattice.map_trans,
    positiveStepExpansionEquiv_trans]

include hex in
/-- The filtration bound determines the entire power series submodule,
even when the expansion has a kernel. -/
theorem eq_positiveStepLattice_iff (K : Submodule R⟦X⟧ V(n)) :
    K = (Λ).toSubmodule ↔ ∀ x, j(n) x ∈ K ↔ x ∈ F i l := by
  obtain ⟨hfin, hp⟩ := finite_projective_positiveStepCompletion ha hs hz i l
  rw [toSubmodule_positiveStepLattice_eq_positiveStepSubmodule]
  exact eq_positiveStepSubmodule_iff ha hs hz i hex n l
    (span_range_positiveStepExpansion_of_finite_at ha hs hz i hex l n) K

/-- In any model containing the defining step, the lattice is the image of
the completed inclusion followed by the canonical map to the punctured module. -/
theorem toSubmodule_positiveStepLattice_of_le (h : P l ≤ P n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
    (Λ).toSubmodule = (LinearMap.range ((φ(h)).restrictScalars R⟦X⟧)).map (g(n)) := by
  rw [toSubmodule_positiveStepLattice_eq_positiveStepSubmodule]
  exact positiveStepSubmodule_eq_map_range ha hs i n l h

/-- Inclusion of recovered lattices is equivalent to inclusion of the
corresponding bounds on the original module. -/
@[simp] theorem positiveStepLattice_le_iff (k : ℤ)
    [Module.Finite R ((F i k).Subquotient (F i (k + b i)))]
    [Module.Projective R ((F i k).Subquotient (F i (k + b i)))] :
    Λ ≤ positiveStepLattice ha hs hz i n k ↔ F i l ≤ F i k := by
  rw [← ProjectiveLattice.toSubmodule_le_toSubmodule,
    toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    positiveStepSubmodule_le_iff ha hs i n l hz.1]

/-- Advancing a period multiplies the recovered lattice by the coordinate. -/
theorem toSubmodule_positiveStepLattice_add_eq_X_smul :
    let e := positiveStepPeriodShiftEquiv hs hz.2 i l
    letI := Module.Finite.equiv e
    letI := Module.Projective.of_equiv e
    (positiveStepLattice ha hs hz i n (l + b i)).toSubmodule =
      (PowerSeries.X : R⟦X⟧) • (Λ).toSubmodule := by
  intro e
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv e
  rw [toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    toSubmodule_positiveStepLattice_eq_positiveStepSubmodule,
    positiveStepSubmodule_add_eq_X_smul ha hs i n l hz.2]

end Lattice

end QPainleve
