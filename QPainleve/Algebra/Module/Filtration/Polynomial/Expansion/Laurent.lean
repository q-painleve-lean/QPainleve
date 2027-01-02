/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.ChangeCut
public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Localization
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Variable
public import TauCeti.RingTheory.Patching.Polynomial
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.Algebra.Module.LocalizedModule.Denominator
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.Group.Action.Pow
import QPainleve.LinearAlgebra.Span.Image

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
local notation "j₀" => LinearMap.restrictScalars R[X] j

/-- Laurent expansion of an arbitrary vector using one completed row. -/
def positiveStepLaurentExpansion : M →ₗ[R[X]] W :=
  letI := isLocalizedModule_positiveStep ha hs i n hex hz
  LinearMap.puncturedExpansion (P i n).subtype

local notation "e" => positiveStepLaurentExpansion ha hs hz i hex n
local notation "L(" l ")" => span R⟦X⟧ (e '' (F i l : Set M))

@[simp] theorem positiveStepLaurentExpansion_apply_coe (x : P i n) :
    e x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x := by
  let := isLocalizedModule_positiveStep ha hs i n hex hz
  exact LinearMap.puncturedExpansion_apply (P i n).subtype x

/-- The prescribed values on the completed cut determine the Laurent expansion. -/
theorem eq_positiveStepLaurentExpansion {f : M →ₗ[R[X]] W}
    (hf : ∀ x : P i n, f x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x) : f = e := by
  let := isLocalizedModule_positiveStep ha hs i n hex hz
  exact LinearMap.eq_puncturedExpansion (P i n).subtype hf

/-- On any positive step, the general punctured expansion agrees with the
row-specific Laurent expansion. -/
theorem puncturedExpansion_subtype_positiveStep
    [IsLocalizedModule (Submonoid.powers (X : R[X])) (P i n).subtype] :
    (P i n).subtype.puncturedExpansion = e :=
  eq_positiveStepLaurentExpansion ha hs hz i hex n
    (fun y ↦ LinearMap.puncturedExpansion_apply (P i n).subtype y)

private theorem positiveStepLaurentExpansion_eq_positiveStepExpansion :
    e = positiveStepExpansion ha hs hz i hex n j₀
      (laurentSeries_X_smul_bijective (R := R) W) :=
  eq_positiveStepExpansion ha hs hz i hex n j₀
    (laurentSeries_X_smul_bijective (R := R) W)
    (positiveStepLaurentExpansion_apply_coe ha hs hz i hex n)

local notation "inj" => injective_mk_one_puncturedCompletion
  (IsSMulRegular.submodule (P i n) z (Function.Bijective.injective hz))

/-- Pulling back the span of any step recovers that step exactly. -/
@[simp↓] theorem positiveStepLaurentExpansion_mem_span_image_iff (l : ℤ) (x : M) :
    e x ∈ L(l) ↔ x ∈ F i l := by
  rw [positiveStepLaurentExpansion_eq_positiveStepExpansion]
  exact positiveStepExpansion_mem_span_image_iff ha hs hz i hex n j _ (inj) l x

/-- Only the infinite intersection of this ray is lost in Laurent expansion. -/
theorem ker_positiveStepLaurentExpansion :
    LinearMap.ker (e) = ⨅ l, P i l := by
  rw [positiveStepLaurentExpansion_eq_positiveStepExpansion]
  exact ker_positiveStepExpansion ha hs hz i hex n j₀
    (laurentSeries_X_smul_bijective (R := R) W) (inj)

@[simp↓] theorem positiveStepExpansionEquiv_positiveStepLaurentExpansion (l : ℤ) (x : M) :
    positiveStepExpansionEquiv ha hs i n l (e x) =
      positiveStepLaurentExpansion ha hs hz i hex l x := by
  let r := max n l
  have hn := antitone_positiveStep ha hs i (le_max_left n l)
  have hl := antitone_positiveStep ha hs i (le_max_right n l)
  let T := ((positiveStepExpansionEquiv ha hs i n l).toLinearMap.restrictScalars
    R⟦X⟧).restrictScalars R[X]
  have he : T.comp e = positiveStepLaurentExpansion ha hs hz i hex l := by
    let := isLocalizedModule_positiveStep ha hs i r hex hz
    let := isLocalizedModule_puncturedCompletion R ↥(P i l)
    apply IsLocalizedModule.linearMap_ext (.powers z) (P i r).subtype
      ((TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P i l)) 1).restrictScalars R[X])
    ext y
    change positiveStepExpansionEquiv ha hs i n l (e (Submodule.inclusion hn y).val) =
      positiveStepLaurentExpansion ha hs hz i hex l (Submodule.inclusion hl y).val
    rw [positiveStepLaurentExpansion_apply_coe, positiveStepLaurentExpansion_apply_coe,
      ← AdicCompletion.map_of I (Submodule.inclusion hn),
      ← AdicCompletion.map_of I (Submodule.inclusion hl)]
    exact positiveStepExpansionEquiv_tmul ha hs i hn hl (of I _ y)
  exact LinearMap.congr_fun he x

/-- Laurent generation by the expanded module is independent of the reference cut. -/
theorem span_range_positiveStepLaurentExpansion_eq_top_iff (l : ℤ) :
    span R⸨X⸩ (Set.range e) = ⊤ ↔
      span R⸨X⸩ (Set.range (positiveStepLaurentExpansion ha hs hz i hex l)) = ⊤ := by
  have hr : Set.range (positiveStepLaurentExpansion ha hs hz i hex l) =
      positiveStepExpansionEquiv ha hs i n l '' Set.range e := by
    rw [← Set.range_comp]
    exact congrArg Set.range
      (funext fun x ↦
        (positiveStepExpansionEquiv_positiveStepLaurentExpansion ha hs hz i hex n l x).symm)
  rw [hr, Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]

/-- When expanded sections span the source, compatibility with expansion
on the original module determines the comparison uniquely. -/
theorem eq_positiveStepExpansionEquiv_iff (hsp : span R⸨X⸩ (Set.range e) = ⊤)
    (l : ℤ) (f : W →ₗ[R⸨X⸩] puncturedCompletion R ↥(P i l)) :
    f = (positiveStepExpansionEquiv ha hs i n l).toLinearMap ↔
      ∀ x, f (e x) = positiveStepLaurentExpansion ha hs hz i hex l x := by
  refine ⟨fun h x ↦
    h.symm ▸ positiveStepExpansionEquiv_positiveStepLaurentExpansion ha hs hz i hex n l x,
    fun h ↦ ?_⟩
  apply LinearMap.ext_on_range hsp
  intro x
  exact (h x).trans
    (positiveStepExpansionEquiv_positiveStepLaurentExpansion ha hs hz i hex n l x).symm

/-- Clearing denominators shows that any cut has the same Laurent span
as the full expansion, without finiteness hypotheses. -/
theorem span_image_positiveStepLaurentExpansion_eq_span_range (l : ℤ) :
    span R⸨X⸩ (e '' (F i l : Set M)) = span R⸨X⸩ (Set.range e) := by
  refine (span_image_eq_of_subset_of_exists_smul_mem (Submonoid.powers z) e R⸨X⸩
    (laurentSeries_isUnit_algebraMap_X (R := R)).algebraMap_powers
    (Set.subset_univ _) fun x _ ↦ ?_).trans (by rw [Set.image_univ])
  obtain ⟨k, hx, -⟩ := exists_X_pow_smul_mem_positiveStep ha hs i hex l l x
  exact ⟨⟨z ^ k, k, rfl⟩, (mem_positiveStep ha hs).mp hx⟩

/-- The Laurent expansion spans the punctured module once any cut has
finite completion. By default that cut is the reference cut itself. -/
theorem span_range_positiveStepLaurentExpansion_eq_top (m : ℤ := n)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i m))] :
    span R⸨X⸩ (Set.range e) = ⊤ := by
  have hm : span R⸨X⸩ (Set.range (positiveStepLaurentExpansion ha hs hz i hex m)) = ⊤ := by
    let := isLocalizedModule_positiveStep ha hs i m hex hz
    rw [← puncturedExpansion_subtype_positiveStep ha hs hz i hex m]
    exact LinearMap.span_range_puncturedExpansion_eq_top (P i m).subtype
  exact (span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex m n).mp hm

/-- Each cut spans the punctured module once any cut has finite completion.
By default the finite cut is the one whose span is being computed. -/
theorem span_image_positiveStepLaurentExpansion_eq_top (l : ℤ) (m : ℤ := l)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i m))] :
    span R⸨X⸩ (e '' (F i l : Set M)) = ⊤ :=
  (span_image_positiveStepLaurentExpansion_eq_span_range ha hs hz i hex n l).trans
    (span_range_positiveStepLaurentExpansion_eq_top ha hs hz i hex n m)

/-- Multiplication by a coordinate power carries the span of a step
onto the span of the corresponding translated step. -/
theorem map_smulOfUnit_span_image_positiveStepLaurentExpansion (l : ℤ) (k : ℤ) :
    let u := LinearEquiv.smulOfUnit (M := W) ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)
    (L(l)).map (u.restrictScalars R⟦X⟧).toLinearMap = L(l + k • b i) := by
  have hrow (t : ℤ) : (F i t : Set M) = (P i t : Set M) :=
    Set.ext fun _ ↦ (mem_positiveStep ha hs).symm
  have shift (t : ℤ) : (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) • L(t) = L(t + b i) := by
    rw [hrow t, hrow (t + b i), ← X_smul_positiveStep ha hs hz.2,
      Submodule.coe_pointwise_smul]
    symm
    refine Function.Semiconj.span_image_smul (f := ⇑e) (u := z)
      (v := (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ)) ?_ R⟦X⟧ _
    exact (e).map_X_smul_eq_unitX_smul
  have h := TauCeti.zpow_smul_eq_add_zsmul (c := fun t ↦ L(t)) shift k l
  rw [Units.smul_def, Submodule.pointwise_smul_def] at h
  exact h

/-- All integral bounds are recovered on the original module. -/
@[simp↓] theorem positiveStepLaurentExpansion_mem_positiveStepPuncturedSubmodule (l : ℤ) (x : M) :
    e x ∈ positiveStepPuncturedSubmodule ha hs i n l ↔ x ∈ F i l := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  have hc := SetLike.ext_iff.mp (LinearMap.comap_range_puncturedExpansion (P i l).subtype) x
  rw [range_subtype, mem_positiveStep,
    puncturedExpansion_subtype_positiveStep ha hs hz i hex l] at hc
  rw [mem_positiveStepPuncturedSubmodule_iff,
    positiveStepExpansionEquiv_positiveStepLaurentExpansion]
  exact hc

/-- Under Laurent generation by the expansion, the filtration bound determines
the entire power series submodule, even when the expansion has a kernel or the
completion is not finite. -/
theorem eq_positiveStepPuncturedSubmodule_iff (l : ℤ) (hsp : span R⸨X⸩ (Set.range e) = ⊤)
    (K : Submodule R⟦X⟧ W) :
    K = positiveStepPuncturedSubmodule ha hs i n l ↔ ∀ x, e x ∈ K ↔ x ∈ F i l := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  let T := (positiveStepExpansionEquiv ha hs i n l).restrictScalars R⟦X⟧
  have hspl : span R⸨X⸩ (Set.range (P i l).subtype.puncturedExpansion) = ⊤ := by
    rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex l]
    exact (span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex n l).mp hsp
  rw [← (Submodule.map_injective_of_injective (f := T.toLinearMap) T.injective).eq_iff,
    map_positiveStepPuncturedSubmodule_self ha hs i n l,
    LinearMap.eq_range_mk_one_iff_of_span_range_puncturedExpansion (P i l).subtype hspl]
  refine forall_congr' fun x ↦ ?_
  rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex l, range_subtype, mem_positiveStep,
    Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply,
    positiveStepExpansionEquiv_symm, positiveStepExpansionEquiv_positiveStepLaurentExpansion]

/-- The transported completion is generated by the original step exactly
when the Laurent expansions span the punctured module. This criterion does
not require a finite completion or an injective expansion. -/
theorem positiveStepPuncturedSubmodule_eq_span_iff (l : ℤ) :
    positiveStepPuncturedSubmodule ha hs i n l = L(l) ↔ span R⸨X⸩ (Set.range e) = ⊤ := by
  let := isLocalizedModule_positiveStep ha hs i l hex hz
  let T := (positiveStepExpansionEquiv ha hs i n l).restrictScalars R⟦X⟧
  have hmap : (L(l)).map T.toLinearMap =
      span R⟦X⟧ ((P i l).subtype.puncturedExpansion '' Set.range (P i l).subtype) := by
    rw [Submodule.map_span, ← Set.image_comp,
      show (F i l : Set M) = Set.range (P i l).subtype by
        rw [← LinearMap.coe_range, Submodule.range_subtype]
        exact Set.ext fun _ ↦ (mem_positiveStep ha hs).symm]
    congr 1
    ext y
    simp only [Set.mem_image, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, T,
      positiveStepExpansionEquiv_positiveStepLaurentExpansion,
      puncturedExpansion_subtype_positiveStep ha hs hz i hex l]
  rw [← (Submodule.map_injective_of_injective (f := T.toLinearMap) T.injective).eq_iff,
    map_positiveStepPuncturedSubmodule_self ha hs i n l, hmap, eq_comm,
    LinearMap.span_image_puncturedExpansion_range_eq_range_mk_one_iff (P i l).subtype,
    puncturedExpansion_subtype_positiveStep ha hs hz i hex l,
    span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex l n]

/-- The completion at a cut is isomorphic to its span in the punctured module
whenever the Laurent expansion spans, without any finiteness hypothesis. -/
theorem nonempty_completion_equiv_span_image_positiveStepLaurentExpansion (l : ℤ)
    (hsp : span R⸨X⸩ (Set.range e) = ⊤) :
    Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] ↥L(l)) := by
  rw [← (positiveStepPuncturedSubmodule_eq_span_iff ha hs hz i hex n l).mpr hsp,
    positiveStepPuncturedSubmodule_def]
  let f₁ := LinearEquiv.ofInjective (TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P i l)) 1)
    (injective_mk_one_puncturedCompletion (IsSMulRegular.submodule (P i l) z hz.1))
  let T := (positiveStepExpansionEquiv ha hs i l n).restrictScalars R⟦X⟧
  exact ⟨f₁.trans (T.submoduleMap _)⟩

section Lattice

variable (l : ℤ) [Module.Finite R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- Finiteness of the completed cut implies finiteness of its span. -/
theorem finite_span_image_positiveStepLaurentExpansion : Module.Finite R⟦X⟧ ↥L(l) :=
  Module.Finite.equiv (nonempty_completion_equiv_span_image_positiveStepLaurentExpansion
    ha hs hz i hex n l (span_range_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)).some

variable [Module.Projective R⟦X⟧
      (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- Projectivity also passes from the finite completed cut to its span. -/
theorem projective_span_image_positiveStepLaurentExpansion : Module.Projective R⟦X⟧ ↥L(l) :=
  Module.Projective.of_equiv (nonempty_completion_equiv_span_image_positiveStepLaurentExpansion
    ha hs hz i hex n l (span_range_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)).some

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

/-- Under the finite projective hypotheses, the projective lattice has
`positiveStepPuncturedSubmodule` as its underlying power series submodule. -/
theorem toSubmodule_positiveStepLaurentLattice_eq_positiveStepPuncturedSubmodule :
    (positiveStepLaurentLattice ha hs hz i hex n l).toSubmodule =
      positiveStepPuncturedSubmodule ha hs i n l := by
  rw [toSubmodule_positiveStepLaurentLattice,
    ← (positiveStepPuncturedSubmodule_eq_span_iff ha hs hz i hex n l).mpr
      (span_range_positiveStepLaurentExpansion_eq_top ha hs hz i hex n l)]

@[simp↓] theorem positiveStepLaurentExpansion_mem_lattice_iff (x : M) :
    e x ∈ positiveStepLaurentLattice ha hs hz i hex n l ↔ x ∈ F i l :=
  positiveStepLaurentExpansion_mem_span_image_iff ha hs hz i hex n l x

/-- Multiplication by the Laurent coordinate realizes the prescribed
weight of the filtration on its projective lattices. -/
theorem map_smulOfUnit_positiveStepLaurentLattice (k : ℤ) :
    let g := (nonempty_completion_equiv_positiveStep_add_zsmul ha hs hz i l k).some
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
  span_image_pi_positiveStep_eq_pi_span ha hs c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1) hH
    (fun i ↦ E(i))
    (fun i ↦ LinearMap.ext fun y ↦
      positiveStepLaurentExpansion_apply_coe ha hs hz i (hex i) (c i) y)
    h

end Span

variable (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans (Eq.le hH) (iInf_le (fun l : Pos ↦ row(l)) i))

include hH in
/-- The Laurent expansions at the different rays jointly exhibit scalar
extension of the whole module whenever the chart splits on completion. -/
theorem isBaseChange_pi_positiveStepLaurentExpansion
    (h : IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i))) :
    IsBaseChange R⸨X⸩ (LinearMap.pi fun i ↦ E(i)) := by
  convert isBaseChange_pi_positiveStepExpansion ha hs hz hex c
    (fun i ↦ TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I row(i)) 1)
    _ hH laurentSeries_isUnit_algebraMap_X
    (fun _ ↦ TensorProduct.isBaseChange _ _ _) h using 1
  ext x i
  exact LinearMap.congr_fun
    (positiveStepLaurentExpansion_eq_positiveStepExpansion ha hs hz i (hex i) (c i)) x

end QPainleve
