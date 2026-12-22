/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import QPainleve.AlgebraicGeometry.LineBundle.Ratio
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Mathlib.RingTheory.Localization.Integer
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.Algebra.Group.Action.Pow

/-!
# Extending sections after twisting by a line bundle

On a quasi-compact quasi-separated scheme, a section of a quasi-coherent module over the
nonvanishing locus of a line bundle section extends to a global section after twisting.
On a finite affine cover trivializing the bundle this amounts to clearing denominators.
A further power kills the differences on overlaps, so the local extensions glue.
The two localization steps use Tau Ceti's `Scheme.Modules.exists_pow_smul_eq_map`
and `Scheme.Modules.exists_pow_smul_eq_zero_of_isCompact`.

## References

* [The Stacks Project, Lemma 28.18.2](https://stacks.math.columbia.edu/tag/01PW).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M L : X.Modules} {U V : X.Opens}

/-- The nonvanishing locus of a line bundle section defined where a global section `s`
generates is the nonvanishing locus of a global section of every sufficiently large twist
by the line bundle of `s`. -/
theorem eventually_exists_nonvanishingLocus_tensorPow_eq [CompactSpace X]
    [QuasiSeparatedSpace X] (M L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, L.obj.nonvanishingLocus s)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ t' : Γ(M.obj ⊗ tensorPow L.obj n, ⊤),
      (M.obj ⊗ tensorPow L.obj n).nonvanishingLocus t' = M.obj.nonvanishingLocus t := by
  let D := L.obj.nonvanishingLocus s
  let j : D ⟶ ⊤ := homOfLE (L.obj.nonvanishingLocus_le s)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_exists_map_eq_tmulRight_tensorPowSection M.obj isCompact_univ
      (isQuasiSeparated_univ_iff.mpr inferInstance) s t)
  refine Filter.eventually_atTop.mpr ⟨N + 2, fun n hn ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨z, hz⟩ := hN q (by omega)
  let e := (α_ M.obj (tensorPow L.obj q) L.obj) ≪≫
    whiskerLeftIso M.obj (tensorPowSuccIso L.obj q)
  have hD : L.obj.nonvanishingLocus (L.obj.presheaf.map j.op s) = D := by
    simp [j, D, nonvanishingLocus_map]
  have hz' : D ⊓ (M.obj ⊗ tensorPow L.obj q).nonvanishingLocus z =
      M.obj.nonvanishingLocus t := by
    rw [← nonvanishingLocus_map j]
    dsimp only [j]
    rw [hz, nonvanishingLocus_tmulRight,
      nonvanishingLocus_tensorPowSection _ (show 0 < q by omega), hD,
      inf_eq_left.mpr (M.obj.nonvanishingLocus_le t)]
  exact ⟨e.hom.app ⊤ (tmulRight _ s z), by
    rw [nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight, inf_comm]
    exact hz'⟩

/-- Each function on the nonvanishing locus of a global section extends as a global line bundle
section after multiplication by any sufficiently high tensor power of the section. -/
theorem eventually_exists_section_mul_tensorPow [CompactSpace X] [QuasiSeparatedSpace X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (e : Γ(L.obj, ⊤))
    (a : Γ(X, L.obj.nonvanishingLocus e)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Γ(tensorPow L.obj n, ⊤),
      (tensorPow L.obj n).presheaf.map (L.obj.nonvanishingLocus e).leTop.op s =
        a • tensorPowSection (L.obj.presheaf.map (L.obj.nonvanishingLocus e).leTop.op e) n := by
  let D := L.obj.nonvanishingLocus e
  filter_upwards [eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules)
    isCompact_univ (isQuasiSeparated_univ_iff.mpr inferInstance) e a] with n hn
  obtain ⟨t, ht⟩ := hn
  let φ := (λ_ (tensorPow L.obj n)).hom
  refine ⟨φ.app ⊤ t, (φ.mapPresheaf.naturality_apply D.leTop.op t).symm.trans ?_⟩
  exact (congrArg (φ.app D) ht).trans (leftUnitor_hom_app_tmulRight _ _)

/-- A finite family of functions on the nonvanishing locus of a global line bundle section
extends to global sections after multiplying by a common positive tensor power of that section. -/
theorem exists_sections_mul_tensorPow [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type u} [Finite ι] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (e : Γ(L.obj, ⊤))
    (a : ι → Γ(X, L.obj.nonvanishingLocus e)) :
    ∃ (n : ℕ) (_ : 0 < n) (s : ι → Γ(tensorPow L.obj n, ⊤)),
      ∀ i, (tensorPow L.obj n).presheaf.map (L.obj.nonvanishingLocus e).leTop.op (s i) =
        a i • tensorPowSection (L.obj.presheaf.map (L.obj.nonvanishingLocus e).leTop.op e) n := by
  obtain ⟨n, h, hn⟩ := ((Filter.eventually_all.mpr fun i ↦
    eventually_exists_section_mul_tensorPow L e (a i)).and (Filter.eventually_gt_atTop 0)).exists
  choose t ht using h
  exact ⟨n, hn, t, ht⟩

open TauCeti.AlgebraicGeometry in
/-- A finite family of rational functions with a chosen entry equal to one is realized
as ratios of global line bundle sections at the generic point. -/
theorem exists_global_sections_of_ratios [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] {A : LineBundleClass X} (hA : A.IsAmple)
    {ι : Type u} [Finite ι] (c : ι → X.functionField) (i : ι) (hci : c i = 1) :
    ∃ (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)),
      let D := L.obj.nonvanishingLocus (s i)
      ∃ hD : genericPoint X ∈ D, ∀ j,
        X.presheaf.germ D (genericPoint X) hD (L.sectionRatio s i j) = c j := by
  obtain ⟨_, _, L, _, e, hη, hU⟩ := hA.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  let U := L.obj.nonvanishingLocus e
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Γ(X, U)) c
  choose a ha using hb
  have hb' : X.presheaf.germ U (genericPoint X) hη b ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero b.property (X.germToFunctionField_injective U
      (h.trans (map_zero _).symm))
  have hai : a i = b := (IsFractionRing.injective Γ(X, U) X.functionField) (by
    simpa only [hci, Algebra.smul_def, mul_one] using ha i)
  obtain ⟨n, hn, s, hs⟩ := exists_sections_mul_tensorPow L e a
  let M : InvertibleSheaf X := ⟨tensorPow L.obj n, inferInstance⟩
  let D := (tensorPow L.obj n).nonvanishingLocus (s i)
  let eU := tensorPowSection (L.obj.presheaf.map U.leTop.op e) n
  have heU : (tensorPow L.obj n).nonvanishingLocus eU = U := by
    rw [nonvanishingLocus_tensorPowSection _ hn, nonvanishingLocus_map, inf_idem]
  have hW : X.basicOpen (b : Γ(X, U)) = U ⊓ D := by
    rw [← hai]
    exact (tensorPow L.obj n).basicOpen_eq_inf_nonvanishingLocus U.leTop (s i) heU.ge (hs i).symm
  have hηD : genericPoint X ∈ D := (hW.le.trans inf_le_right)
    ((X.mem_basicOpen _ _ hη).mpr (isUnit_iff_ne_zero.mpr hb'))
  refine ⟨M, s, hηD, fun j ↦ ?_⟩
  have hle : D ≤ (tensorPow L.obj n).nonvanishingLocus
      ((tensorPow L.obj n).presheaf.map D.leTop.op (s i)) := by
    rw [nonvanishingLocus_map, inf_idem]
  have hr : (tensorPow L.obj n).sectionRatio ((tensorPow L.obj n).presheaf.map D.leTop.op (s j))
      ((tensorPow L.obj n).presheaf.map D.leTop.op (s i)) hle = M.sectionRatio s i j :=
    ((tensorPow L.obj n).sectionRatio_eq_iff hle).mpr (by
      simpa only [M.sectionOnNonvanishing_def] using M.sectionRatio_smul s i j)
  have hg := (tensorPow L.obj n).germ_sectionRatio_mul_eq_of_restrict_eq_smul hη hηD
    (s j) (s i) eU heU.ge hle (a j) (a i) (hs j) (hs i)
  have hnum : X.presheaf.germ U (genericPoint X) hη (a j) =
      X.presheaf.germ U (genericPoint X) hη b * c j := by
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using ha j
  rw [hr, hai, hnum, mul_comm _ (c j)] at hg
  exact mul_right_cancel₀ hb' hg

end AlgebraicGeometry.Scheme.Modules
