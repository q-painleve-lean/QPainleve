/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.SectionLifting
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import QPainleve.AlgebraicGeometry.CartierDivisor.ZeroDivisor
import QPainleve.AlgebraicGeometry.LineBundle.GlobalGeneration
import QPainleve.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample

/-!
# Global generation from an ample Cartier restriction

For an effective Cartier divisor on a projective scheme over a field, ampleness of its
associated line bundle on the divisor implies global generation of all sufficiently high
powers on the ambient scheme. Serre vanishing on the divisor makes the transition maps on
first cohomology eventually surjective. Their finite dimensions stabilize, so the maps
become injective as well and sections on the divisor lift to the ambient scheme.

This is the section-lifting step of the Nakai–Moishezon criterion in O. Debarre,
*Introduction to Mori Theory*, Theorem 4.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Filter TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {X : Scheme.{u}} {I : X.IdealSheafData}

private theorem eventually_subsingleton_cohomology_quotient (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X)
    (hA : (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L)).IsAmple) :
    ∀ᶠ n : ℕ in atTop,
      Subsingleton (Cohomology ((TauCeti.tensorPow L n).obj ⊗ I.pushforwardSubscheme) 1) := by
  let i := I.subschemeι
  let M := (InvertibleSheaf.pullback i).obj L
  have : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k i
  have hM : (LineBundleClass.mk M).IsAmple := by
    simpa only [M, i, LineBundleClass.pullback_mk] using hA
  let f := I.subscheme ↘ Spec (.of k)
  filter_upwards [M.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hM f (𝟙_ _)]
    with n hn
  let e := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.subscheme).ι.mapIso
    ((InvertibleSheaf.pullback i).mapTensorPowIso L n)
  let e' := eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow L n)).symm ≪≫
    e ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj M n) ≪≫ (λ_ (TauCeti.tensorPow M.obj n)).symm
  have := hn 1 Nat.one_pos
  exact ((I.cohomologyTensorRestrictionEquiv k (TauCeti.tensorPow L n) 1).trans
    (cohomologyBaseLinearEquivOfIso k e' 1)).injective.subsingleton

/-- If the associated line bundle of an effective Cartier divisor is ample on the divisor,
all global sections on the divisor of sufficiently high powers lift to the ambient scheme. -/
theorem eventually_surjective_pullbackSectionsLE_of_isAmple (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (hI : I.IsEffectiveCartier)
    (hA : (LineBundleClass.pullback I.subschemeι
      (LineBundleClass.mk hI.toInvertibleSheaf.dual)).IsAmple) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective
      (I.subschemeι.pullbackSectionsLE ((TauCeti.tensorPow hI.toInvertibleSheaf.dual n).obj) ⊤ ⊤
        (by rw [Scheme.Hom.preimage_top])) := by
  exact eventually_surjective_pullbackSectionsLE_of_eventually_subsingleton_cohomology_quotient
    k (TauCeti.tensorPow hI.toInvertibleSheaf.dual) hI.tensorPowSuccIdealIso
    (eventually_subsingleton_cohomology_quotient k _ hA)

/-- If `𝒪_X(D)|_D` is ample for an effective Cartier divisor `D` on a projective scheme,
every sufficiently high tensor power of `𝒪_X(D)` is globally generated. -/
theorem eventually_isGloballyGenerated_of_isAmple (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (hI : I.IsEffectiveCartier)
    (hA : (LineBundleClass.pullback I.subschemeι
      (LineBundleClass.mk hI.toInvertibleSheaf.dual)).IsAmple) :
    ∀ᶠ n : ℕ in atTop, (TauCeti.tensorPow hI.toInvertibleSheaf.dual n).IsGloballyGenerated := by
  let L := hI.toInvertibleSheaf.dual
  let i := I.subschemeι
  filter_upwards [hA.eventually_isGloballyGenerated_mul_pow 1,
    hI.eventually_surjective_pullbackSectionsLE_of_isAmple k hA,
    eventually_gt_atTop 0] with n hgen hlift hn
  let P := TauCeti.tensorPow L n
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X P.obj := P.property
  rw [one_mul, ← LineBundleClass.pullback_pow, ← LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff] at hgen
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ I.support
  · obtain ⟨y, rfl⟩ := I.range_subschemeι.ge hx
    let e := eqToIso (InvertibleSheaf.pullback_obj_obj i P).symm
    obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen y
    obtain ⟨v, hv⟩ := hlift (e.symm.hom.app ⊤ t)
    refine ⟨v, ?_⟩
    rw [← nonvanishingLocus_hom_app e.symm, ← hv,
      Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq] at ht
    exact i.mem_preimage.mp ht
  · obtain ⟨s, hs⟩ := L.exists_zeroIdealSheaf_eq hI (by rw [← LineBundleClass.inv_mk, inv_inv])
    obtain ⟨t, ht⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn
      (LineBundleClass.mk_tensorPow L n) s
    exact ⟨t, by rwa [ht, ← L.notMem_support_zeroIdealSheaf_iff, hs]⟩

/-- Twisting sections by a positive power of the defining section of an effective Cartier
divisor removes its support from each nonvanishing locus and preserves affineness of these
loci. -/
theorem exists_twisted_sections
    (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X)
    {ι : Type u} (t : ι → Γ(L.obj, ⊤))
    (ht : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (t i))) {n : ℕ} (hn : 0 < n) :
    let M := L.tensorProduct (TauCeti.tensorPow hI.toInvertibleSheaf.dual n)
    ∃ s : ι → Γ(M.obj, ⊤), ∀ i,
      (∀ x : X, x ∈ M.obj.nonvanishingLocus (s i) ↔
          x ∈ L.obj.nonvanishingLocus (t i) ∧ x ∉ I.support) ∧
        IsAffineOpen (M.obj.nonvanishingLocus (s i)) := by
  intro M
  let D : InvertibleSheaf X := hI.toInvertibleSheaf.dual
  obtain ⟨d, hd⟩ := hI.toInvertibleSheaf.dual.exists_zeroIdealSheaf_eq hI
      (by rw [← LineBundleClass.inv_mk, inv_inv])
  have hd' : D.zeroIdealSheaf d = I := hd
  let a := (eqToIso (InvertibleSheaf.tensorPow_obj D n)).symm
  let b := (L.tensorProductObjIso (TauCeti.tensorPow D n)).symm
  let d' := a.hom.app ⊤ (tensorPowSection d n)
  refine ⟨fun i ↦ b.hom.app ⊤ (tmulRight L.obj d' (t i)), fun i ↦ ?_⟩
  dsimp only [d']
  rw [nonvanishingLocus_hom_app, nonvanishingLocus_tmulRight,
    nonvanishingLocus_hom_app, nonvanishingLocus_tensorPowSection _ hn]
  constructor
  · intro x
    exact and_congr_right fun _ ↦ by
      exact (D.notMem_support_zeroIdealSheaf_iff d x).symm.trans
        (by rw [hd'])
  · rw [← nonvanishingLocus_map (L.obj.nonvanishingLocus (t i)).leTop]
    exact (ht i).nonvanishingLocus _

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
