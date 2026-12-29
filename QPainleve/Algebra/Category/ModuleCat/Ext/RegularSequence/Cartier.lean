/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Evaluation
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Vanishing
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.RingTheory.Ideal.Colon
import TauCeti.LinearAlgebra.Exact

/-!
# Ext into a principal Cartier divisor

Let a weakly regular sequence of length `n + 1` generate `I`, and let `x` be regular
on the ring. In degree `n`, Ext from `R/I` to `R/(x)` is the kernel of multiplication
by `x` on `R/I`. In degree `n + 1`, `topExtQuotientEquiv` identifies Ext with its
cokernel. All other degrees vanish.

For a point cut out by two regular parameters on an exceptional chain (§5.1 of
the toric q-connection roadmap), both groups are copies of the residue field,
even at a node. No regularity of the divisor itself is needed.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise RingTheory.Sequence ModuleCat

universe u

namespace RingTheory.Sequence.IsWeaklyRegular

noncomputable section

variable {R : Type u} [CommRing R] {rs : List R} {n : ℕ} {x : R}
  {η : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length}

private theorem mem_radical_annihilator (r : R) (hr : r ∈ rs) :
    r ∈ (Module.annihilator R (R ⧸ Ideal.ofList rs)).radical := by
  rw [Ideal.annihilator_quotient]
  exact Ideal.le_radical (Ideal.subset_span hr)

/-- The connecting map for a regular equation, evaluated in the coordinates
given by a generator of top Ext, identifies the preceding Ext group with
the elements of the residue ring killed by the equation. -/
def extQuotSpanSingletonEquivTorsionBy (h : IsWeaklyRegular R rs)
    (hη : Submodule.span R {η} = ⊤) (hx : IsSMulRegular R x) (hn : n + 1 = rs.length) :
    Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n ≃ₗ[R]
      Submodule.torsionBy R (R ⧸ Ideal.ofList rs) x := by
  let M := of R (R ⧸ Ideal.ofList rs)
  let hS := hx.smulShortComplex_shortExact (M := of R R)
  let δ := hS.extClass.postcompOfLinear R M hn
  let e := topExtEquiv h hη (of R R) ≪≫ₗ
    (Ideal.ofList rs).quotSMulTopSelfEquiv.restrictScalars R
  have hv : Subsingleton (Ext.{u} M (of R R) n) :=
    subsingleton_ext_of_lt_length_of_isWeaklyRegular (X := of R R) h
      mem_radical_annihilator (by lia)
  have hi : Function.Injective δ := hx.injective_postcompOfLinear_smulShortComplex hv hn
  have he : Function.Exact (e.toLinearMap ∘ₗ δ)
      (DistribSMul.toLinearMap R (R ⧸ Ideal.ofList rs) x) := by
    refine Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := LinearEquiv.refl R _) (e₂ := e) (e₃ := e) rfl ?_
      (TauCeti.exact_postcompOfLinear₁ R hS M n rs.length hn)
    ext a
    change x • e a = e (Ext.comp a (Ext.mk₀ (x • 𝟙 (of R R))) (add_zero _))
    rw [← Ext.smul_eq_comp_mk₀, map_smul]
  exact TauCeti.extLinearEquivOfIso R (Iso.refl M)
    (QuotSMulTop.equivQuotSpanSingleton x).symm.toModuleIso n ≪≫ₗ
      he.linearEquivOfInjective (e.injective.comp hi)

variable (h : IsWeaklyRegular R rs) (hη : Submodule.span R {η} = ⊤)
  (hx : IsSMulRegular R x) (hn : n + 1 = rs.length)

/-- In the residue ring the value is the top Ext coordinate of the boundary class.
Here the coefficient isomorphism identifies the two presentations of the quotient. -/
@[simp]
theorem coe_extQuotSpanSingletonEquivTorsionBy
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n) :
    (extQuotSpanSingletonEquivTorsionBy h hη hx hn a : R ⧸ Ideal.ofList rs) =
      ((Ideal.ofList rs).quotSMulTopSelfEquiv.restrictScalars R)
        (topExtEquiv h hη (of R R)
          ((TauCeti.extLinearEquivOfIso R (Iso.refl _)
            (QuotSMulTop.equivQuotSpanSingleton x).symm.toModuleIso n a).comp
            (hx.smulShortComplex_shortExact (M := of R R)).extClass hn)) := by
  dsimp only [extQuotSpanSingletonEquivTorsionBy]
  erw [LinearEquiv.trans_apply, Function.Exact.coe_linearEquivOfInjective_apply]
  rfl

/-- The boundary of the class lifted from a torsion element has the prescribed value. -/
@[simp↓] theorem eval_extQuotSpanSingletonEquivTorsionBy_symm
    (a : Submodule.torsionBy R (R ⧸ Ideal.ofList rs) x) :
    ((Ideal.ofList rs).quotSMulTopSelfEquiv.restrictScalars R)
      (topExtEquiv h hη (of R R)
        ((TauCeti.extLinearEquivOfIso R (Iso.refl _)
          (QuotSMulTop.equivQuotSpanSingleton x).symm.toModuleIso n
          ((extQuotSpanSingletonEquivTorsionBy h hη hx hn).symm a)).comp
          (hx.smulShortComplex_shortExact (M := of R R)).extClass hn)) = a := by
  rw [← coe_extQuotSpanSingletonEquivTorsionBy h hη hx hn, LinearEquiv.apply_symm_apply]

/-- If the closed subscheme lies on the Cartier divisor, its whole coordinate
ring occurs in the degree just below the top. -/
def extQuotSpanSingletonEquivOfMem (h : IsWeaklyRegular R rs)
    (hη : Submodule.span R {η} = ⊤) (hx : IsSMulRegular R x) (hn : n + 1 = rs.length)
    (hm : x ∈ Ideal.ofList rs) :
    Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n ≃ₗ[R]
      R ⧸ Ideal.ofList rs :=
  extQuotSpanSingletonEquivTorsionBy h hη hx hn ≪≫ₗ
    LinearEquiv.ofEq _ ⊤ (by
      rwa [← Module.isTorsionBy_iff_torsionBy_eq_top, Module.isTorsionBy_iff_mem_annihilator,
        Ideal.annihilator_quotient]) ≪≫ₗ Submodule.topEquiv

/-- The on-divisor coordinates forget the torsion condition. -/
@[simp]
theorem extQuotSpanSingletonEquivOfMem_apply (hm : x ∈ Ideal.ofList rs)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n) :
    extQuotSpanSingletonEquivOfMem h hη hx hn hm a =
      (extQuotSpanSingletonEquivTorsionBy h hη hx hn a : R ⧸ Ideal.ofList rs) := by
  rfl

/-- On the divisor every residue lifts to a class with that boundary value. -/
@[simp↓] theorem eval_extQuotSpanSingletonEquivOfMem_symm
    (hm : x ∈ Ideal.ofList rs) (a : R ⧸ Ideal.ofList rs) :
    ((Ideal.ofList rs).quotSMulTopSelfEquiv.restrictScalars R)
      (topExtEquiv h hη (of R R)
        ((TauCeti.extLinearEquivOfIso R (Iso.refl _)
          (QuotSMulTop.equivQuotSpanSingleton x).symm.toModuleIso n
          ((extQuotSpanSingletonEquivOfMem h hη hx hn hm).symm a)).comp
          (hx.smulShortComplex_shortExact (M := of R R)).extClass hn)) = a := by
  rw [← coe_extQuotSpanSingletonEquivTorsionBy h hη hx hn,
    ← extQuotSpanSingletonEquivOfMem_apply h hη hx hn hm,
    LinearEquiv.apply_symm_apply]

/-- Scaling the generator changes the coordinates in the lower degree by
the same rule as in the top degree. -/
theorem extQuotSpanSingletonEquivTorsionBy_eq_smul_of_smul
    (r : R) (hr : Submodule.span R {r • η} = ⊤)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n) :
    extQuotSpanSingletonEquivTorsionBy h hη hx hn a =
      r • extQuotSpanSingletonEquivTorsionBy h hr hx hn a := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower]
  rw [coe_extQuotSpanSingletonEquivTorsionBy, coe_extQuotSpanSingletonEquivTorsionBy,
    topExtEquiv_eq_smul_of_smul h hη r hr, map_smul]

/-- On-divisor residue coordinates transform contravariantly with the generator. -/
theorem extQuotSpanSingletonEquivOfMem_eq_smul_of_smul (hm : x ∈ Ideal.ofList rs)
    (r : R) (hr : Submodule.span R {r • η} = ⊤)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n) :
    extQuotSpanSingletonEquivOfMem h hη hx hn hm a =
      r • extQuotSpanSingletonEquivOfMem h hr hx hn hm a := by
  rw [extQuotSpanSingletonEquivOfMem_apply, extQuotSpanSingletonEquivOfMem_apply,
    extQuotSpanSingletonEquivTorsionBy_eq_smul_of_smul h hη hx hn r hr,
    Submodule.coe_smul_of_tower]

include h hx in
/-- The nonzero degrees are detected by the cokernel and kernel of the
equation on the residue ring, even for a nonreduced intersection. -/
theorem nontrivial_ext_quotSpanSingleton_iff :
    Nontrivial (Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ Ideal.span {x})) n) ↔
      (n = rs.length ∧ Ideal.span {x} ⊔ Ideal.ofList rs ≠ ⊤) ∨
      (n + 1 = rs.length ∧ ¬ IsSMulRegular (R ⧸ Ideal.ofList rs) x) := by
  obtain ⟨η, hη⟩ := exists_span_singleton_eq_top_ext_quotient h
  by_cases ht : n = rs.length
  · subst n
    rw [(topExtQuotientEquiv h hη (Ideal.span {x})).toEquiv.nontrivial_congr,
      Ideal.Quotient.nontrivial_iff]
    simp
  by_cases hs : n + 1 = rs.length
  · rw [(extQuotSpanSingletonEquivTorsionBy h hη hx hs).toEquiv.nontrivial_congr,
      Submodule.nontrivial_iff_ne_bot, isSMulRegular_iff_torsionBy_eq_bot]
    simp [hs, ht]
  simp only [ht, hs, false_and, or_self, iff_false, not_nontrivial_iff_subsingleton]
  by_cases hu : rs.length < n
  · exact subsingleton_ext_quotient_of_length_lt h _ hu
  rw [← Submodule.smul_top_eq_span_singleton]
  exact subsingleton_ext_quotSMulTop_of_succ_lt_length (X := of R R) h
    mem_radical_annihilator hx (by lia)

end

end RingTheory.Sequence.IsWeaklyRegular
