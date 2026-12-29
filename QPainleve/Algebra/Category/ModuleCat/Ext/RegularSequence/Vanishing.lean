/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.RegularSequence

public import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Depth.Vanishing

/-!
# Lower vanishing of Ext along a weakly regular sequence

A sequence of length `n` acting nilpotently on the source and weakly regularly on the
target forces vanishing below degree `n`. The proof uses the scalar action on Ext and
requires no finiteness or Noetherian hypotheses. Quotienting the target by a regular
element loses at most one degree. In particular there are no maps from a point cut out
by two regular parameters to the structure sheaf of a Cartier divisor.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise RingTheory.Sequence

universe u v

open ModuleCat

noncomputable section

variable {R : Type u} [CommRing R] [Small.{v} R] {M X : ModuleCat.{v} R} {n : ℕ}
  {rs : List R} {x : R}

omit [Small.{v} R] in
/-- Each generator lies in the radical of the annihilator of the quotient. -/
theorem Ideal.mem_radical_annihilator_quotient (rs : List R) :
    ∀ r ∈ rs, r ∈ (Module.annihilator R (R ⧸ Ideal.ofList rs)).radical := by
  rw [Ideal.annihilator_quotient]
  exact fun _ hr => Ideal.le_radical (Ideal.subset_span hr)

namespace IsSMulRegular

/-- If the previous Ext into the quotient vanishes, a regular element on the
coefficient module stays regular on Ext. At degree zero there is no condition. -/
theorem isSMulRegular_ext (hx : IsSMulRegular X x)
    (h : ∀ i, i + 1 = n → Subsingleton (Ext.{v} M (of R (QuotSMulTop x X)) i)) :
    IsSMulRegular (Ext.{v} M X n) x := by
  let hS := hx.smulShortComplex_shortExact (M := X)
  rw [← Ext.postcomp_smul_id_mono_iff, ← smulShortComplex_f_eq_smul_id]
  cases n with
  | zero =>
    have := hS.mono_f
    exact (AddCommGrpCat.mono_iff_injective _).mpr
      (Ext.postcomp_mk₀_injective_of_mono M _)
  | succ i =>
    exact (Ext.covariant_sequence_exact₁' M hS i (i + 1) rfl).mono_g
      ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i rfl)).eq_zero_of_src _)

end IsSMulRegular

namespace RingTheory.Sequence.IsWeaklyRegular

/-- Ext vanishes below the length of any weakly regular sequence on the target
whose elements act nilpotently on the source. Neither module need be finite. -/
theorem subsingleton_ext_of_lt_length_of_isWeaklyRegular (h : IsWeaklyRegular X rs)
    (hm : ∀ x ∈ rs, x ∈ (Module.annihilator R M).radical) (hn : n < rs.length) :
    Subsingleton (Ext.{v} M X n) := by
  refine h.subsingleton_of_lt_length (fun i N ↦ of R (Ext.{v} M N i)) ?_ ?_ hn
  · intro r hr i N a
    obtain ⟨k, hk⟩ := hm r hr
    exact ⟨k, Ext.smul_eq_zero_of_mem_annihilator_left hk a⟩
  · intro r _ i N hx hlow
    exact hx.isSMulRegular_ext fun j hj ↦ hlow j (by lia)

/-- Passing to the quotient of the coefficient module by a nonzerodivisor
lowers the vanishing bound by at most one. -/
theorem subsingleton_ext_quotSMulTop_of_succ_lt_length
    (h : IsWeaklyRegular X rs) (hm : ∀ x ∈ rs, x ∈ (Module.annihilator R M).radical)
    (hx : IsSMulRegular X x) (hn : n + 1 < rs.length) :
    Subsingleton (Ext.{v} M (of R (QuotSMulTop x X)) n) := by
  let hS := hx.smulShortComplex_shortExact (M := X)
  have hv := subsingleton_ext_of_lt_length_of_isWeaklyRegular h hm hn
  have hw := subsingleton_ext_of_lt_length_of_isWeaklyRegular h hm (Nat.lt_of_succ_lt hn)
  have : Subsingleton (Ext.{v} M (X.smulShortComplex x).X₂ n) := hw
  have : Subsingleton (Ext.{v} M (X.smulShortComplex x).X₁ (n + 1)) := hv
  exact TauCeti.subsingleton_of_exact (TauCeti.exact_postcomp₃ hS M n (n + 1) rfl)

end RingTheory.Sequence.IsWeaklyRegular

namespace IsSMulRegular

/-- The connecting map into Ext with the original coefficients is injective
when the previous group with these coefficients vanishes. -/
theorem injective_postcompOfLinear_smulShortComplex (hx : IsSMulRegular X x)
    (hv : Subsingleton (Ext.{v} M X n)) {d : ℕ} (hn : n + 1 = d) :
    Function.Injective ((hx.smulShortComplex_shortExact (M := X)).extClass.postcompOfLinear
      R M hn) := by
  let hS := hx.smulShortComplex_shortExact (M := X)
  have : Subsingleton (Ext.{v} M (X.smulShortComplex x).X₂ n) := hv
  exact (LinearMap.injective_iff_eq_zero_of_exact
    (TauCeti.exact_postcompOfLinear₃ R hS M n d hn)).mpr (Subsingleton.elim _ _)

/-- If the equation also kills the source, the connecting homomorphism
identifies the first possibly nonzero Ext of the quotient with that of the
coefficient module, shifted down by one. -/
theorem bijective_postcompOfLinear_smulShortComplex (hx : IsSMulRegular X x)
    (hm : x ∈ Module.annihilator R M) (hv : Subsingleton (Ext.{v} M X n)) :
    Function.Bijective ((hx.smulShortComplex_shortExact (M := X)).extClass.postcompOfLinear
      R M (show n + 1 = n + 1 from rfl)) := by
  let hS := hx.smulShortComplex_shortExact (M := X)
  constructor
  · exact hx.injective_postcompOfLinear_smulShortComplex hv rfl
  · intro a
    refine Ext.covariant_sequence_exact₁ M hS a ?_ rfl
    change Ext.comp (a : Ext.{v} M X (n + 1)) (Ext.mk₀ (x • 𝟙 X)) (add_zero _) = _
    rw [Ext.mk₀_smul, Ext.comp_smul, Ext.smul_eq_zero_of_mem_annihilator_left hm]

end IsSMulRegular

end
