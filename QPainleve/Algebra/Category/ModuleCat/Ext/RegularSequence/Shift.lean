/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Dimension shifting for weakly regular sequences

Let `rs` be weakly regular on a module `P`. Write `I` for the ideal it generates and `n` for
its length. The Yoneda product of the successive connecting classes gives an element of
`Extⁿ(P/IP, P)`. If `Extⁱ(P, X)` vanishes for `i > k`, precomposition with this element
is surjective from `Extᵏ(P, X)` onto `Extᵏ⁺ⁿ(P/IP, X)` with kernel `I Extᵏ(P, X)`.

The induction adds a regular element at the end of the sequence. It keeps both the
vanishing bound and the kernel description, so the same class works for all `X` and `k`.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise RingTheory.Sequence

universe u v w

open ModuleCat

noncomputable section

variable {R : Type u} [CommRing R] [HasExt.{w} (ModuleCat.{v} R)]
  {M X Y : ModuleCat.{v} R} {n : ℕ} {x : R}

namespace IsSMulRegular

/-- The kernel of the connecting map for multiplication by a regular element is
the image of multiplication by that element on the previous Ext group. -/
theorem ker_precompOfLinear_smulShortComplex (hx : IsSMulRegular M x)
    (X : ModuleCat.{v} R) (n : ℕ) :
    LinearMap.ker ((hx.smulShortComplex_shortExact (M := M)).extClass.precompOfLinear R X
      (add_comm 1 n)) = x • (⊤ : Submodule R (Ext.{w} M X n)) := by
  rw [(TauCeti.exact_precompOfLinear₁ R (hx.smulShortComplex_shortExact (M := M)) X n
    (n + 1) (add_comm 1 n)).linearMap_ker_eq]
  change LinearMap.range ((Ext.mk₀ (x • 𝟙 M)).precompOfLinear R X (zero_add n)) = _
  ext e
  simp only [LinearMap.mem_range, Ext.precompOfLinear, Ext.bilinearCompOfLinear_apply_apply,
    Ext.mk₀_smul_id_comp,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

/-- The connecting map for multiplication by a regular element is surjective
as soon as the next Ext group vanishes. -/
theorem surjective_precompOfLinear_smulShortComplex (hx : IsSMulRegular M x)
    (h : Subsingleton (Ext.{w} M X (n + 1))) :
    Function.Surjective ((hx.smulShortComplex_shortExact (M := M)).extClass.precompOfLinear R X
      (add_comm 1 n)) := by
  intro e
  exact Ext.contravariant_sequence_exact₃ (hx.smulShortComplex_shortExact (M := M)) X e
    (h.elim _ _) (add_comm 1 n)

end IsSMulRegular

namespace RingTheory.Sequence.IsWeaklyRegular

variable {P : ModuleCat.{v} R} {I : Ideal R}

private def Presents (I : Ideal R) (η : Ext.{w} M P n) : Prop :=
  ∀ (X : ModuleCat.{v} R) (k : ℕ), (∀ j, k < j → Subsingleton (Ext.{w} P X j)) →
    (∀ j, k + n < j → Subsingleton (Ext.{w} M X j)) ∧
    Function.Surjective (η.precompOfLinear R X (add_comm n k)) ∧
    LinearMap.ker (η.precompOfLinear R X (add_comm n k)) = I • ⊤

private theorem Presents.iso {η : Ext.{w} M P n} (h : Presents I η) (e : M ≅ Y) :
    Presents I ((Ext.mk₀ e.inv).comp η (zero_add n)) := by
  intro X k hk
  obtain ⟨hv, hs, he⟩ := h X k hk
  have eq :
      ((Ext.mk₀ e.inv).comp η (zero_add n)).precompOfLinear R X (add_comm n k) =
        (TauCeti.extLinearEquivOfIso R e (Iso.refl X) (k + n)).toLinearMap ∘ₗ
          η.precompOfLinear R X (add_comm n k) := by
    ext
    simp [TauCeti.extLinearEquivOfIso_apply, Ext.precompOfLinear,
      Ext.comp_assoc_of_first_deg_zero]
  rw [eq, LinearEquiv.ker_comp]
  refine ⟨fun j hj ↦ ?_, (TauCeti.extLinearEquivOfIso R e (Iso.refl X) _).surjective.comp hs, he⟩
  have := hv j hj
  exact (TauCeti.extLinearEquivOfIso R e (Iso.refl X) j).surjective.subsingleton

private theorem Presents.succ {η : Ext.{w} M P n} (h : Presents I η) (hx : IsSMulRegular M x) :
    Presents (I ⊔ Ideal.span {x})
      ((hx.smulShortComplex_shortExact (M := M)).extClass.comp η (add_comm 1 n)) := by
  intro X k hk
  obtain ⟨hv, hs, he⟩ := h X k hk
  let hS := hx.smulShortComplex_shortExact (M := M)
  have eq :
      (hS.extClass.comp η (add_comm 1 n)).precompOfLinear R X (add_comm (n + 1) k) =
        hS.extClass.precompOfLinear R X (add_comm 1 (k + n)) ∘ₗ
          η.precompOfLinear R X (add_comm n k) := by
    ext y
    exact Ext.comp_assoc hS.extClass η y (add_comm 1 n) (add_comm n k) (by lia)
  rw [eq]
  refine ⟨?_, (hx.surjective_precompOfLinear_smulShortComplex (hv _ (lt_add_one _))).comp hs, ?_⟩
  · rintro (_ | j) hj
    · lia
    have : Subsingleton (Ext.{w} (M.smulShortComplex x).X₁ X j) := hv _ (by lia)
    exact (hx.surjective_precompOfLinear_smulShortComplex (hv (j + 1) (by lia))).subsingleton
  · rw [LinearMap.ker_comp, hx.ker_precompOfLinear_smulShortComplex X _,
      ← Submodule.ideal_span_singleton_smul, Submodule.comap_smul_top_of_surjective _ _ hs,
      he, Submodule.sup_smul, sup_comm]

private theorem presents_id (P : ModuleCat.{v} R) :
    Presents (⊥ : Ideal R) (Ext.mk₀ (𝟙 P)) := by
  intro X k hk
  have h : (Ext.mk₀ (𝟙 P)).precompOfLinear R X (add_comm 0 k) = LinearMap.id := by
    ext
    simp [Ext.precompOfLinear]
  rw [h, LinearMap.ker_id, Submodule.bot_smul]
  exact ⟨hk, Function.surjective_id, rfl⟩

/-- For a weakly regular sequence on `P`, a single Yoneda class implements
dimension shifting in every top degree, simultaneously for all targets.
If `Extⁱ(P,X)` vanishes above `k`, composing with the class identifies
`Extᵏ⁺ⁿ(P/IP,X)` with `Extᵏ(P,X) / I Extᵏ(P,X)`, and higher Ext still vanishes. -/
theorem exists_extClass_of_isWeaklyRegular {rs : List R} (h : IsWeaklyRegular P rs) :
    ∃ η : Ext.{w} (of R (P ⧸ (Ideal.ofList rs • ⊤ : Submodule R P))) P rs.length,
      ∀ (X : ModuleCat.{v} R) (k : ℕ), (∀ j, k < j → Subsingleton (Ext.{w} P X j)) →
        (∀ j, k + rs.length < j →
          Subsingleton (Ext.{w} (of R (P ⧸ (Ideal.ofList rs • ⊤ : Submodule R P))) X j)) ∧
        Function.Surjective (η.precompOfLinear R X (add_comm rs.length k)) ∧
        LinearMap.ker (η.precompOfLinear R X (add_comm rs.length k)) = Ideal.ofList rs • ⊤ := by
  induction rs using List.reverseRecOn with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul, List.length_nil]
    exact ⟨_, (presents_id P).iso (Submodule.quotEquivOfEqBot _ rfl).symm.toModuleIso⟩
  | append_singleton rs x ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    obtain ⟨η, hη⟩ := ih h.1
    have hp : Presents (Ideal.ofList rs) η := hη
    have he : Ideal.ofList (rs ++ [x]) = Ideal.ofList (x :: rs) := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_cons, sup_comm]
    let e := (Submodule.quotEquivOfEq _ _ (congrArg (· • (⊤ : Submodule R P)) he)).trans
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter P x rs)
    rw [List.length_append, List.length_singleton]
    have ht := (hp.succ h.2).iso e.symm.toModuleIso
    rw [← Ideal.ofList_singleton, ← Ideal.ofList_append] at ht
    exact ⟨_, ht⟩

end RingTheory.Sequence.IsWeaklyRegular

end
