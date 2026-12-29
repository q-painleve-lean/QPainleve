/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.SectionMap
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Shift

import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Section maps into top Ext

A class with coefficients in the base ring can be pushed along the morphism represented
by any element of a module. For a quotient by a weakly regular sequence, the degree given
by the length of the sequence has a cyclic Ext module with coefficients in the ring.
Every generator gives the same kernel on sections and reaches all classes.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise RingTheory.Sequence

universe u

open ModuleCat CategoryTheory.Abelian.Ext

namespace RingTheory.Sequence.IsWeaklyRegular

noncomputable section

variable {R : Type u} [CommRing R] {M X : ModuleCat.{u} R} {n : ℕ} {I : Ideal R}

private theorem of_precomp (η : Ext.{u} M (of R R) n)
    (j : ℕ) (hj : n + 0 = j)
    (hs : Function.Surjective (η.precompOfLinear R X hj))
    (hk : LinearMap.ker (η.precompOfLinear R X hj) = I • ⊤) :
    Function.Surjective (extSectionMap η X) ∧
      LinearMap.ker (extSectionMap η X) = I • ⊤ := by
  subst j
  let e : X ≃ₗ[R] Ext.{u} (of R R) X 0 :=
    (homSelfLinearEquiv R X).symm.trans Ext.linearEquiv₀.symm
  have he : extSectionMap η X =
      η.precompOfLinear R X (show n + 0 = n + 0 from rfl) ∘ₗ e.toLinearMap := by
    ext x
    simp [e, extSectionMap_apply, Ext.precompOfLinear]
  rw [he]
  refine ⟨hs.comp e.surjective, ?_⟩
  rw [LinearMap.ker_comp, hk]
  rw [Submodule.comap_smul_top_of_surjective _ _ e.surjective, LinearEquiv.ker, sup_bot_eq]

variable {rs : List R}

private theorem exists_generator (h : IsWeaklyRegular R rs) :
    ∃ η : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length,
      ∀ X : ModuleCat.{u} R,
        (∀ j, rs.length < j → Subsingleton (Ext.{u} (of R (R ⧸ Ideal.ofList rs)) X j)) ∧
        Function.Surjective (extSectionMap η X) ∧
        LinearMap.ker (extSectionMap η X) = Ideal.ofList rs • ⊤ := by
  have hh := exists_extClass_of_isWeaklyRegular (P := of R R) h
  have he : (Ideal.ofList rs • ⊤ : Submodule R (of R R)) = Ideal.ofList rs :=
    (Ideal.smul_eq_mul _ _).trans (Ideal.mul_top _)
  rw [he] at hh
  obtain ⟨η, hη⟩ := hh
  refine ⟨η, fun X ↦ ?_⟩
  have hv : ∀ j, 0 < j → Subsingleton (Ext.{u} (of R R) X j) := by
    rintro (_ | j) hj
    · lia
    exact Ext.subsingleton_of_projective _ _ _
  have h0 := hη X 0 hv
  exact ⟨by simpa only [zero_add] using h0.1, of_precomp η _ _ h0.2.1 h0.2.2⟩

/-- Ext out of the quotient by a weakly regular sequence vanishes above its length. -/
theorem subsingleton_ext_quotient_of_length_lt (h : IsWeaklyRegular R rs)
    (X : ModuleCat.{u} R) (hn : rs.length < n) :
    Subsingleton (Ext.{u} (of R (R ⧸ Ideal.ofList rs)) X n) :=
  ((exists_generator h).choose_spec X).1 n hn

/-- For a weakly regular sequence the top Ext with coefficients in the ring
admits a generator over the ring, without fixing any orientation. -/
theorem exists_span_singleton_eq_top_ext_quotient (h : IsWeaklyRegular R rs) :
    ∃ η : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length,
      Submodule.span R {η} = ⊤ := by
  obtain ⟨η, hη⟩ := exists_generator h
  refine ⟨η, (Submodule.span_singleton_eq_top_iff R η).mpr fun a ↦ ?_⟩
  obtain ⟨r, hr⟩ := (hη (of R R)).2.1 a
  exact ⟨r, (extSectionMap_self η r).symm.trans hr⟩

variable {η : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length}

/-- Every generator of top Ext implements the reduction map on coefficients.
The kernel is the full ideal times the module, even for nonflat coefficients. -/
theorem surjective_extSectionMap_and_ker_eq (h : IsWeaklyRegular R rs)
    (hη : Submodule.span R {η} = ⊤) (X : ModuleCat.{u} R) :
    Function.Surjective (extSectionMap η X) ∧
      LinearMap.ker (extSectionMap η X) = Ideal.ofList rs • ⊤ := by
  obtain ⟨ξ, hξ⟩ := exists_generator h
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff R η).mp hη ξ
  obtain ⟨s, hs⟩ := (hξ (of R R)).2.1 η
  rw [extSectionMap_self] at hs
  obtain ⟨-, hsurj, hker⟩ := hξ X
  constructor
  · rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← LinearMap.range_eq_top.mpr hsurj, ← hr, extSectionMap_smul]
    exact LinearMap.range_smul_le_range _ _
  · rw [← hker]
    apply le_antisymm
    · rw [← hr, extSectionMap_smul]
      exact LinearMap.ker_le_ker_smul _ _
    · rw [← hs, extSectionMap_smul]
      exact LinearMap.ker_le_ker_smul _ _

end

end RingTheory.Sequence.IsWeaklyRegular
