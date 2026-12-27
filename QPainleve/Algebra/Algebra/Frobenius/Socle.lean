/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.RingTheory.LocalRing.Socle

/-!
# Frobenius functionals on local algebras

Over an arbitrary field, simplicity of the socle is measured over the
algebra, allowing a nontrivial residue field extension.
-/

public section

open IsLocalRing Submodule Module

namespace LinearMap

/-- For a simple essential ideal it suffices to test a functional on that ideal. -/
theorem isFrobeniusFunctional_iff_of_isEssential {R A : Type*}
    [CommSemiring R] [CommRing A] [Algebra R A] {I : Ideal A}
    (hi : TauCeti.IsEssential I) (hs : IsSimpleModule A I) (φ : A →ₗ[R] R) :
    φ.IsFrobeniusFunctional ↔ ∃ z ∈ I, φ z ≠ 0 := by
  have hat := isSimpleModule_iff_isAtom.mp hs
  constructor
  · intro hφ
    by_contra! h
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hat.ne_bot
    exact hx0 (hφ.eq_zero_of_forall_right fun a ↦ h _ (I.mul_mem_left a hx))
  · rintro ⟨z, hz, hz0⟩
    have sep (a : A) (ha : ∀ b, φ (a * b) = 0) : a = 0 := by
      by_contra h
      have hn := TauCeti.isEssential_iff_forall_inf_ne_bot.mp hi (Ideal.span {a})
        (mt Ideal.span_singleton_eq_bot.mp h)
      have he := (hat.le_iff.mp inf_le_left).resolve_left hn
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((show I ≤ Ideal.span {a} from
        inf_eq_left.mp he) hz)
      exact hz0 (hb ▸ ha b)
    exact isFrobeniusFunctional_iff.mpr ⟨sep, fun b h ↦ sep b fun a ↦ by rw [mul_comm, h]⟩

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [FiniteDimensional k A]

/-- Over a finite local algebra, a functional is Frobenius precisely if the
socle is simple and the restriction to it is nonzero. -/
theorem isFrobeniusFunctional_iff_socle (φ : A →ₗ[k] k) :
    φ.IsFrobeniusFunctional ↔
      IsSimpleModule A (torsionBySet A A (maximalIdeal A)) ∧
        ∃ z ∈ torsionBySet A A (maximalIdeal A), φ z ≠ 0 := by
  have : IsArtinianRing A := .of_finite k A
  have he := TauCeti.IsLocalRing.isEssential_torsionBySet_maximalIdeal (R := A) (M := A)
  constructor
  · intro h
    have := h.moduleInjective_self
    have hs := TauCeti.IsLocalRing.isSimpleModule_torsionBySet_maximalIdeal_of_injective (R := A)
    exact ⟨hs, (isFrobeniusFunctional_iff_of_isEssential he hs φ).mp h⟩
  · exact fun ⟨hs, hz⟩ ↦ (isFrobeniusFunctional_iff_of_isEssential he hs φ).mpr hz

/-- The Artin local criterion, without assuming the residue field is the ground field. -/
theorem exists_isFrobeniusFunctional_iff_simple_socle (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [FiniteDimensional k A] :
    (∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional) ↔
      IsSimpleModule A (torsionBySet A A (maximalIdeal A)) := by
  refine ⟨fun ⟨φ, h⟩ ↦ ((isFrobeniusFunctional_iff_socle φ).mp h).1, fun hs ↦ ?_⟩
  obtain ⟨z, hz, hz0⟩ := exists_mem_ne_zero_of_ne_bot (isSimpleModule_iff_isAtom.mp hs).ne_bot
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hz0
  exact ⟨φ, (isFrobeniusFunctional_iff_socle φ).mpr ⟨hs, z, hz, hφ ▸ one_ne_zero⟩⟩

end LinearMap
