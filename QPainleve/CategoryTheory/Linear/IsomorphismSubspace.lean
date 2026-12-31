/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-! # Linear spaces of isomorphisms

The spectral argument in Schur's lemma also works for a subspace of
morphisms which need not contain all morphisms or be closed under
composition.
-/

public section

namespace CategoryTheory.Linear

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} [FiniteDimensional k (X ⟶ X)]

/-- Given an isomorphism `f`, the pencil `c • f - g` contains a singular
member. If every nonzero member is invertible, `g` is a scalar multiple
of `f`. -/
theorem existsUnique_smul_eq_of_isIso_sub {f : X ⟶ Y} [IsIso f] (hf : f ≠ 0)
    (g : X ⟶ Y) (h : ∀ c : k, c • f - g ≠ 0 → IsIso (c • f - g)) :
    ∃! c : k, c • f = g := by
  have : Nontrivial (End X) :=
    TauCeti.nontrivial_end_of_not_isZero (fun h ↦ hf (h.eq_zero_of_src f))
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of (g ≫ inv f))
  rw [spectrum.mem_iff, isUnit_iff_isIso, End.sub_asHom, End.algebraMap_asHom] at hc
  have he : c • f = g := by
    by_contra he
    have := h c (sub_ne_zero.mpr he)
    apply hc
    simpa only [Preadditive.sub_comp, smul_comp, IsIso.hom_inv_id] using
      (inferInstance : IsIso ((c • f - g) ≫ inv f))
  exact ⟨c, he, fun d hd ↦ smul_left_injective k hf (hd.trans he.symm)⟩

/-- A linear subspace consisting of zero and isomorphisms has rank at
most one over an algebraically closed field, assuming only finiteness of
the endomorphism space of the source. -/
theorem _root_.Submodule.rank_le_one_of_isIso_of_ne_zero (S : Submodule k (X ⟶ Y))
    (h : ∀ f ∈ S, f ≠ 0 → IsIso f) : Module.rank k S ≤ 1 := by
  rcases subsingleton_or_nontrivial S with hs | hn
  · simp
  obtain ⟨f, hf⟩ := exists_ne (0 : S)
  have hf' : f.val ≠ 0 := fun e ↦ hf (Subtype.ext e)
  have := h f f.property hf'
  refine rank_le_one f fun g ↦ ?_
  obtain ⟨c, he, -⟩ := existsUnique_smul_eq_of_isIso_sub (k := k) hf' g.val fun c ↦
    h _ (S.sub_mem (S.smul_mem c f.property) g.property)
  exact ⟨c, Subtype.ext he⟩

end CategoryTheory.Linear
