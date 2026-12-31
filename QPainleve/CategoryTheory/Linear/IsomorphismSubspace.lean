/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import QPainleve.LinearAlgebra.Eigenspace.Evaluation
import TauCeti.CategoryTheory.Endomorphism

/-! # Linear spaces of isomorphisms

The pencil criterion tests the differences of two morphisms. For a subspace
of morphisms, postcomposition acts on the source endomorphisms and reduces
the rank bound to the linear evaluation criterion.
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
  have : Nontrivial (X ⟶ X) := End.homEquiv.symm.nontrivial
  have hb : Function.Bijective ((Linear.comp (S := k) X X Y).flip f) :=
    ((asIso f).homToEquiv (Z := X)).bijective
  obtain ⟨c, hc, hu⟩ := LinearMap.existsUnique_eq_smul_of_injective_apply_of_bijective_apply
    (Linear.comp X X Y).flip hb g (fun c hc ↦ by
      have := h c (sub_ne_zero.mpr (sub_ne_zero.mp hc).symm)
      intro a b hab
      change a ≫ (g - c • f) = b ≫ (g - c • f) at hab
      rw [← cancel_mono (c • f - g), ← neg_sub g, Preadditive.comp_neg,
        Preadditive.comp_neg, hab])
  exact ⟨c, hc.symm, fun d hd ↦ hu d hd.symm⟩

/-- A linear subspace consisting of zero and isomorphisms has rank at
most one over an algebraically closed field, assuming only finiteness of
the endomorphism space of the source. -/
theorem _root_.Submodule.rank_le_one_of_isIso_of_ne_zero (S : Submodule k (X ⟶ Y))
    (h : ∀ f ∈ S, f ≠ 0 → IsIso f) : Module.rank k S ≤ 1 := by
  rcases subsingleton_or_nontrivial S with hs | hn
  · simp
  obtain ⟨f, hf⟩ := exists_ne (0 : S)
  have hf' : f.val ≠ 0 := fun e ↦ hf (Subtype.ext e)
  have : Nontrivial (End X) :=
    TauCeti.nontrivial_end_of_not_isZero (fun h ↦ hf' (h.eq_zero_of_src f.val))
  have : Nontrivial (X ⟶ X) := End.homEquiv.symm.nontrivial
  apply LinearMap.rank_le_one_of_bijective_apply ((Linear.comp X X Y).flip ∘ₗ S.subtype)
  intro g hg
  have := h g.val g.property fun he ↦ hg (Subtype.ext he)
  exact ((asIso g.val).homToEquiv (Z := X)).bijective

end CategoryTheory.Linear
