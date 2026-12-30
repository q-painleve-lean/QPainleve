/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import QPainleve.CategoryTheory.ObjectProperty.Boundaries

/-!
# Terms and operations on strictly perfect complexes

Cycles in the exact upper tail of a bounded-above resolution are finite
locally free, including the cycles in the last possible cohomology degree.
This calculation needs no lower bound on the complex.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

/-- For a bounded-above complex exact above `n`, finite local freeness in
degrees at least `n` suffices to make the cycles in degree `n` finite locally free. -/
theorem isFiniteLocallyFree_cycles_of_isStrictlyLE (b n : ℤ) [K.IsStrictlyLE b]
    (hfree : ∀ i, n ≤ i → isFiniteLocallyFree X (K.X i))
    (hex : ∀ i, n < i → K.ExactAt i) : isFiniteLocallyFree X (K.cycles n) := by
  have above (i : ℤ) (hi : b < i) : isFiniteLocallyFree X (K.cycles i) :=
    (isFiniteLocallyFree X).prop_of_isZero ((K.isZero_of_isStrictlyLE b i hi).of_mono (K.iCycles i))
  induction n using Int.inductionOn' (b := b + 1) with
  | zero => exact above (b + 1) (by lia)
  | succ i hi _ => exact above _ (by lia)
  | pred i _ ih =>
    have hs := K.shortExact_mk_iCycles_toCycles (i - 1) i (by simp) (hex i (by lia))
    exact hs.isFiniteLocallyFree_X₁ (hfree _ le_rfl)
      (ih (fun j hj ↦ hfree j (by lia)) (fun j hj ↦ hex j (by lia)))

namespace isStrictlyPerfect

/-- The bundle in degree `n` of a strictly perfect complex. -/
def term (h : isStrictlyPerfect X K) (n : ℤ) : FiniteLocallyFreeSheaf X :=
  ⟨K.X n, (isStrictlyPerfect_iff K).mp h |>.2 n⟩

@[simp]
lemma term_obj (h : isStrictlyPerfect X K) (n : ℤ) : (h.term n).obj = K.X n := (rfl)

/-- Cohomology sheaves of a strictly perfect complex are coherent. -/
theorem isFinitePresentation_homology [IsLocallyNoetherian X] (h : isStrictlyPerfect X K) (n : ℤ) :
    (K.homology n).IsFinitePresentation := by
  have ht (i : ℤ) : isFinitePresentation X (K.X i) := by
    rw [← h.term_obj i]
    exact inferInstanceAs (h.term i).obj.IsFinitePresentation
  exact (isFinitePresentation X).prop_homology_of_prop_X_prev_X_next K n (ht _) (ht _) (ht _)

/-- The boundary sheaves are coherent, even when they are not vector bundles. -/
theorem isFinitePresentation_boundaries [IsLocallyNoetherian X]
    (h : isStrictlyPerfect X K) (i : ℤ) :
    (kernel (K.homologyπ i)).IsFinitePresentation := by
  have ht (n : ℤ) : isFinitePresentation X (K.X n) :=
    (((isStrictlyPerfect_iff K).mp h).2 n).2
  exact (isFinitePresentation X).prop_boundaries_of_prop_X_prev_X_next K i (ht _) (ht _) (ht _)

/-- Shifting a complex reindexes its bundled terms. -/
@[simp]
lemma term_shift (h : isStrictlyPerfect X K) (m n : ℤ) :
    term (K := K⟦m⟧) ((isStrictlyPerfect X).le_shift m K h) n = h.term (n + m) := by
  apply ObjectProperty.FullSubcategory.ext
  exact (term_obj (K := K⟦m⟧) _ n).trans
    ((shiftFunctor_obj_X' K m n).trans (h.term_obj _).symm)

/-- The term in the occupied degree of a single complex is the original bundle. -/
@[simp]
lemma term_single (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (isStrictlyPerfect_single n E.property).term n = E := by
  apply ObjectProperty.FullSubcategory.ext
  rw [term_obj, single_obj_X_self]

/-- Cycles are finite locally free from the last possible nonvanishing
cohomology degree onwards. -/
theorem isFiniteLocallyFree_cycles (h : isStrictlyPerfect X K) (n : ℤ)
    (hex : ∀ i, n < i → K.ExactAt i) : isFiniteLocallyFree X (K.cycles n) := by
  obtain ⟨hb, hfree⟩ := (isStrictlyPerfect_iff K).mp h
  obtain ⟨_, b, _, _⟩ := (bounded_iff _ _).mp hb
  exact isFiniteLocallyFree_cycles_of_isStrictlyLE b n (fun i _ ↦ hfree i) hex

/-- A strictly perfect complex is zero outside a finite set of degrees. -/
theorem support (h : isStrictlyPerfect X K) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.X n) :=
  (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1

/-- Termwise pullback preserves strict perfectness, without flatness. -/
theorem map_pullback {Y : Scheme.{u}} (h : isStrictlyPerfect X K) (f : Y ⟶ X) :
    isStrictlyPerfect Y (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) := by
  obtain ⟨hb, hv⟩ := (isStrictlyPerfect_iff K).mp h
  exact (isStrictlyPerfect_iff _).mpr ⟨(pullback f).bounded_mapHomologicalComplex hb,
    fun n ↦ isFiniteLocallyFree_pullback f (hv n)⟩

/-- The bundle in degree `n` of the pullback is the pullback of the bundle in degree `n`. -/
@[simp]
lemma term_map_pullback {Y : Scheme.{u}} (h : isStrictlyPerfect X K) (f : Y ⟶ X) (n : ℤ) :
    (h.map_pullback f).term n = (FiniteLocallyFreeSheaf.pullback f).obj (h.term n) := by
  apply ObjectProperty.FullSubcategory.ext
  rw [term_obj, FiniteLocallyFreeSheaf.pullback_obj_obj, term_obj,
    Functor.mapHomologicalComplex_obj_X]

/-- Tensoring termwise with a vector bundle preserves strict perfectness. -/
theorem map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X) :
    isStrictlyPerfect X (((tensorRight E.obj).mapHomologicalComplex (.up ℤ)).obj K) := by
  refine (isStrictlyPerfect_iff _).mpr ⟨(tensorRight E.obj).bounded_mapHomologicalComplex
    ((isStrictlyPerfect_iff K).mp h).1, fun n ↦ ?_⟩
  rw [Functor.mapHomologicalComplex_obj_X, ← h.term_obj n]
  exact (h.term n ⊗ E).property

/-- Tensor products of the terms are the terms of the twisted complex. -/
@[simp]
lemma term_map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (h.map_tensorRight E).term n = h.term n ⊗ E := by
  apply ObjectProperty.FullSubcategory.ext
  rw [term_obj, Functor.mapHomologicalComplex_obj_X, ← h.term_obj n]
  rfl

/-- Strictly perfect complexes are closed under extensions in the category
of complexes of sheaves. -/
instance : (isStrictlyPerfect X).IsClosedUnderExtensions := by
  rw [isStrictlyPerfect_eq_inf]
  infer_instance

variable {S : ShortComplex (CochainComplex X.Modules ℤ)} (hs : S.ShortExact)
  (h₂ : isStrictlyPerfect X S.X₂) (h₃ : isStrictlyPerfect X S.X₃)

include hs h₂ h₃ in
/-- The kernel of a surjection of strictly perfect complexes is strictly perfect. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.isStrictlyPerfect_X₁ :
    isStrictlyPerfect X S.X₁ := by
  have ht := (shortExact_iff_degreewise_shortExact S).mp hs
  refine (isStrictlyPerfect_iff _).mpr ⟨?_, fun n ↦
    (ht n).isFiniteLocallyFree_X₁ (h₂.term n).property (h₃.term n).property⟩
  obtain ⟨s, h⟩ := h₂.support
  refine (bounded_iff_exists_finset_isZero_X _ _).mpr ⟨s, fun n hn ↦ ?_⟩
  have := (ht n).mono_f
  exact (h n hn).of_mono ((S.map (eval _ _ n)).f)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
