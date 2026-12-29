/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

public import QPainleve.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Detecting exactness through a functor to diagrams -/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {B J A : Type*} [Category* B] [Category* J] [Category* A] (F : B ⥤ J ⥤ A)

/-- Detect monomorphisms by testing every component. -/
theorem mono_iff_mono_app [HasPullbacks A] [F.PreservesMonomorphisms] [F.ReflectsMonomorphisms]
    {X Y : B} (f : X ⟶ Y) :
    Mono f ↔ ∀ j, Mono ((F.map f).app j) :=
  (F.mono_map_iff_mono f).symm.trans (NatTrans.mono_iff_mono_app (F.map f))

/-- Detect epimorphisms by testing every component. -/
theorem epi_iff_epi_app [HasPushouts A] [F.PreservesEpimorphisms] [F.ReflectsEpimorphisms]
    {X Y : B} (f : X ⟶ Y) :
    Epi f ↔ ∀ j, Epi ((F.map f).app j) :=
  (F.epi_map_iff_epi f).symm.trans (NatTrans.epi_iff_epi_app (F.map f))

variable [Abelian A] [HasZeroMorphisms B] [F.Faithful] [F.PreservesZeroMorphisms]
  (S : ShortComplex B) [S.HasHomology]
  [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]

/-- Exactness can be checked on the vertex sequences of the image. -/
theorem exact_iff_exact_evaluation :
    S.Exact ↔ ∀ j, ((S.map F).map ((evaluation J A).obj j)).Exact :=
  (S.exact_map_iff_of_faithful F).symm.trans
    ((jointlyReflectIsomorphisms_evaluation J A).exact_iff _)

/-- A short complex in the source is short exact exactly when all
the vertex sequences are short exact. -/
theorem shortExact_iff_shortExact_evaluation [F.PreservesMonomorphisms]
    [F.PreservesEpimorphisms] :
    S.ShortExact ↔ ∀ j, ((S.map F).map ((evaluation J A).obj j)).ShortExact := by
  refine Iff.trans ?_ (S.map F).shortExact_iff_forall_evaluation
  constructor
  · intro h
    have := h.mono_f
    have := h.epi_g
    exact h.map F
  · intro h
    exact ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful F).mp h.exact)
      (F.mono_of_mono_map h.mono_f) (F.epi_of_epi_map h.epi_g)

end CategoryTheory.Functor
