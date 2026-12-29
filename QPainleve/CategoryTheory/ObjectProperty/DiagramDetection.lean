/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Detecting exactness in full subcategories of diagrams

When the inclusion is exact, exactness can be checked at all vertices.
For detecting monomorphisms or epimorphisms separately, it suffices that
the inclusion preserve the corresponding class of morphisms.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

/-- Precomposing with a conservative functor preserves joint conservativity. -/
theorem JointlyReflectIsomorphisms.precomp {C B I : Type*} {D : I → Type*}
    [Category* C] [Category* B]
    [∀ i, Category* (D i)] {F : ∀ i, C ⥤ D i} (hF : JointlyReflectIsomorphisms F)
    (G : B ⥤ C) [G.ReflectsIsomorphisms] :
    JointlyReflectIsomorphisms (fun i ↦ G ⋙ F i) where
  isIso f h := by
    have := (hF.isIso_iff (G.map f)).mpr h
    exact isIso_of_reflects_iso f G

/-- A natural transformation is invertible when it is invertible at every
object of the indexing category. -/
theorem jointlyReflectIsomorphisms_evaluation (J A : Type*) [Category* J] [Category* A] :
    JointlyReflectIsomorphisms (fun j ↦ (evaluation J A).obj j) where
  isIso f h := (NatTrans.isIso_iff_isIso_app f).mpr h

namespace ObjectProperty

variable {J A : Type*} [Category* J] [Category* A] (P : ObjectProperty (J ⥤ A))

/-- Detect monomorphisms by testing every component. -/
theorem mono_iff_mono_app [HasPullbacks A] [P.ι.PreservesMonomorphisms]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Mono f ↔ ∀ j, Mono (f.hom.app j) := by
  rw [← NatTrans.mono_iff_mono_app]
  exact ⟨fun _ ↦ P.ι.map_mono f, P.ι.mono_of_mono_map⟩

/-- Detect epimorphisms by testing every component. -/
theorem epi_iff_epi_app [HasPushouts A] [P.ι.PreservesEpimorphisms]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Epi f ↔ ∀ j, Epi (f.hom.app j) := by
  rw [← NatTrans.epi_iff_epi_app]
  exact ⟨fun _ ↦ P.ι.map_epi f, P.ι.epi_of_epi_map⟩

variable [Abelian A] (S : ShortComplex P.FullSubcategory) [S.HasHomology]
  [P.ι.PreservesLeftHomologyOf S] [P.ι.PreservesRightHomologyOf S]

/-- Exactness in the full subcategory amounts to exactness of all vertex
sequences in the coefficient category. -/
theorem exact_iff_exact_evaluation :
    S.Exact ↔ ∀ j, ((S.map P.ι).map ((evaluation J A).obj j)).Exact :=
  (S.exact_map_iff_of_faithful P.ι).symm.trans
    ((jointlyReflectIsomorphisms_evaluation J A).exact_iff _)

/-- A short complex in the full subcategory is short exact exactly when all
the vertex sequences are short exact. -/
theorem shortExact_iff_shortExact_evaluation [P.ι.PreservesMonomorphisms]
    [P.ι.PreservesEpimorphisms] :
    S.ShortExact ↔ ∀ j, ((S.map P.ι).map ((evaluation J A).obj j)).ShortExact := by
  refine Iff.trans ?_ (S.map P.ι).shortExact_iff_forall_evaluation
  constructor
  · intro h
    have := h.mono_f
    have := h.epi_g
    exact ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful P.ι).mpr h.exact)
      (P.ι.map_mono S.f) (P.ι.map_epi S.g)
  · intro h
    exact ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful P.ι).mp h.exact)
      (P.ι.mono_of_mono_map h.mono_f) (P.ι.epi_of_epi_map h.epi_g)

end ObjectProperty

end CategoryTheory
