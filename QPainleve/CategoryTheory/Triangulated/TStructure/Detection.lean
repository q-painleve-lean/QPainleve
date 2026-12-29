/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Functor

import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Detecting t-structures by a family of functors

A jointly conservative family of t-exact functors detects both halves of a
t-structure by detecting vanishing of the complementary truncations. This
determines the t-structure uniquely. A finite family also detects boundedness
even when each vertex has different bounds.

On hearts the functors are still jointly conservative. Thus Mathlib's
`JointlyReflectIsomorphisms.exact_iff`, `shortExact_iff` and the corresponding
results for monomorphisms and epimorphisms apply. No faithfulness on the
ambient triangulated categories is required.
-/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.JointlyReflectIsomorphisms

variable {C I : Type*} {D : I → Type*} [Category* C] [∀ i, Category* (D i)]
  [Preadditive C] [∀ i, Preadditive (D i)] [HasZeroObject C] [∀ i, HasZeroObject (D i)]
  [HasShift C ℤ] [∀ i, HasShift (D i) ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive]
  [Pretriangulated C] [∀ i, Pretriangulated (D i)]
  {F : ∀ i, C ⥤ D i} [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]
  (t : TStructure C) (u : ∀ i, TStructure (D i)) [∀ i, (F i).TExact t (u i)]
  (hF : JointlyReflectIsomorphisms F)

include hF

/-- An upper bound can be checked after applying each functor. -/
theorem isLE_iff (X : C) (n : ℤ) :
    t.IsLE X n ↔ ∀ i, (u i).IsLE ((F i).obj X) n := by
  rw [t.isLE_iff_isZero_truncGE_obj n (n + 1) rfl, hF.isZero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [(u i).isLE_iff_isZero_truncGE_obj n (n + 1) rfl]
  exact (((F i).truncGECompIso t (u i) (n + 1)).app X).isZero_iff

/-- A lower bound can be checked after applying each functor. -/
theorem isGE_iff (X : C) (n : ℤ) :
    t.IsGE X n ↔ ∀ i, (u i).IsGE ((F i).obj X) n := by
  rw [t.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia), hF.isZero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [(u i).isGE_iff_isZero_truncLE_obj (n - 1) n (by lia)]
  exact (((F i).truncLECompIso t (u i) (n - 1)).app X).isZero_iff

/-- A finite family detects boundedness. The extrema of the vertex bounds
give common bounds, including when the index type is empty. -/
theorem mem_bounded_iff [Finite I] (X : C) :
    t.bounded X ↔ ∀ i, (u i).bounded ((F i).obj X) := by
  simp only [TStructure.mem_bounded_iff, hF.isLE_iff t u, hF.isGE_iff t u]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ i
    exact ⟨⟨a, ha i⟩, ⟨b, hb i⟩⟩
  · intro h
    choose a ha using fun i ↦ (h i).1
    choose b hb using fun i ↦ (h i).2
    obtain ⟨m, hm⟩ := (Set.finite_range a).bddBelow
    obtain ⟨n, hn⟩ := (Set.finite_range b).bddAbove
    exact ⟨⟨m, fun i ↦ (u i).isGE_of_ge _ m (a i) (hm ⟨i, rfl⟩)⟩,
      ⟨n, fun i ↦ (u i).isLE_of_le _ (b i) n (hn ⟨i, rfl⟩)⟩⟩

/-- There is at most one t-structure making the family t-exact. -/
theorem tStructure_eq (t' : TStructure C) [∀ i, (F i).TExact t' (u i)] : t = t' := by
  apply TStructure.ext
  · funext n X
    exact propext (by rw [t.le_iff_isLE, t'.le_iff_isLE, hF.isLE_iff t u, hF.isLE_iff t' u])
  · funext n X
    exact propext (by rw [t.ge_iff_isGE, t'.ge_iff_isGE, hF.isGE_iff t u, hF.isGE_iff t' u])

/-- Test t-exactness of a functor into the source by postcomposition. -/
theorem tExact_iff_comp {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    (G : B ⥤ C) [G.CommShift ℤ] [G.IsTriangulated] (s : TStructure B) :
    G.TExact s t ↔ ∀ i, (G ⋙ F i).TExact s (u i) := by
  refine ⟨fun h i ↦ h.comp inferInstance, fun h ↦ ⟨?_, ?_⟩⟩
  · exact .mk _ _ _ fun X _ ↦ (hF.isLE_iff t u _ _).mpr
      fun i ↦ (G ⋙ F i).isLE_obj s (u i) X 0
  · exact .mk _ _ _ fun X _ ↦ (hF.isGE_iff t u _ _).mpr
      fun i ↦ (G ⋙ F i).isGE_obj s (u i) X 0

/-- The induced family on hearts jointly reflects isomorphisms. -/
theorem heartFunctor :
    JointlyReflectIsomorphisms (fun i ↦ (F i).heartFunctor t (u i)) where
  isIso {X Y} f hf := by
    have : IsIso (t.heart.ι.map f) := by
      refine (hF.isIso_iff _).mpr fun i ↦ ?_
      exact (NatIso.isIso_map_iff ((F i).heartFunctorCompιIso t (u i)) f).mp
        ((u i).heart.ι.map_isIso ((F i).heartFunctor t (u i) |>.map f))
    exact isIso_of_reflects_iso f t.heart.ι

end CategoryTheory.JointlyReflectIsomorphisms

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

/-- Repeating a conservative functor over a nonempty index set gives
a jointly conservative family. -/
theorem jointlyReflectIsomorphisms_const {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.ReflectsIsomorphisms] (I : Type*) [Nonempty I] :
    JointlyReflectIsomorphisms (fun _ : I ↦ F) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun f h ↦ by
    have := h i
    exact isIso_of_reflects_iso f F⟩

/-- A conservative t-exact triangulated functor detects upper bounds. -/
theorem isLE_iff_isLE_obj (F : C ⥤ D)
    [F.ReflectsIsomorphisms] [F.CommShift ℤ] [F.IsTriangulated]
    (t : TStructure C) (s : TStructure D) [F.TExact t s] (X : C) (n : ℤ) :
    t.IsLE X n ↔ s.IsLE (F.obj X) n := by
  simpa only [forall_const] using
    (F.jointlyReflectIsomorphisms_const Unit).isLE_iff t (fun _ ↦ s) X n

/-- A conservative t-exact triangulated functor detects lower bounds. -/
theorem isGE_iff_isGE_obj (F : C ⥤ D)
    [F.ReflectsIsomorphisms] [F.CommShift ℤ] [F.IsTriangulated]
    (t : TStructure C) (s : TStructure D) [F.TExact t s] (X : C) (n : ℤ) :
    t.IsGE X n ↔ s.IsGE (F.obj X) n := by
  simpa only [forall_const] using
    (F.jointlyReflectIsomorphisms_const Unit).isGE_iff t (fun _ ↦ s) X n

end CategoryTheory.Functor
