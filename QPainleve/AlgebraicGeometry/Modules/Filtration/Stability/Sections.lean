/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Transport
public import QPainleve.Algebra.Category.ModuleCat.Subobject

/-! # Index stability on the sections of a sheaf with algebra action -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {A B : Y.Modules} [MonObj A] [MonObj B]
    {I K : Type*} [DivisionRing K] (G : Y.Modules ⥤ ModuleCat.{v} K)
    (W : Mod Y.Modules A) (P : I → Subobject W.X)

/-- Test index stability of the vector space obtained by a functor to
modules. Use all sections of the acting algebra, with the ranges of the
mapped inclusions as the labelled subspaces. -/
def IsStableOn : Prop :=
  Submodule.IsIndexStable (K := K)
    (fun c : 𝟙_ Y.Modules ⟶ A ↦ (G.map (Action.operator W c)).hom)
    (fun i ↦ LinearMap.range (G.map (P i).arrow).hom)

theorem isStableOn_iff : IsStableOn G W P ↔
    Submodule.IsIndexStable (K := K)
      (fun c : 𝟙_ Y.Modules ⟶ A ↦ (G.map (Action.operator W c)).hom)
      (fun i ↦ LinearMap.range (G.map (P i).arrow).hom) := by rfl

namespace IsStableOn

variable {G W P} {Z : Mod Y.Modules A}

/-- Transport of the labelled module preserves the stability test. -/
theorem mapIso (h : IsStableOn G W P) (e : W ≅ Z) :
    IsStableOn G Z (fun i ↦ Subobject.mapIsoToOrderIso
      (id (α := W.X ≅ Z.X) ((Mod.forget A).mapIso e)) (P i)) := by
  let d : W.X ≅ Z.X := (Mod.forget A).mapIso e
  unfold IsStableOn at h ⊢
  refine h.of_equiv (G.mapIso d).toLinearEquiv (fun i ↦ ?_) (fun c ↦ ⟨c, ?_⟩)
  · rw [G.range_map_mapIsoToOrderIso]
    exact Submodule.comap_map_eq_of_injective (G.mapIso d).toLinearEquiv.injective _
  · intro x
    have hc := congrArg (fun b ↦ G.map b) (Action.operator_hom e.hom c)
    rw [Functor.map_comp, Functor.map_comp] at hc
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc) x

/-- Stability is invariant under isomorphisms identifying the given labels. -/
theorem mapIso_iff {Q : I → Subobject Z.X} (e : W ≅ Z)
    (hP : ∀ i, Subobject.mapIsoToOrderIso
      (id (α := W.X ≅ Z.X) ((Mod.forget A).mapIso e)) (P i) = Q i) :
    IsStableOn G W P ↔ IsStableOn G Z Q := by
  constructor
  · intro h
    rw [← funext hP]
    exact h.mapIso e
  · intro h
    have hi (i) : Subobject.mapIsoToOrderIso
        (id (α := Z.X ≅ W.X) ((Mod.forget A).mapIso e.symm)) (Q i) = P i :=
      Subobject.inv_eq_of_mapIso_eq (id (α := W.X ≅ Z.X) ((Mod.forget A).mapIso e))
        (S := P i) (T := Q i) (hP i)
    rw [← funext hi]
    exact h.mapIso e.symm

/-- Enlarging the acting algebra can only reduce the family of subspaces to test. -/
theorem of_restrict (a : B ⟶ A) [IsMonHom a]
    (h : IsStableOn G ((Mod.comap a).obj W) P) : IsStableOn G W P := by
  unfold IsStableOn at h ⊢
  apply h.of_equiv (LinearEquiv.refl K _) (fun _ ↦ rfl)
  intro c
  refine ⟨c ≫ a, ?_⟩
  rw [Action.operator_restrict]
  exact fun _ ↦ rfl

/-- Restriction of scalars preserves stability when every section lifts. -/
theorem restrict (h : IsStableOn G W P) (a : B ⟶ A) [IsMonHom a]
    (ha : Function.Surjective fun c : 𝟙_ Y.Modules ⟶ B ↦ c ≫ a) :
    IsStableOn G ((Mod.comap a).obj W) P := by
  unfold IsStableOn at h ⊢
  apply h.of_equiv (LinearEquiv.refl K _) (fun _ ↦ rfl)
  intro c
  obtain ⟨b, rfl⟩ := ha c
  refine ⟨b, ?_⟩
  rw [Action.operator_restrict]
  exact fun _ ↦ rfl

end IsStableOn

end AlgebraicGeometry.Scheme.Modules.Filtration
