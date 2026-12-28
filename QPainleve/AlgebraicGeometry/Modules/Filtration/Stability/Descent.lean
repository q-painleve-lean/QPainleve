/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.BaseChange
public import QPainleve.AlgebraicGeometry.Sites.GeometricPoint

/-! # Locality of geometric index stability -/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}} (f : ∀ j, T j ⟶ Y)
    {A : Y.Modules} [MonObj A] {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)]
    {I : Type*} {W : Mod Y.Modules A} {P : I → Subobject W.X}

/-- To detect stability it suffices to cover all geometric points over
their given fields. The local algebras need not surject onto the pulled
back algebra in this direction. -/
theorem GeometricallyIndexStable.of_forall_baseChange
    (hf : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      Sieve.ofArrows T f x)
    (h : ∀ j, GeometricallyIndexStable ((Mod.baseChange (pullback (f j)) (a j)).obj W)
      (fun i ↦ pulled (f j) (P i))) :
    GeometricallyIndexStable W P := by
  rw [geometricallyIndexStable_iff]
  intro K _ _ x
  obtain ⟨j, y, rfl⟩ := Sieve.ofArrows.exists (hf x)
  exact (h j).comp (f j) (a j) y

/-- Stability is fppf local, with arbitrary epimorphic comparisons of
acting algebras. The generators need only generate a covering sieve. -/
theorem geometricallyIndexStable_iff_forall_baseChange [∀ j, Epi (a j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fppfTopology Y) :
    GeometricallyIndexStable W P ↔
      ∀ j, GeometricallyIndexStable ((Mod.baseChange (pullback (f j)) (a j)).obj W)
        (fun i ↦ pulled (f j) (P i)) :=
  ⟨fun h j ↦ h.baseChange (f j) (a j),
    GeometricallyIndexStable.of_forall_baseChange f a
      (fun x ↦ Scheme.mem_of_geometricPoint_of_mem_fppfTopology hf x)⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
