/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Directed
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import QPainleve.RingTheory.Flat.Directed

/-! # Flatness from a cofinal system of intersections

A directed union of subsheaves flat over a given base is flat over that base.
In particular, for finitely many exhaustive filtrations it is enough to check
flatness of simultaneous intersections along any coinitial system.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {M : X.Modules} {J : Type*} {π : X ⟶ S}

/-- Relative flatness passes to a directed union of subsheaves, with no
flatness hypothesis on the structure morphism. -/
theorem IsFlatOver.of_directed_iSup_eq_top {U : J → Subobject M}
    (hd : Directed (· ≤ ·) U) (he : ⨆ j, U j = ⊤)
    (hf : ∀ j, (U j : X.Modules).IsFlatOver π) : M.IsFlatOver π := by
  rw [isFlatOver_iff]
  intro x
  let R := S.presheaf.stalk (π x)
  let A := X.presheaf.stalk x
  let : Algebra R A := (π.stalkMap x).hom.toAlgebra
  let (N : X.Modules) : Module R (N.presheaf.stalk x) := Module.compHom _ (π.stalkMap x).hom
  have (N : X.Modules) : IsScalarTower R A (N.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  let P := fun j ↦ (stalkSubmodule x (U j)).restrictScalars R
  refine Module.Flat.of_directed_iSup_eq_top (P := P) ?_ ?_ ?_
  · intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, fun _ h ↦ monotone_stalkSubmodule x hi h,
      fun _ h ↦ monotone_stalkSubmodule x hj h⟩
  · unfold P
    rw [← Submodule.restrictScalars_iSup, ← stalkSubmodule_iSup, he, stalkSubmodule_top,
      Submodule.restrictScalars_top]
  · intro j
    have := (isFlatOver_iff.mp (hf j)) x
    exact Module.Flat.of_linearEquiv ((stalkSubmoduleEquiv x (U j)).symm.restrictScalars R)

variable {I L : Type*} [Finite I] [Preorder J] [IsDirectedOrder J] [Nonempty J] [Preorder L]
    {P : I → L → Subobject M} (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ l, P i l = ⊤)
    {c : J → I → L} (hc : Antitone c) (hb : ∀ i l, ∃ j, c j i ≤ l)

include ha he hc hb

/-- Only the intersections at the indicated coinitial bounds need be flat. -/
theorem IsFlatOver.of_coinitial_intersections
    (hf : ∀ j, IsFlatOver (⨅ i, P i (c j i) : Subobject M) π) : M.IsFlatOver π := by
  have hm : Monotone fun j ↦ ⨅ i, P i (c j i) :=
    fun _ _ e ↦ iInf_mono fun i ↦ ha i (hc e i)
  exact IsFlatOver.of_directed_iSup_eq_top hm.directed_le
    (iSup_iInf_eq_top_of_coinitial ha he hc hb) hf

/-- A coinitial family of vector bundle intersections gives flatness over
any base over which the scheme is flat. -/
theorem isFlatOver_of_coinitial_isFiniteLocallyFree (π : X ⟶ S) [Flat π]
    (hf : ∀ j, isFiniteLocallyFree X (⨅ i, P i (c j i) : Subobject M)) :
    M.IsFlatOver π := by
  refine IsFlatOver.of_coinitial_intersections ha he hc hb fun j ↦ ?_
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨_, hf j⟩
  have (x : X) : Module.Free (X.presheaf.stalk x) (E.obj.presheaf.stalk x) :=
    E.free_stalk x
  exact IsFlatOver.of_flat (M := E.obj) π

end AlgebraicGeometry.Scheme.Modules
