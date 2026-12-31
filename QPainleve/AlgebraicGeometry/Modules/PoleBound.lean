/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Pullback

/-!
# Comparing maps with a common pole bound

A commutative square of schemes lets us test a square of module maps after
restriction. The source and target maps have a common denominator. The two
vertical arrows may be given only on the new base.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Functor.OplaxMonoidal Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y U V : Scheme.{u}} {p : Y ⟶ X} {j : U ⟶ X}
    {k : V ⟶ Y} {t : V ⟶ U} {E F E' F' : X.Modules}

private theorem pullback_map_of_comp_eq {D M N : X.Modules} (sq : CommSq t k j p)
    (w : D ⟶ M) (a : D ⟶ N) (φ : (pullback j).obj M ⟶ (pullback j).obj N)
    (h : (pullback j).map a = (pullback j).map w ≫ φ) :
    (pullback k).map ((pullback p).map a) = (pullback k).map ((pullback p).map w) ≫
      (pullbackCompIsoOfCommSq sq).inv.app M ≫
      (pullback t).map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N := by
  let c := pullbackCompIsoOfCommSq sq
  have he := NatIso.naturality_1 c a
  have hw := c.inv.naturality w
  dsimp only [Functor.comp_map] at he hw
  rw [← he, h, Functor.map_comp, Category.assoc, ← reassoc_of% hw]

local notation "P" => pullback p
local notation "K" => pullback k
local notation "T" => pullback t

variable (sq : CommSq t k j p) (I : X.IdealSheafData)
    (a : E ⊗ I.sheaf ⟶ E') (b : F ⊗ I.sheaf ⟶ F')
    (φ : (pullback j).obj E ⟶ (pullback j).obj E') (ψ : (pullback j).obj F ⟶ (pullback j).obj F')
    (ha : (pullback j).map a = (pullback j).map (I.tensorSheafι E) ≫ φ)
    (hb : (pullback j).map b = (pullback j).map (I.tensorSheafι F) ≫ ψ)
    (g : (pullback p).obj E ⟶ (pullback p).obj F) (g' : (pullback p).obj E' ⟶ (pullback p).obj F')

local notation "c" => pullbackCompIsoOfCommSq sq

include ha hb

private theorem pullback_map_cleared_eq_iff :
    (K).map ((P).map a ≫ g') = (K).map (
      (δ (P) E I.sheaf ≫ (g ▷ (P).obj I.sheaf) ≫ μ (P) F I.sheaf) ≫ (P).map b) ↔
      (K).map ((P).map (I.tensorSheafι E)) ≫
          (c).inv.app E ≫ (T).map φ ≫ (c).hom.app E' ≫ (K).map g' =
        (K).map ((P).map (I.tensorSheafι E)) ≫
          (K).map g ≫ (c).inv.app F ≫ (T).map ψ ≫ (c).hom.app F' := by
  rw [Functor.map_comp, Functor.map_comp, pullback_map_of_comp_eq sq _ _ _ ha,
    pullback_map_of_comp_eq sq _ _ _ hb, ← Functor.map_comp_assoc,
    I.twist_comp_pullback_map_tensorSheafι, Functor.map_comp]
  simp only [Category.assoc]

/-- A cleared equation implies the original square on restriction if the
restricted inclusion of the source twist is epic. -/
theorem pullback_comm_of_cleared_eq [Epi ((K).map ((P).map (I.tensorSheafι E)))]
    (h : (P).map a ≫ g' = (δ (P) E I.sheaf ≫ (g ▷ (P).obj I.sheaf) ≫ μ (P) F I.sheaf) ≫ (P).map b) :
    ((c).inv.app E ≫ (T).map φ ≫ (c).hom.app E') ≫ (K).map g' =
      (K).map g ≫ (c).inv.app F ≫ (T).map ψ ≫ (c).hom.app F' := by
  have he := (pullback_map_cleared_eq_iff sq I a b φ ψ ha hb g g').mp (congrArg (K).map h)
  simpa only [Category.assoc, cancel_epi] using he

/-- Commutation gives the cleared equation on restriction, even when the
denominator vanishes there. -/
theorem pullback_map_cleared_eq_of_comm
    (h : ((c).inv.app E ≫ (T).map φ ≫ (c).hom.app E') ≫ (K).map g' =
        (K).map g ≫ (c).inv.app F ≫ (T).map ψ ≫ (c).hom.app F') :
    (K).map ((P).map a ≫ g') = (K).map (
      (δ (P) E I.sheaf ≫ (g ▷ (P).obj I.sheaf) ≫ μ (P) F I.sheaf) ≫ (P).map b) := by
  rw [pullback_map_cleared_eq_iff sq I a b φ ψ ha hb g g']
  simpa only [Category.assoc] using congrArg ((K).map ((P).map (I.tensorSheafι E)) ≫ ·) h

end AlgebraicGeometry.Scheme.Modules
