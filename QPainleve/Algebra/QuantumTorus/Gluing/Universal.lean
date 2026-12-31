/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Operators

/-! # Maps out of the integer gluing with its quantum torus action -/

public noncomputable section

open Multiplicative Module QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace Units

variable {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V id (· + 1) L D
local notation "ι" => vertex V id (· + 1) L D

variable (U : (End R H)ˣ) {B : (End R K)ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))
    {M : Type*} [AddCommGroup M] [Module R M] (T : Operators q (End R M))

local notation "p" => gluingOperators q l r U hu hv

/-- Extending a map from the zero vertex to an intertwiner requires just
compatibility with the coordinate and the single gluing relation. -/
theorem existsUnique_semiconj_gluingOperators (f : H →ₗ[R] M)
    (hx : Function.Semiconj f U.val T.X.val) (hf : ∀ y, f (l y) = T.F.val (f (r y))) :
    ∃! g : W →ₗ[R] M, (∀ x, g (ι 0 x) = f x) ∧ Function.Semiconj g (p).F.val T.F.val ∧
      Function.Semiconj g (p).X.val T.X.val := by
  let ρ := (Units.coeHom (End R M)).comp (zpowersHom _ T.F)
  have he : ∀ y, f (l y) = ρ (ofAdd 1) (f (r y)) := by
    intro y
    change f (l y) = (T.F ^ (1 : ℤ)).val (f (r y))
    rw [zpow_one, hf]
  let g := liftEquivariant (1 : ℤ) l r ρ f he
  have hg (j : ℤ) (x : H) : g (ι j x) = (T.F ^ j).val (f x) :=
    liftEquivariant_vertex (1 : ℤ) l r ρ f he j x
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [hg, zpow_zero, Units.val_one, one_apply_eq_self]
  · intro z
    have e := liftEquivariant_translate (1 : ℤ) l r ρ f he 1 z
    change g (translate (1 : ℤ) l r 1 z) = (T.F ^ (1 : ℤ)).val (g z) at e
    rwa [← gluingOperators_F_val q l r U hu hv, zpow_one] at e
  · suffices g.comp (p).X.val = T.X.val.comp g from fun z ↦ DFunLike.congr_fun this z
    apply DirectSum.Gluing.hom_ext
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, gluingOperators_X_vertex,
      map_smul, hg, hx x, hg]
    exact (T.X_F_zpow i (f x)).symm
  · rintro u ⟨h₀, hF, -⟩
    apply DirectSum.Gluing.hom_ext
    intro j x
    rw [gluingOperators_F_val] at hF
    have e := apply_vertex_of_semiconj_translate (1 : ℤ) l r 1 T.F (g := u) hF j 0 x
    rw [zsmul_eq_mul, mul_one, Int.cast_id, add_zero, h₀] at e
    rw [hg]
    exact e

end Units
