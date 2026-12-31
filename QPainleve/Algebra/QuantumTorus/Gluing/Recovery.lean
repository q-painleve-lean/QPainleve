/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Operators
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Orbit
import QPainleve.Algebra.QuantumTorus.Gluing.Universal
import QPainleve.Algebra.QuantumTorus.Intertwiner

/-!
# Recovering the torus action by gluing an orbit

It suffices for the coordinate `X` to preserve the starting submodule.
Its action on the overlap is then forced. The map from the gluing
intertwines the torus action even when its translates fail to span.
-/

public noncomputable section

open scoped Pointwise
open Module LinearMap.GeneralLinearGroup Submodule
open QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace QPainleve.IntegralTorus.Operators

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q : Rˣ} (p : Operators q (End R M)) {H : Submodule R M} (hX : p.X • H = H)

local notation "F" => p.F
local notation "K" => H ⊓ F • H
local notation "r" => shiftBack H F

include hX in
/-- The coordinate preserves the common submodule of two consecutive translates. -/
theorem X_smul_inf_F_smul : p.X • (K) = K := by
  have he : F • p.X • H = p.X • F • H := by
    simpa only [zpow_one] using p.zpow_smul_comm 1 1 H
  have hi : p.X • (K) = p.X • H ⊓ p.X • F • H :=
    map_inf p.X.val (MulAction.injective p.X)
  rw [hi, ← he, hX]

local notation "U" => ofLinearEquiv (LinearEquiv.ofSubmodules (toLinearEquiv p.X) H H hX)
local notation "Y" => ofLinearEquiv
  (LinearEquiv.ofSubmodules (toLinearEquiv p.X) (K) (K) (p.X_smul_inf_F_smul hX))

include hX in
/-- Shifting back from the overlap introduces exactly one factor of `q`. -/
theorem X_shiftBack (x : ↥(K)) :
    (U).val (r x) = (q : R) • r ((Y).val x) := by
  apply Subtype.ext
  change p.X • (r x).val = (q : R) • (r ((Y).val x)).val
  rw [coe_shiftBack, coe_shiftBack]
  simpa only [zpow_neg_one, neg_neg, zpow_one] using! p.X_F_zpow (-1) x.val

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Rˣ} (p : Operators q (End R M)) {H : Submodule R M} (hX : p.X • H = H)

local notation "F" => p.F
local notation "K" => H ⊓ F • H
local notation "l" => Submodule.inclusion (inf_le_left : K ≤ H)
local notation "r" => shiftBack H F
local notation "V" => (fun _ : ℤ ↦ (H : Type _))
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V _root_.id (· + 1) L D
local notation "π" => assembleOrbit H F
local notation "U" => ofLinearEquiv (LinearEquiv.ofSubmodules (toLinearEquiv p.X) H H hX)
local notation "Y" => ofLinearEquiv
  (LinearEquiv.ofSubmodules (toLinearEquiv p.X) (K) (K) (p.X_smul_inf_F_smul hX))

/-- The operator pair obtained by restricting the coordinate to the initial
submodule and its overlap and gluing all copies by the shift. -/
def orbitOperators : Operators q (End R (W)) :=
  q.gluingOperators l r (U) (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX)

theorem orbitOperators_def :
    p.orbitOperators hX =
      q.gluingOperators l r (U) (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX) := (rfl)

local notation "T" => orbitOperators p hX
local notation "ι" => vertex V _root_.id (· + 1) L D

/-- On the glued orbit the shift is translation by one. -/
theorem orbitOperators_F_val : (T).F.val = translate (1 : ℤ) l r 1 :=
  q.gluingOperators_F_val l r (U) (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX)

@[simp] theorem orbitOperators_F_vertex (i : ℤ) (x : H) :
    (T).F.val (ι i x) = ι (i + 1) x :=
  q.gluingOperators_F_vertex l r (U) (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX) i x

@[simp] theorem orbitOperators_X_vertex (i : ℤ) (x : H) :
    (T).X.val (ι i x) = ((q ^ (-i) : Rˣ) : R) • ι i ((U).val x) :=
  q.gluingOperators_X_vertex l r (U) (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX) i x

/-- Evaluating the integer copies in the ambient module is a torus intertwiner. -/
theorem semiconj_assembleOrbit (z) :
    Function.Semiconj (π) ((T).lift z) (p.lift z) := by
  obtain ⟨g, ⟨hg, hf, hx⟩, -⟩ := q.existsUnique_semiconj_gluingOperators l r (U)
    (B := Y) (fun _ ↦ rfl) (p.X_shiftBack hX) p H.subtype (fun _ ↦ rfl)
    (fun x ↦ by
      change x.val = F • (r x).val
      rw [coe_shiftBack, smul_inv_smul])
  rw [← orbitOperators_def] at hf hx
  have he : g = π := eq_assembleOrbit_of_semiconj H F g
    (by rw [← orbitOperators_F_val p hX]; exact hf) hg
  rw [← he]
  exact ((T).semiconj_lift_iff p g).mpr ⟨hx, hf⟩ z

end QPainleve.IntegralTorus.Operators
