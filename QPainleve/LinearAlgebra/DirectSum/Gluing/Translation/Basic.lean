/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic
import TauCeti.Algebra.Group.Action.Pow

/-!
# Translations of a gluing with constant vertex and edge modules

The same span of modules is repeated along an additive group. Translation
commutes with the incidence maps, so the shifts act on the quotient.
-/

public noncomputable section

open Multiplicative

namespace QPainleve.DirectSum.Gluing

variable {R G H K : Type*} [Ring R] [DecidableEq G]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    (d : G) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : G ↦ H)
local notation "L" => (fun _ : G ↦ l)
local notation "D" => (fun _ : G ↦ r)
local notation "W" => Gluing V id (· + d) L D
local notation "ι" => vertex V id (· + d) L D

section Monoid

variable [AddMonoid G]

/-- Translate each summand by `a` and descend to the quotient. -/
def translate (a : G) : Module.End R (W) :=
  lift V id (· + d) L D (fun i ↦ ι (a + i)) (by
    intro i x
    rw [← add_assoc]
    exact vertex_left_eq_vertex_right V id (· + d) L D (a + i) x)

@[simp] theorem translate_vertex (a i : G) (x : H) :
    translate d l r a (ι i x) = ι (a + i) x := by
  rw [translate, lift_vertex]

@[simp] theorem translate_zero : translate d l r 0 = 1 := by
  apply hom_ext
  intro i x
  rw [translate_vertex, zero_add]
  rfl

theorem translate_add (a b : G) :
    translate d l r (a + b) = translate d l r a * translate d l r b := by
  apply hom_ext
  intro i x
  rw [mul_apply_eq_comp, translate_vertex, translate_vertex, translate_vertex, add_assoc]

variable {M : Type*} [AddCommGroup M] [Module R M]
    (T : Multiplicative G →* Module.End R M)
    (f : H →ₗ[R] M) (hf : ∀ x, f (l x) = T (ofAdd d) (f (r x)))

/-- Extend a map on the zero summand using the target action. -/
def liftEquivariant : W →ₗ[R] M :=
  lift V id (· + d) L D (fun i ↦ (T (ofAdd i)).comp f) (by
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, id_eq, hf, ofAdd_add, map_mul,
      mul_apply_eq_comp])

@[simp] theorem liftEquivariant_vertex (i : G) (x : H) :
    liftEquivariant d l r T f hf (ι i x) = T (ofAdd i) (f x) := by
  rw [liftEquivariant, lift_vertex, LinearMap.comp_apply]

@[simp] theorem liftEquivariant_translate (i : G) (z : W) :
    liftEquivariant d l r T f hf (translate d l r i z) =
      T (ofAdd i) (liftEquivariant d l r T f hf z) := by
  suffices (liftEquivariant d l r T f hf).comp (translate d l r i) =
      (T (ofAdd i)).comp (liftEquivariant d l r T f hf) from DFunLike.congr_fun this z
  apply hom_ext
  intro j x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, translate_vertex, liftEquivariant_vertex,
    liftEquivariant_vertex, ofAdd_add, map_mul, mul_apply_eq_comp]

/-- An equivariant map agreeing with `f` at vertex zero is its equivariant lift. -/
theorem liftEquivariant_unique (g : W →ₗ[R] M)
    (hg : ∀ i z, g (translate d l r i z) = T (ofAdd i) (g z))
    (h₀ : ∀ x, g (ι 0 x) = f x) :
    g = liftEquivariant d l r T f hf := by
  apply hom_ext
  intro i x
  rw [liftEquivariant_vertex]
  simpa only [translate_vertex, add_zero, h₀] using hg i (ι 0 x)

end Monoid

section Group

variable [AddGroup G]

/-- Translations form a representation of the additive index group on the gluing. -/
def translation : Multiplicative G →* (Module.End R (W))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun a ↦ translate d l r a.toAdd
      map_one' := translate_zero d l r
      map_mul' := fun a b ↦ translate_add d l r a.toAdd b.toAdd }

@[simp] theorem translation_apply (a : Multiplicative G) :
    (translation d l r a).val = translate d l r a.toAdd := by rfl

/-- A power of a translation acts by the corresponding multiple of its step. -/
@[simp] theorem translation_zpow_vertex (a : G) (n : ℤ) (i : G) (x : H) :
    (translation d l r (ofAdd a) ^ n).val (ι i x) = ι (n • a + i) x := by
  rw [← map_zpow, translation_apply, toAdd_zpow, toAdd_ofAdd, translate_vertex]

/-- A map intertwining a single translation transports every vertex along
its entire orbit. Linearity of the map is not needed. -/
theorem apply_vertex_of_semiconj_translate {M A : Type*} [Group A] [MulAction A M]
    {g : W → M} (a : G) (t : A) (h : Function.Semiconj g (translate d l r a) (t • ·))
    (j : ℤ) (i : G) (x : H) :
    g (ι (j • a + i) x) = t ^ j • g (ι i x) := by
  have he : g ((translation d l r (ofAdd a) ^ j).val (ι i x)) = t ^ j • g (ι i x) :=
    TauCeti.apply_zpow_smul (a := translation d l r (ofAdd a)) (b := t) (f := g)
      (by
        intro z
        change g ((translation d l r (ofAdd a)).val z) = _
        rw [translation_apply, toAdd_ofAdd]
        exact h z) j _
  rwa [translation_zpow_vertex] at he

end Group

/-- Over the integers, intertwining translation by one suffices to determine
the equivariant lift from its restriction to vertex zero. -/
theorem eq_liftEquivariant_of_semiconj (step : ℤ) (l r : K →ₗ[R] H)
    {M : Type*} [AddCommGroup M] [Module R M] (F : (Module.End R M)ˣ)
    (f : H →ₗ[R] M) (hf : ∀ x, f (l x) = (F ^ step).val (f (r x)))
    (g : Gluing (fun _ : ℤ ↦ H) id (· + step) (fun _ ↦ l) (fun _ ↦ r) →ₗ[R] M)
    (hg : Function.Semiconj g (translate step l r 1) F.val)
    (h₀ : ∀ x, g (vertex (fun _ : ℤ ↦ H) id (· + step) (fun _ ↦ l) (fun _ ↦ r) 0 x) = f x) :
    g = liftEquivariant step l r ((Units.coeHom (Module.End R M)).comp (zpowersHom _ F)) f hf := by
  refine liftEquivariant_unique _ _ _ _ _ _ g ?_ h₀
  intro i z
  have e : g ((translation step l r (ofAdd 1) ^ i).val z) = (F ^ i).val (g z) :=
    TauCeti.apply_zpow_smul (a := translation step l r (ofAdd 1)) (b := F) (f := g) hg i z
  rwa [← map_zpow, translation_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one,
    Int.cast_id] at e

end QPainleve.DirectSum.Gluing
