/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Combinatorics.Quiver.Reachable
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Multiplicative transport along a system of equations

An edge of weight `u` from `i` to `j` prescribes the equation `x j = u • x i`.
The walk relation records the product of the multipliers encountered along
a path, inverting them whenever an edge is traversed backwards.
-/

public section

namespace QPainleve

/-- A system of homogeneous equations indexed by edges, together with a set
of coordinates required to vanish. Parallel edges and loops are allowed. -/
structure UnitEquations (ι E G : Type*) where
  /-- Index on the right of each equation, multiplied by its weight. -/
  src : E → ι
  /-- Index on the left of each equation. -/
  dst : E → ι
  /-- Multiplier attached to each directed edge. -/
  weight : E → G
  /-- Coordinates on which a zero boundary condition is imposed. -/
  pinned : Set ι

namespace UnitEquations

open Quiver

variable {ι E G : Type*} (D : UnitEquations ι E G)

/-- Vertices of the quiver of equations, keeping the edge data in the type. -/
@[expose] def Vertex (_ : UnitEquations ι E G) := ι

instance : Quiver D.Vertex where
  Hom i j := {e : E // D.src e = i ∧ D.dst e = j}

/-- Weak components of the quiver, including isolated variables. -/
abbrev Component := WeaklyConnectedComponent D.Vertex

/-- Component of an original coordinate. -/
abbrev component (i : ι) : D.Component := WeaklyConnectedComponent.mk (V := D.Vertex) i

/-- An edge traversed in reverse contributes its inverse multiplier. -/
def stepWeight [Inv G] {i j : Symmetrify D.Vertex} : (i ⟶ j) → G
  | .inl e => D.weight e.val
  | .inr e => (D.weight e.val)⁻¹

@[simp] theorem stepWeight_inl [Inv G] {i j : D.Vertex} (e : i ⟶ j) :
    D.stepWeight (i := i) (j := j) (.inl e) = D.weight e.val := by rfl

@[simp] theorem stepWeight_inr [Inv G] {i j : D.Vertex} (e : j ⟶ i) :
    D.stepWeight (i := i) (j := j) (.inr e) = (D.weight e.val)⁻¹ := by rfl

@[simp↓] theorem stepWeight_reverse [InvolutiveInv G] {D : UnitEquations ι E G}
    {i j : Symmetrify D.Vertex} (e : i ⟶ j) :
    D.stepWeight (reverse e) = (D.stepWeight e)⁻¹ := by
  cases e with
  | inl => rfl
  | inr => exact (inv_inv _).symm

section

variable [Group G]

/-- The multiplier of a zigzag path from i to j. -/
def Walk (i j : ι) (u : G) : Prop :=
  ∃ p : Path (V := Symmetrify D.Vertex) i j, p.weight D.stepWeight = u

variable {D} {i j k : ι} {u v : G}

theorem walk_iff : D.Walk i j u ↔
    ∃ p : Path (V := Symmetrify D.Vertex) i j, p.weight D.stepWeight = u := by rfl

theorem Walk.edge (e : E) : D.Walk (D.src e) (D.dst e) (D.weight e) := by
  let a : Quiver.Hom (V := Symmetrify D.Vertex) (D.src e) (D.dst e) := .inl ⟨e, rfl, rfl⟩
  exact ⟨a.toPath, Path.weight_toPath D.stepWeight a⟩

@[simp] theorem Walk.refl (i : ι) : D.Walk i i 1 := ⟨Path.nil, Path.weight_nil D.stepWeight _⟩

@[simp] theorem weight_reverse {i j : Symmetrify D.Vertex} (p : Path i j) :
    p.reverse.weight D.stepWeight = (p.weight D.stepWeight)⁻¹ := by
  induction p with
  | nil => simp [Path.reverse]
  | cons p e ih =>
    simp only [Path.weight_cons, stepWeight_reverse, Path.reverse, Path.weight_comp,
      Path.weight_toPath, ih, mul_inv_rev]

theorem Walk.symm (h : D.Walk i j u) : D.Walk j i u⁻¹ := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p.reverse, weight_reverse p⟩

theorem component_eq_iff : D.component i = D.component j ↔ ∃ u, D.Walk i j u := by
  exact (WeaklyConnectedComponent.eq _ _).trans
    ⟨fun ⟨p⟩ ↦ ⟨_, p, rfl⟩, fun ⟨_, p, _⟩ ↦ ⟨p⟩⟩

omit [Group G] in
@[simp] theorem component_out (c : D.Component) : D.component c.out = c := Quotient.out_eq c

instance {ι E G : Type*} [Finite ι] (D : UnitEquations ι E G) : Finite D.Component :=
  Finite.of_surjective D.component (WeaklyConnectedComponent.mk_surjective (V := D.Vertex))

theorem Walk.component_eq (h : D.Walk i j u) : D.component i = D.component j :=
  component_eq_iff.mpr ⟨u, h⟩

/-- A component is free if no coordinate is pinned and every closed walk
has identity multiplier. It suffices to test loops at one representative. -/
def IsFree (D : UnitEquations ι E G) (c : D.Component) : Prop :=
  (∀ i, D.component i = c → i ∉ D.pinned) ∧ ∀ u, D.Walk c.out c.out u → u = 1

theorem isFree_iff {c : D.Component} : D.IsFree c ↔
    (∀ i, D.component i = c → i ∉ D.pinned) ∧ ∀ u, D.Walk c.out c.out u → u = 1 := by rfl

/-- The free components index the independent values of a solution. -/
abbrev FreeComponent (D : UnitEquations ι E G) := {c : D.Component // D.IsFree c}

end

variable [CommGroup G] {D} {i j k : ι} {u v : G}

theorem Walk.trans (h : D.Walk i j u) (h' : D.Walk j k v) : D.Walk i k (v * u) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact ⟨p.comp q, (Path.weight_comp D.stepWeight p q).trans (mul_comm _ _)⟩

/-- In a commutative group moving the basepoint does not alter the loop weight. -/
theorem Walk.move_loop (h : D.Walk i i u) (he : D.component i = D.component j) :
    D.Walk j j u := by
  obtain ⟨v, hv⟩ := component_eq_iff.mp he
  simpa [mul_left_comm] using (hv.symm.trans h).trans hv

/-- Test freeness at any vertex of the component. -/
theorem isFree_iff_of_component_eq {c : D.Component} (hi : D.component i = c) :
    D.IsFree c ↔ (∀ j, D.component j = c → j ∉ D.pinned) ∧ ∀ u, D.Walk i i u → u = 1 := by
  have he := hi.trans (component_out c).symm
  exact and_congr_right fun _ ↦ ⟨fun h u hu ↦ h u (hu.move_loop he),
    fun h u hu ↦ h u (hu.move_loop he.symm)⟩

/-- Transport between arbitrary vertices is independent of the chosen path
on a free component. -/
theorem IsFree.weight_eq (hc : D.IsFree (D.component i))
    (hu : D.Walk i j u) (hv : D.Walk i j v) : u = v :=
  (inv_mul_eq_one.mp (((isFree_iff_of_component_eq rfl).mp hc).2 _ (hu.trans hv.symm))).symm

/-- Edge equations on one component propagate along all walks in that component. -/
theorem Walk.transport {A : Type*} [MulAction G A] (h : D.Walk i j u)
    {c : D.Component} (hi : D.component i = c) (a : ι → A)
    (ha : ∀ e, D.component (D.src e) = c → a (D.dst e) = D.weight e • a (D.src e)) :
    a j = u • a i := by
  obtain ⟨p, rfl⟩ := h
  suffices ∀ {l : Symmetrify D.Vertex} (q : Path (V := Symmetrify D.Vertex) i l),
      a l = q.weight D.stepWeight • a i from this p
  intro l q
  induction q with
  | nil => erw [Path.weight_nil, one_smul]
  | @cons l r q e ih =>
    have hl := (WeaklyConnectedComponent.eq (V := D.Vertex) i l).mpr ⟨q⟩
    have hc : D.component l = c := hl.symm.trans hi
    erw [Path.weight_cons, mul_comm, mul_smul, ← ih]
    rcases e with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
    · have hh := ha e (h₁.symm ▸ hc)
      erw [h₁, h₂] at hh
      exact hh
    · have he : D.component (D.src e) = c :=
        (Walk.edge (D := D) e).component_eq.trans (h₂.symm ▸ hc)
      have hh := ha e he
      erw [h₁, h₂] at hh
      exact (inv_smul_eq_iff.mpr hh).symm

/-- A group-valued potential on an unpinned component detects trivial monodromy.
It is enough to check the edge equations on that component. -/
theorem isFree_of_potential {c : D.Component} (hp : ∀ i, D.component i = c → i ∉ D.pinned)
    (a : ι → G) (ha : ∀ e, D.component (D.src e) = c →
      a (D.dst e) = D.weight e * a (D.src e)) : D.IsFree c := by
  refine isFree_iff.mpr ⟨hp, fun u hu ↦ ?_⟩
  have he : a c.out = u * a c.out := hu.transport (component_out c) a ha
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

end UnitEquations
end QPainleve
