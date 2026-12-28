/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Basic

/-!
# Scalar extension with specified target parameters

The period and the centre coordinates may be given by equalities. This
keeps the ambient module definitionally a tensor product even when the
coefficient homomorphism has been factored through another ring.
-/

public noncomputable section

open Module TauCeti Multiplicative TensorProduct
open TwistedMonoidAlgebra (of)
open CategoryTheory QPainleve.IntegralTorus

universe w u

namespace QPainleve.ToricQConnection.FilteredModule

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
    {ι R : Type*} [Fintype ι] [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
    {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
    {S : Type w} [CommRing S] [Algebra R S]

variable {p : Sˣ} {s : ι → Sˣ}
    (hp : Units.map (algebraMap R S : R →* S) q = p)
    (hs : Units.map (algebraMap R S : R →* S) ∘ t = s)

/-- Extend scalars, specifying the target period and centres by equality.
Only the representation depends on the equality of periods. -/
@[expose, implicit_reducible]
def baseChangeTo : FilteredModule.{w, u} o hN v d q t ⥤
    FilteredModule.{w, max w u} o hN v d p s where
  obj X := {
    carrier := ((baseChange S).obj X).carrier
    action := hp ▸ ((baseChange S).obj X).action
    step := ((baseChange S).obj X).step
    filtration := by
      subst p s
      exact ((baseChange S).obj X).filtration }
  map {X Y} f := {
    equiv := ((baseChange S).map f).equiv
    intertwine := by
      subst p
      exact ((baseChange S).map f).intertwine
    map_step := ((baseChange S).map f).map_step }
  map_id X := by
    subst p s
    exact (baseChange S).map_id X
  map_comp f g := by
    subst p s
    exact (baseChange S).map_comp f g

/-- For the literal image parameters this is the original extension functor. -/
@[simp] theorem baseChangeTo_rfl (S : Type w) [CommRing S] [Algebra R S] :
    baseChangeTo.{w, u} (o := o) (hN := hN) (v := v) (d := d) (q := q) (t := t)
        (S := S) rfl rfl = baseChange S := by
  rfl

variable (X : FilteredModule.{w, u} o hN v d q t)

@[simp] theorem baseChangeTo_carrier :
    ((baseChangeTo hp hs).obj X).carrier = ModuleCat.of S (S ⊗[R] X.carrier) := (rfl)

@[simp] theorem baseChangeTo_action_of (m : Multiplicative (Dual ℤ N)) :
    ((baseChangeTo hp hs).obj X).action (of m) = (X.action (of m)).baseChange S := by
  subst p s
  exact baseChangeAction_of X.action S m

@[simp] theorem baseChangeTo_normalized (i : ι) :
    ((baseChangeTo hp hs).obj X).normalized i = (X.normalized i).baseChange S := by
  subst p s
  exact baseChange_normalized S X i

@[simp] theorem baseChangeTo_step (i : ι) (n : ℤ) :
    ((baseChangeTo hp hs).obj X).step i n = (X.step i n).baseChange S := (rfl)

variable {X} {Y : FilteredModule.{w, u} o hN v d q t}

@[simp] theorem baseChangeTo_map_equiv (f : X ⟶ Y) :
    ((baseChangeTo hp hs).map f).equiv = LinearEquiv.baseChange R S _ _ f.equiv := (rfl)

end QPainleve.ToricQConnection.FilteredModule
