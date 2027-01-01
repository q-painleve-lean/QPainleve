/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.Pi.Map

/-! # Scalar extension on summands and products -/

public section

open LinearMap

namespace IsBaseChange

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

section

variable {M N A B : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [Module S B] [IsScalarTower R S B]
    {f : M →ₗ[R] N} {g : A →ₗ[R] B}

/-- Scalar extension passes to a retract of a comparison map.
Both the inclusions and the retractions must respect the comparison. -/
theorem of_retract (hf : IsBaseChange S f)
    {i : A →ₗ[R] M} {p : M →ₗ[R] A} {j : B →ₗ[S] N} {q : N →ₗ[S] B}
    (hpi : Function.LeftInverse p i) (hqj : Function.LeftInverse q j)
    (hi : ∀ a, f (i a) = j (g a)) (hp : ∀ x, q (f x) = g (p x)) :
    IsBaseChange S g := by
  apply of_lift_unique
  intro Q _ _ _ _ u
  let v := hf.lift (u.comp p)
  refine ⟨v.comp j, ?_, ?_⟩
  · ext a
    simp only [restrictScalars_apply, comp_apply, ← hi, v, lift_eq, hpi a]
  · intro w hw
    have he : w.comp q = v := hf.algHom_ext _ _ fun x ↦ by
      rw [comp_apply, hp]
      exact (LinearMap.congr_fun hw (p x)).trans (hf.lift_eq (u.comp p) x).symm
    rw [← he]
    ext b
    simp only [comp_apply, hqj b]

/-- Restricting a base change to the images of compatible projections
exhibits scalar extension on the two summands. -/
theorem of_isProj (hf : IsBaseChange S f) {P : Submodule R M} {Q : Submodule S N}
    {p : M →ₗ[R] M} {q : N →ₗ[S] N} (hp : IsProj P p) (hq : IsProj Q q)
    (h : Function.Semiconj f p q) {u : P →ₗ[R] Q} (hu : ∀ a, (u a : N) = f a) :
    IsBaseChange S u := by
  refine hf.of_retract (i := P.subtype) (p := p.codRestrict P hp.map_mem)
    (j := Q.subtype) (q := q.codRestrict Q hq.map_mem)
    (fun x ↦ Subtype.ext (hp.map_id x x.property))
    (fun y ↦ Subtype.ext (hq.map_id y y.property)) (fun a ↦ (hu a).symm) ?_
  intro x
  exact Subtype.ext ((h x).symm.trans (hu ⟨p x, hp.map_mem x⟩).symm)

/-- The restriction to compatible summands exists uniquely, and is a
base change. Its underlying function is determined by the ambient one. -/
theorem existsUnique_of_isProj (hf : IsBaseChange S f) {P : Submodule R M} {Q : Submodule S N}
    {p : M →ₗ[R] M} {q : N →ₗ[S] N} (hp : IsProj P p) (hq : IsProj Q q)
    (h : Function.Semiconj f p q) :
    ∃! u : P →ₗ[R] Q, IsBaseChange S u ∧ ∀ x, (u x : N) = f x := by
  let u := ((q.codRestrict Q hq.map_mem).restrictScalars R).comp (f.comp P.subtype)
  have hu (x : P) : (u x : N) = f x := (h x).symm.trans (congrArg f (hp.map_id x x.property))
  exact ⟨u, ⟨hf.of_isProj hp hq h hu, hu⟩,
    fun _ hg ↦ LinearMap.ext fun x ↦ Subtype.ext ((hg.2 x).trans (hu x).symm)⟩

end

variable {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [∀ i, Module S (N i)]
    [∀ i, IsScalarTower R S (N i)]

/-- If a diagonal comparison exhibits scalar extension, then so does
each component, even for an infinite product. -/
theorem of_piMap {g : ∀ i, M i →ₗ[R] N i} (h : IsBaseChange S (LinearMap.piMap g))
    (i : ι) : IsBaseChange S (g i) := by
  classical
  exact h.of_retract (i := single R M i) (j := single S N i) (p := proj i) (q := proj i)
    (fun _ ↦ Pi.single_eq_same ..) (fun _ ↦ Pi.single_eq_same ..)
    (LinearMap.congr_fun (piMap_comp_single g i)) (fun _ ↦ rfl)

/-- A componentwise map on a finite product exhibits scalar extension
exactly when each component does. -/
theorem piMap_iff [Finite ι] (g : ∀ i, M i →ₗ[R] N i) :
    IsBaseChange S (LinearMap.piMap g) ↔ ∀ i, IsBaseChange S (g i) :=
  ⟨of_piMap, IsBaseChange.pi g⟩

end IsBaseChange
