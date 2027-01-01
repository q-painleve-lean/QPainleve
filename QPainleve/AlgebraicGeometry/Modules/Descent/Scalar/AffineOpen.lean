/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.Basic
import QPainleve.AlgebraicGeometry.AffineOpen.Spec

/-! # Gluing scalar multiples from affine neighbourhoods of the base -/

public noncomputable section

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    (Y : ∀ (T : Type u) [CommRing T] [Algebra R T], Scheme.{u})
    [∀ (T : Type u) [CommRing T] [Algebra R T], (Y T).Over (Spec (.of T))]
    (p : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ X)
    (hp : ∀ (T : Type u) [CommRing T] [Algebra R T],
      IsPullback (p T) (Y T ↘ Spec (.of T)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))))

private theorem existsUnique_smul_of_affineOpen_cover
    (C : ∀ (T : Type u) [CommRing T], Type u)
    (val : ∀ (T : Type u) [CommRing T], C T → T)
    (glue : ∀ {ι : Type u} [Finite ι] (A : ι → Type u)
      [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)],
      (∀ i, ∃ a : C (A i), val _ a • (pullback (p (A i))).map f = (pullback (p (A i))).map g) →
      (∀ i j (a b : C (A i ⊗[R] A j)),
        val _ a • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g →
        val _ b • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g →
        a = b) → ∃! c : C R, val R c • f = g)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : C A, val A c • (pullback (p A)).map f = (pullback (p A)).map g) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : C T),
        val T a • (pullback (p T)).map f = (pullback (p T)).map g →
        val T b • (pullback (p T)).map f = (pullback (p T)).map g → a = b) :
    ∃! c : C R, val R c • f = g := by
  choose U hx hu hU using hl
  let A (i : Spec (.of R)) : Type u := Γ(Spec (.of R), U i)
  let (i : Spec (.of R)) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  have (i : Spec (.of R)) : Module.Flat R (A i) := (hu i).flat_fromSpec
  obtain ⟨t, ht⟩ := exists_finset_faithfullyFlat_pi_of_isAffineOpen hu (fun x ↦ ⟨x, hx x⟩)
  exact glue (fun i : t ↦ A i) (fun i ↦ (hU i.val).1)
    (fun i j ↦ (hU i.val).2 (A i ⊗[R] A j))

include hp

/-- A scalar relating two morphisms descends if it exists on affine neighbourhoods
and is unique after flat extensions of their coordinate algebras. -/
theorem existsUnique_smul_eq_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : A, c • (pullback (p A)).map f = (pullback (p A)).map g) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : T),
        a • (pullback (p T)).map f = (pullback (p T)).map g →
        b • (pullback (p T)).map f = (pullback (p T)).map g → a = b) :
    ∃! c : R, c • f = g := by
  exact existsUnique_smul_of_affineOpen_cover (f := f) (g := g) Y p
    (fun A _ ↦ A) (fun _ _ ↦ id) (fun A ↦ existsUnique_smul_eq_of_faithfullyFlat_pi Y p hp A) hl

/-- A unit relating two morphisms descends if it exists on affine neighbourhoods
and is unique after flat extensions of their coordinate algebras. -/
theorem existsUnique_units_smul_eq_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : Aˣ, (c : A) • (pullback (p A)).map f = (pullback (p A)).map g) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : Tˣ),
        (a : T) • (pullback (p T)).map f = (pullback (p T)).map g →
        (b : T) • (pullback (p T)).map f = (pullback (p T)).map g → a = b) :
    ∃! c : Rˣ, (c : R) • f = g := by
  exact existsUnique_smul_of_affineOpen_cover (f := f) (g := g) Y p
    (fun A _ ↦ Aˣ) (fun _ _ ↦ Units.val)
    (fun A ↦ existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp A) hl

end AlgebraicGeometry.Scheme.Modules
