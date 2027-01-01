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
  choose U hx hu hU using hl
  let A (i : Spec (.of R)) : Type u := Γ(Spec (.of R), U i)
  let (i : Spec (.of R)) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  have (i : Spec (.of R)) : Module.Flat R (A i) := (hu i).flat_fromSpec
  obtain ⟨t, ht⟩ := exists_finset_faithfullyFlat_pi_of_isAffineOpen hu (fun x ↦ ⟨x, hx x⟩)
  refine existsUnique_smul_eq_of_faithfullyFlat_pi Y p hp (fun i : t ↦ A i)
    (fun i ↦ (hU i.val).1) fun i j ↦ ?_
  exact (hU i.val).2 (A i ⊗[R] A j)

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
  choose U hx hu hU using hl
  let A (i : Spec (.of R)) : Type u := Γ(Spec (.of R), U i)
  let (i : Spec (.of R)) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  have (i : Spec (.of R)) : Module.Flat R (A i) := (hu i).flat_fromSpec
  obtain ⟨t, ht⟩ := exists_finset_faithfullyFlat_pi_of_isAffineOpen hu (fun x ↦ ⟨x, hx x⟩)
  refine existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp (fun i : t ↦ A i)
    (fun i ↦ (hU i.val).1) fun i j ↦ ?_
  exact (hU i.val).2 (A i ⊗[R] A j)

end AlgebraicGeometry.Scheme.Modules
