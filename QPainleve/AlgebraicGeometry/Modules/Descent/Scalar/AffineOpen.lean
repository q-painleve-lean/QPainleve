/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.Basic
import QPainleve.AlgebraicGeometry.AffineOpen.Spec
import TauCeti.RingTheory.Flat.FaithfullyFlat.FiniteCover

/-! # Gluing unit multiples from affine neighbourhoods of the base -/

public noncomputable section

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

/-- A unit relating two morphisms exists uniquely if it does so on
all test algebras over some affine neighbourhood of every base point. -/
theorem existsUnique_units_smul_eq_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T],
      ∃! c : Tˣ, (c : T) • (pullback (p T)).map f = (pullback (p T)).map g) :
    ∃! c : Rˣ, (c : R) • f = g := by
  choose U hx hu hU using hl
  let A (i : PrimeSpectrum R) : Type u := Γ(Spec (.of R), U i)
  let α (i : PrimeSpectrum R) := Spec.preimage (hu i).fromSpec
  let (i : PrimeSpectrum R) : Algebra R (A i) := (α i).hom.toAlgebra
  have (i : PrimeSpectrum R) : Module.Flat R (A i) :=
    ((hu i).flat_finitePresentation_mem_range (hx i)).1
  have (i : PrimeSpectrum R) : Algebra.FinitePresentation R (A i) :=
    ((hu i).flat_finitePresentation_mem_range (hx i)).2.1
  have hx' (x : PrimeSpectrum R) : x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A x))) :=
    ((hu x).flat_finitePresentation_mem_range (hx x)).2.2
  obtain ⟨t, ht⟩ := Module.FaithfullyFlat.exists_finset_pi A fun x ↦ ⟨x, hx' x⟩
  refine existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp (fun i : t ↦ A i)
    (fun i ↦ (hU i.val (A i)).exists) fun i T _ _ φ ↦ ?_
  let : Algebra (A i) T := φ.toRingHom.toAlgebra
  have : IsScalarTower R (A i) T := IsScalarTower.of_algHom φ
  exact fun _ _ ↦ (hU i.val T).unique

end AlgebraicGeometry.Scheme.Modules
