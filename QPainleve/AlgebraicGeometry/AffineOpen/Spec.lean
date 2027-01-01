/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion
import TauCeti.RingTheory.Flat.FaithfullyFlat.FiniteCover

/-! # Flat algebras of finite presentation from an affine open cover -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace IsAffineOpen

variable {R : Type u} [CommRing R] {U : (Spec (.of R)).Opens} (hu : IsAffineOpen U)

/-- Flatness of the coordinate algebra of one affine open, without choosing a cover. -/
theorem flat_fromSpec :
    letI := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Module.Flat R Γ(Spec (.of R), U) := by
  let φ := (Spec.preimage hu.fromSpec).hom
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
    dsimp only [φ]
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    infer_instance
  exact φ.flat_of_isOpenImmersion

/-- An affine open has a finitely presented coordinate algebra over the base ring. -/
theorem finitePresentation_fromSpec :
    letI := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Algebra.FinitePresentation R Γ(Spec (.of R), U) := by
  change (Spec.preimage hu.fromSpec).hom.FinitePresentation
  rw [← LocallyOfFinitePresentation.SpecMap_iff, Spec.map_preimage]
  infer_instance

/-- Contraction along the coordinate ring map has image the given open. -/
theorem range_comap_fromSpec :
    Set.range (PrimeSpectrum.comap (Spec.preimage hu.fromSpec).hom) =
      (U : Set (Spec (.of R))) := by
  change Set.range (Spec.map (Spec.preimage hu.fromSpec)) = _
  rw [Spec.map_preimage, hu.range_fromSpec]

end IsAffineOpen

/-- The coordinate algebras of an affine open cover are flat and finitely
presented over the base, and their spectra jointly cover the base. -/
theorem flat_finitePresentation_forall_exists_mem_range {R : Type u} {ι : Type*} [CommRing R]
    {U : ι → (Spec (.of R)).Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i) :
    let A (i : ι) : Type u := Γ(Spec (.of R), U i)
    let (i : ι) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
    (∀ i, Module.Flat R (A i)) ∧ (∀ i, Algebra.FinitePresentation R (A i)) ∧
      ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))) := by
  refine ⟨fun i ↦ (hu i).flat_fromSpec, fun i ↦ (hu i).finitePresentation_fromSpec, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hc x
  refine ⟨i, ?_⟩
  change x ∈ Set.range (PrimeSpectrum.comap (Spec.preimage (hu i).fromSpec).hom)
  rwa [(hu i).range_comap_fromSpec]

/-- Finitely many members of an affine open cover suffice for faithfully
flat descent. The product is taken over their coordinate algebras. -/
theorem exists_finset_faithfullyFlat_pi_of_isAffineOpen {R : Type u} {ι : Type*} [CommRing R]
    {U : ι → (Spec (.of R)).Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i) :
    let A (i : ι) : Type u := Γ(Spec (.of R), U i)
    let (i : ι) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
    ∃ t : Finset ι, Module.FaithfullyFlat R (∀ i : t, A i) := by
  intro A _
  obtain ⟨hflat, hfp, h⟩ := flat_finitePresentation_forall_exists_mem_range hu hc
  have (i : ι) : Module.Flat R (A i) := hflat i
  have (i : ι) : Algebra.FinitePresentation R (A i) := hfp i
  exact Module.FaithfullyFlat.exists_finset_pi A h

open scoped TensorProduct in
/-- Any conclusion that descends along finite faithfully flat products of
coordinate algebras holds once a witness exists on affine neighbourhoods of
every point and is unique after flat extensions of each neighbourhood. -/
theorem of_isAffineOpen_witness {R : Type u} [CommRing R]
    {C : ∀ (T : Type u) [CommRing T] [Algebra R T], Type*}
    {P : ∀ (T : Type u) [CommRing T] [Algebra R T], C T → Prop} {Q : Prop}
    (glue : ∀ {ι : Type u} [Finite ι] (A : ι → Type u)
      [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)],
      (∀ i, ∃ a : C (A i), P (A i) a) →
      (∀ i j (a b : C (A i ⊗[R] A j)), P (A i ⊗[R] A j) a → P (A i ⊗[R] A j) b → a = b) → Q)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : C A, P A c) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : C T), P T a → P T b → a = b) :
    Q := by
  choose U hx hu hU using hl
  let A (i : Spec (.of R)) : Type u := Γ(Spec (.of R), U i)
  let (i : Spec (.of R)) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  have (i : Spec (.of R)) : Module.Flat R (A i) := (hu i).flat_fromSpec
  obtain ⟨t, ht⟩ := exists_finset_faithfullyFlat_pi_of_isAffineOpen hu (fun x ↦ ⟨x, hx x⟩)
  exact glue (fun i : t ↦ A i) (fun i ↦ (hU i.val).1)
    (fun i j ↦ (hU i.val).2 (A i ⊗[R] A j))

end AlgebraicGeometry
