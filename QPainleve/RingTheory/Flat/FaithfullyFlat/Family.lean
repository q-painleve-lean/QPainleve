/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.Ideal.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Ideals over a finite flat covering family

Two distinct facts enter gluing. A compatible family of ideals is recovered
from the intersection of its contractions, even over a family that misses
points. Joint faithful flatness detects vanishing after arbitrary base change.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

variable {ι : Type*} [Finite ι] {R : Type*} [CommRing R]

namespace Ideal

/-- At each flat member, one inclusion on each overlap suffices to recover the
given ideal from the intersection of all the contractions. -/
theorem map_iInf_comap_eq_of_map_includeLeft_le {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] (J : ∀ i, Ideal (A i))
    [∀ i, (J i).IsTwoSided]
    (i : ι) [Module.Flat R (A i)]
    (h : ∀ j, (J i).map (includeLeftRingHom (R := R) (B := A j)) ≤
      (J j).map includeRightRingHom) :
    (⨅ j, (J j).comap (algebraMap R (A j))).map (algebraMap R (A i)) = J i := by
  refine le_antisymm ((Ideal.map_mono (iInf_le _ i)).trans Ideal.map_comap_le) ?_
  rw [Module.Flat.map_algebraMap_iInf]
  refine le_iInf fun j ↦ ?_
  rw [Ideal.map_comap_algebraMap_eq_of_flat, ← Ideal.map_le_iff_le_comap]
  exact h j

end Ideal

namespace Module.FaithfullyFlat

/-- A module element is determined by its images in all the extensions of scalars
when the product algebra is faithfully flat. -/
theorem pi_tmul_one_injective
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [FaithfullyFlat R (∀ i, A i)] (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective (fun x : M ↦ fun i ↦ x ⊗ₜ[R] (1 : A i)) := by
  classical
  let := Fintype.ofFinite ι
  intro x y h
  apply tensorProduct_mk_injective (A := R) (B := ∀ i, A i) M
  apply (TensorProduct.comm R _ _).injective
  apply (TensorProduct.piRight R R M A).injective
  exact h

end Module.FaithfullyFlat

namespace Ideal

/-- Finite generation can be tested after extension to every member
of a finite family with faithfully flat product. -/
theorem fg_iff_forall_map_of_faithfullyFlat_pi
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [Module.FaithfullyFlat R (∀ i, A i)] (I : Ideal R) :
    I.FG ↔ ∀ i, (I.map (algebraMap R (A i))).FG := by
  refine ⟨fun h i ↦ Ideal.FG.map h _, fun h ↦ ?_⟩
  have (i : ι) : Module.Flat R (A i) := Module.Flat.of_pi (M := A) i
  change Submodule.FG I
  rw [← Module.Finite.iff_fg]
  apply Module.Finite.of_finite_tensorProduct_of_faithfullyFlat_pi (B := A)
  intro i
  rw [Module.Finite.equiv_iff
    (LinearEquiv.ofBijective _ (Ideal.liftBaseChange_idealMap_bijective (A i) I)),
    Module.Finite.iff_fg]
  exact h i

/-- Testing the equations of an ideal in a test algebra can be done after
base change to the members of a finite faithfully flat family. -/
theorem le_ker_algebraMap_iff_forall_tensorProduct (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (I : Ideal R) (T : Type*) [CommRing T] [Algebra R T] :
    I ≤ RingHom.ker (algebraMap R T) ↔
      ∀ i, I ≤ RingHom.ker (algebraMap R (T ⊗[R] A i)) := by
  constructor
  · intro h i x hx
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R T, RingHom.mem_ker.mp (h hx), map_zero]
  · intro h x hx
    apply (Module.FaithfullyFlat.pi_tmul_one_injective (R := R) A T)
    funext i
    simp only [TensorProduct.zero_tmul]
    exact h i hx

end Ideal
