/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Flat.Pi

/-!
# Scalar extension of a surjective cut of primitive rays

The principal parts of each ray are flat by translation of its initial
grade. This keeps both the reference intersection and the initial grades
finite projective on recomputing them after any change of coefficients.
-/

public section

open Module Submodule TauCeti

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (S : Type*) [CommRing S] [Algebra R S]

attribute [local instance] Submodule.extendedGroup

include ha hex he hu in
/-- Surjectivity and finite projectivity of the reference kernel survive
arbitrary scalar extension. Only flatness of the initial grades is needed. -/
theorem surjective_finite_projective_filtrationDiagonal_baseChange [Finite ι]
    (hp : ∀ i, Module.Flat R ((P i 0).Subquotient (P i 1)))
    (hs : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)] :
    let Q i j := (P i j).baseChange S
    Function.Surjective (filtrationDiagonal Q d) ∧
      Module.Finite S (intersectionStep Q d) ∧ Projective S (intersectionStep Q d) := by
  intro Q
  have ht i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  have (i : ι) : Module.Flat R (M ⧸ P i (d i)) :=
    flat_quotient_of_lattice_shifts (ha i) (hex i) (ht i) (hu i)
  rw [filtrationDiagonal_def] at hs ⊢
  let L := fun i ↦ P i (d i)
  have hi := (isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S
  let e := iInfEquivOfEq S (baseChange_iInf_of_surjective_pi_mkQ S L hs) hi
  have : Module.Finite R ↥(⨅ i, P i (d i)) := by rw [← intersectionStep_def]; infer_instance
  have : Projective R ↥(⨅ i, P i (d i)) := by rw [← intersectionStep_def]; infer_instance
  rw [intersectionStep_def]
  exact ⟨surjective_pi_mkQ_baseChange S L hs, Module.Finite.equiv e, Projective.of_equiv e⟩

/-- Every graded piece of a primitive ray remains finite projective,
even when the coefficient extension is not flat. -/
theorem IsRayEquivariant.finite_projective_grade_baseChange
    {w : N} {F : ℤ → Submodule R M} (hF : IsRayEquivariant a w F)
    (hanti : Antitone F) (hexh : ⨆ j, F j = ⊤) (hw : ∃ d : Dual ℤ N, d w = 1)
    [Module.Finite R ((F 0).Subquotient (F 1))] [Projective R ((F 0).Subquotient (F 1))]
    (n : ℤ) :
    Module.Finite S (((F n).baseChange S).Subquotient ((F (n + 1)).baseChange S)) ∧
      Projective S (((F n).baseChange S).Subquotient ((F (n + 1)).baseChange S)) := by
  have ht (m : Dual ℤ N) :=
    (exists_ray_shift (fun _ : Unit ↦ hF) m).imp fun _ h ↦ h.1 ()
  have : Module.Flat R (M ⧸ F n) := flat_quotient_of_lattice_shifts hanti hexh ht hw
  have := finite_grade_of_lattice_shifts ht hw n
  have := projective_grade_of_lattice_shifts ht hw n
  let e := baseChangeSubquotientEquiv
    ((isPure_subtype_restrictScalars_of_flat_quotient (R := R) (F n)).lTensor_injective S)
    (Or.inl (hanti (show n ≤ n + 1 by omega)))
  exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

end QPainleve.IntegralTorus
