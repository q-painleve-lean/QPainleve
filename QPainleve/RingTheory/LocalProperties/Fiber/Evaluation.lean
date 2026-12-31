/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.InclusionEquations
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QPainleve.LinearAlgebra.TensorProduct.Kernel.Evaluation
public import QPainleve.RingTheory.LocalProperties.Fiber.Scalars
import TauCeti.LinearAlgebra.TensorProduct.Hom

/-!
# Geometric evaluation and additional linear equations

For morphisms described by linear equations, testing for isomorphisms on
each geometric fibre over a closed point gives the kernel dimension bound
over the corresponding residue field.
Once a distinguished solution generates the kernel universally, any further
linear equations on invertible solutions can be tested on that solution
alone, including over nonreduced algebras.
-/

public section

open scoped TensorProduct
open Module QPainleve

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

variable
    (d : M →ₗ[R] N) [Module.Finite R M] [Module.Flat R N] {e : M} (he : d e = 0)
    {Egeo : ∀ (I : Ideal R) [I.IsMaximal], Type*}
    {Fgeo : ∀ (I : Ideal R) [I.IsMaximal], Type*}
    [∀ (I : Ideal R) [I.IsMaximal], AddCommGroup (Egeo I)]
    [∀ (I : Ideal R) [I.IsMaximal], Module (AlgebraicClosure I.ResidueField) (Egeo I)]
    [∀ (I : Ideal R) [I.IsMaximal], FiniteDimensional (AlgebraicClosure I.ResidueField) (Egeo I)]
    [∀ (I : Ideal R) [I.IsMaximal], Nontrivial (Egeo I)]
    [∀ (I : Ideal R) [I.IsMaximal], AddCommGroup (Fgeo I)]
    [∀ (I : Ideal R) [I.IsMaximal], Module (AlgebraicClosure I.ResidueField) (Fgeo I)]
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      let L := AlgebraicClosure I.ResidueField
      ∃ g : ker (d.baseChange L) →ₗ[L] (Egeo I →ₗ[L] Fgeo I),
        ∀ z, z ≠ 0 → Function.Bijective (g z))
    {A : Type*} [Ring A] [Algebra R A] {ev : M →ₗ[R] A} (hev : ev e = 1)
    (hp : (Algebra.linearMap R A).IsPure)
    {ι : Type*} {E F : ι → Type*} [∀ i, AddCommMonoid (E i)] [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (E i)] [∀ i, Module R (F i)]
    (v : ∀ i, M →ₗ[R] (E i →ₗ[R] F i)) (U : ∀ i, Submodule R (E i)) (W : ∀ i, Submodule R (F i))
    {S : Type*} [CommRing S] [Algebra R S]

include he h hev hp

/-- When nonzero geometric solutions evaluate to isomorphisms, invertible solutions
of the system with auxiliary equations are unique unit multiples of the distinguished
solution, subject only to those equations on its extension. -/
theorem baseChange_prod_eq_zero_and_isUnit_iff_of_geometric_evaluation
    {P : Type*} [AddCommMonoid P] [Module R P] (b : M →ₗ[R] P) (x : S ⊗[R] M) :
    (d.prod b).baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      b.baseChange S ((1 : S) ⊗ₜ[R] e) = 0 ∧
        ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  have hd (I : Ideal R) [I.IsMaximal] :
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1 := by
    obtain ⟨g, hg⟩ := h I
    apply finrank_le_of_rank_le
    rw [Nat.cast_one]
    exact d.rank_ker_baseChange_le_one_of_bijective_apply I.ResidueField (ev := g) hg
  rw [d.baseChange_prod_eq_zero_and_isUnit_iff_of_isPure he hd hev hp, baseChange_tmul]

/-- If every nonzero geometric solution of the original equations evaluates
to an isomorphism and the product and Hom comparisons are injective, the invertible
solutions respecting the indexed submodules are precisely the unique unit multiples
of the distinguished solution, provided it respects those submodules. The submodule
inclusions are tested over the new algebra and need not hold over the base ring. -/
theorem baseChange_prod_submoduleInclusionEquations_eq_zero_and_isUnit_iff_of_injective
    (hpi : Function.Injective (TensorProduct.piRightHom R S S (fun i ↦ U i →ₗ[R] F i ⧸ W i)))
    (hinj : ∀ i, Function.Injective ((baseChangeHom R S (U i) (F i ⧸ W i)).liftBaseChange S))
    (x : S ⊗[R] M) :
    (d.prod (submoduleInclusionEquations v U W)).baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      (∀ i, ((U i).baseChange S).map ((v i e).baseChange S) ≤ (W i).baseChange S) ∧
        ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  rw [baseChange_prod_eq_zero_and_isUnit_iff_of_geometric_evaluation d he h hev hp
      (submoduleInclusionEquations v U W),
    baseChange_submoduleInclusionEquations_eq_zero_iff_of_injective v U W hpi hinj]
  simp only [liftBaseChange_tmul, one_smul, comp_apply, baseChangeHom_apply]

/-- For a finite family of finite projective source submodules, the geometric
evaluation criterion identifies invertible solutions over any test algebra with
unique unit multiples of the distinguished solution satisfying the submodule
inclusions over that algebra. -/
theorem baseChange_prod_submoduleInclusionEquations_eq_zero_and_isUnit_iff
    [Finite ι] [∀ i, Module.Finite R (U i)] [∀ i, Module.Projective R (U i)]
    (x : S ⊗[R] M) :
    (d.prod (submoduleInclusionEquations v U W)).baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      (∀ i, ((U i).baseChange S).map ((v i e).baseChange S) ≤ (W i).baseChange S) ∧
        ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  apply baseChange_prod_submoduleInclusionEquations_eq_zero_and_isUnit_iff_of_injective
    d he h hev hp v U W
  · classical
    let := Fintype.ofFinite ι
    exact (TensorProduct.piRight R S S (fun i ↦ U i →ₗ[R] F i ⧸ W i)).injective
  intro i
  exact (isBaseChange_baseChangeHom R S (U i) (F i ⧸ W i)).equiv.injective

end LinearMap
