/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Evaluation
public import QPainleve.LinearAlgebra.Submodule.Flag.Equations
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QPainleve.LinearAlgebra.TensorProduct.Kernel.BaseChange
public import QPainleve.RingTheory.LocalProperties.Fiber.Scalars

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
open Module

namespace LinearMap

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {d : M →ₗ[R] N}

/-- If nonzero solutions over an algebraically closed extension evaluate
to isomorphisms, the original fibre kernel has dimension at most one. -/
theorem finrank_ker_baseChange_le_one_of_bijective_apply
    (K : Type*) [Field K] [Algebra R K] {L : Type*} [Field L] [IsAlgClosed L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    {E F : Type*} [AddCommGroup E] [Module L E] [FiniteDimensional L E] [Nontrivial E]
    [AddCommGroup F] [Module L F]
    {ev : ker (d.baseChange L) →ₗ[L] (E →ₗ[L] F)}
    (h : ∀ z, z ≠ 0 → Function.Bijective (ev z)) :
    finrank K (ker (d.baseChange K)) ≤ 1 := by
  rw [← finrank_ker_baseChange_eq_of_isScalarTower d K L]
  apply finrank_le_of_rank_le
  rw [Nat.cast_one]
  exact rank_le_one_of_bijective_apply (K := L) (V := ker (d.baseChange L)) (ev := ev) h

/-- On the invertible locus of a universally scalar system, adding equations
`b` amounts to imposing their value on the distinguished solution. Their
target need not be flat. The dimension hypothesis concerns only `d` and
can be checked by `finrank_ker_baseChange_le_one_of_bijective_apply`. -/
theorem baseChange_prod_eq_zero_and_isUnit_iff_of_isPure
    [Module.Finite R M] [Module.Flat R N] {e : M} (he : d e = 0)
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    {A : Type*} [Ring A] [Algebra R A] {ev : M →ₗ[R] A} (hev : ev e = 1)
    (hp : (Algebra.linearMap R A).IsPure) (b : M →ₗ[R] P)
    {S : Type*} [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    (d.prod b).baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      (1 : S) ⊗ₜ[R] b e = 0 ∧ ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  rw [← mem_ker, ker_baseChange_prod, Submodule.mem_inf, mem_ker, mem_ker,
    and_assoc, and_left_comm,
    baseChange_eq_zero_and_isUnit_iff_existsUnique_units_smul_of_isPure he hd hev hp]
  apply and_congr_left
  rintro ⟨c, rfl, _⟩
  rw [map_smul, baseChange_tmul, c.isUnit.smul_eq_zero]

/-- If every nonzero geometric solution of the original equations evaluates
to an automorphism, the invertible solutions respecting the flags after
arbitrary base change are the unique unit multiples of the distinguished
solution, provided it respects those flags. The flag inclusions are tested
over the new algebra, so the distinguished solution need not preserve them
over the base ring. -/
theorem baseChange_prod_flagEquations_eq_zero_and_isUnit_iff
    [Module.Finite R M] [Module.Flat R N] {e : M} (he : d e = 0)
    {V : ∀ (I : Ideal R) [I.IsMaximal], Type*}
    [∀ (I : Ideal R) [I.IsMaximal], AddCommGroup (V I)]
    [∀ (I : Ideal R) [I.IsMaximal], Module (AlgebraicClosure I.ResidueField) (V I)]
    [∀ (I : Ideal R) [I.IsMaximal], FiniteDimensional (AlgebraicClosure I.ResidueField) (V I)]
    [∀ (I : Ideal R) [I.IsMaximal], Nontrivial (V I)]
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      let L := AlgebraicClosure I.ResidueField
      ∃ g : ker (d.baseChange L) →ₗ[L] Module.End L (V I), ∀ z, z ≠ 0 → Function.Bijective (g z))
    {A : Type*} [Ring A] [Algebra R A] {ev : M →ₗ[R] A} (hev : ev e = 1)
    (hp : (Algebra.linearMap R A).IsPure)
    {ι : Type*} [Finite ι] {E F : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (E i)] [∀ i, Module R (F i)]
    (v : ∀ i, M →ₗ[R] (E i →ₗ[R] F i)) (U : ∀ i, Submodule R (E i)) (W : ∀ i, Submodule R (F i))
    [∀ i, Module.Finite R (U i)] [∀ i, Module.Projective R (U i)]
    {S : Type*} [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    (d.prod (flagEquations v U W)).baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      (∀ i, ((U i).baseChange S).map ((v i e).baseChange S) ≤ (W i).baseChange S) ∧
        ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  have hd (I : Ideal R) [I.IsMaximal] :
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1 := by
    obtain ⟨g, hg⟩ := h I
    apply finrank_ker_baseChange_le_one_of_bijective_apply
      (d := d) I.ResidueField (L := AlgebraicClosure I.ResidueField) (ev := g)
    exact hg
  rw [baseChange_prod_eq_zero_and_isUnit_iff_of_isPure he hd hev hp]
  apply and_congr_left
  intro _
  rw [← baseChange_tmul, ← mem_ker, ker_baseChange_flagEquations, mem_ker_flagEquations_iff]
  simp only [liftBaseChange_tmul, one_smul, comp_apply, baseChangeHom_apply]

end LinearMap
