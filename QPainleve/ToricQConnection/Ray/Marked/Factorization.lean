/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Cokernel
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Basic

/-!
# Factorization at one marked edge of a ray

For an ordinary flag the forward arrow `X : N →ₗ[L] P` is injective and its
cokernel is killed by the equation `f` of the mark. Lifting multiplication by
`f` through `X` gives the unique backward arrow. A morphism of forward arrows
automatically commutes with the backward arrows.

When `L` is an algebra over the coefficient ring `R`, flatness of the graded
piece over `R` suffices to recover the same backward arrow after arbitrary
change of coefficients. Neither regularity of `f` nor flatness of the vertex
modules is required. The base change statements use the local instance
`TauCeti.CentralBaseChange.module` for the action of `S ⊗[R] L`.
-/

public section

open LinearMap
open scoped TensorProduct

namespace QPainleve.ToricQConnection.RayEdge

variable {L N P : Type*} [CommRing L] [AddCommGroup N] [Module L N]
  [AddCommGroup P] [Module L P] {X : N →ₗ[L] P} {f : L}

/-- A factorization at the target forces the marked equation to kill the graded piece. -/
theorem mem_annihilator_cokernel {Y : P →ₗ[L] N} (h : X ∘ₗ Y = f • LinearMap.id) :
    f ∈ Module.annihilator L (P ⧸ range X) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon]
  exact fun p _ ↦ ⟨Y p, DFunLike.congr_fun h p⟩

variable (hX : Function.Injective X) (hf : f ∈ Module.annihilator L (P ⧸ range X))

/-- The backward arrow obtained by lifting multiplication by the marked equation. -/
noncomputable def backward : P →ₗ[L] N :=
  codRestrictOfInjective (f • (LinearMap.id : P →ₗ[L] P)) X hX (by
    simpa [Submodule.annihilator_quotient, Submodule.mem_colon] using hf)

/-- The round trip at the target is multiplication by the marked equation. -/
@[simp] theorem comp_backward : X ∘ₗ backward hX hf = f • LinearMap.id :=
  codRestrictOfInjective_comp ..

/-- The same equation holds at the source, by injectivity of the forward arrow. -/
@[simp] theorem backward_comp : backward hX hf ∘ₗ X = f • LinearMap.id := by
  apply (cancel_left hX).mp
  rw [← comp_assoc, comp_backward, smul_comp, comp_smul, id_comp, comp_id]

@[simp] theorem apply_backward (p : P) : X (backward hX hf p) = f • p :=
  DFunLike.congr_fun (comp_backward hX hf) p

@[simp] theorem backward_apply (n : N) : backward hX hf (X n) = f • n :=
  DFunLike.congr_fun (backward_comp hX hf) n

include hX in
/-- An injective edge admits a unique backward arrow with both round trips
given by the marked equation precisely when its graded piece is annihilated
by that equation. -/
theorem existsUnique_backward_iff :
    (∃! Y : P →ₗ[L] N, X ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ X = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (P ⧸ range X) := by
  constructor
  · rintro ⟨Y, ⟨h, -⟩, -⟩
    exact mem_annihilator_cokernel h
  · intro h
    refine ⟨backward hX h, ⟨comp_backward .., backward_comp ..⟩, fun Y hY ↦ ?_⟩
    exact (cancel_left hX).mp (hY.1.trans (comp_backward hX h).symm)

/-- A square on forward arrows determines a square on backward arrows.
Only the receiving forward arrow has to be injective. -/
theorem backward_naturality {L N P N' P' : Type*} [CommSemiring L]
    [AddCommMonoid N] [Module L N] [AddCommMonoid P] [Module L P]
    {X : N →ₗ[L] P} {f : L} [AddCommMonoid N'] [Module L N']
    [AddCommMonoid P'] [Module L P'] {X' : N' →ₗ[L] P'} {Y : P →ₗ[L] N} {Y' : P' →ₗ[L] N'}
    {a : N →ₗ[L] N'} {b : P →ₗ[L] P'} (hX' : Function.Injective X')
    (h : X ∘ₗ Y = f • LinearMap.id) (h' : X' ∘ₗ Y' = f • LinearMap.id) (hsq : X' ∘ₗ a = b ∘ₗ X) :
    a ∘ₗ Y = Y' ∘ₗ b := by
  apply (cancel_left hX').mp
  rw [← comp_assoc, hsq, comp_assoc, h, ← comp_assoc b Y' X', h',
    comp_smul, smul_comp, comp_id, id_comp]

section Flag

variable {C : Type*} [AddCommGroup C] [Module L C] {π : P →ₗ[L] C}
  {U V : Submodule L C} (hπ : Function.Surjective π) (h : U ≤ V)

include hπ in
/-- The factorization criterion for the inverse images can be tested on the
original flag, including when its last step is zero. -/
theorem existsUnique_backward_comap_iff :
    let i := Submodule.inclusion (Submodule.comap_mono (f := π) h)
    (∃! Y : V.comap π →ₗ[L] U.comap π, i ∘ₗ Y = f • LinearMap.id ∧
      Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (V.Subquotient U) := by
  dsimp only
  rw [existsUnique_backward_iff (Submodule.inclusion_injective _), Submodule.range_inclusion]
  rw [(π.comapSubquotientEquivOfSurjective hπ U V).annihilator_eq]

include hX hπ in
/-- At the last edge of a flag, use the given injection `X` itself as
the map onto the kernel. Its corestriction to the inverse image of `U`
admits a unique backward arrow exactly when `f` kills `U`. -/
theorem existsUnique_backward_codRestrict_iff (hex : Function.Exact X π) (U : Submodule L C) :
    let i := X.codRestrict (U.comap π) fun x ↦
      show π (X x) ∈ U from (hex.apply_apply_eq_zero x).symm ▸ U.zero_mem
    (∃! Y : U.comap π →ₗ[L] N, i ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L U := by
  intro i
  have hi : Function.Injective i := fun _ _ he ↦ hX (congrArg Subtype.val he)
  have he : Function.Exact i (π.submoduleComap U) := by
    rw [LinearMap.exact_iff, ker_submoduleComap, hex.linearMap_ker_eq, range_codRestrict]
    rfl
  rw [existsUnique_backward_iff hi, (he.linearEquivOfSurjective
    (π.submoduleComap_surjective_of_surjective U hπ)).annihilator_eq]

end Flag

section BaseChange

open TauCeti.CentralBaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  [Algebra R L] [Module R N] [IsScalarTower R L N] [Module R P] [IsScalarTower R L P]

/-- Forming the backward arrow commutes with arbitrary coefficient change
when the graded piece is flat over the coefficient ring. -/
theorem backward_map [Module.Flat R (P ⧸ range X)] :
    backward (map_injective_of_flat_cokernel (R := R) S hX)
      (mem_annihilator_cokernel_map S hf) = map (A := R) S (backward hX hf) := by
  apply (cancel_left (map_injective_of_flat_cokernel (R := R) S hX)).mp
  rw [comp_backward, ← map_comp, comp_backward, map_smul_eq_tmul_smul, map_id]

end BaseChange

end QPainleve.ToricQConnection.RayEdge
