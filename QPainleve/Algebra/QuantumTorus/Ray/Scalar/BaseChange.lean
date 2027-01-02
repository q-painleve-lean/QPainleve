/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic

/-!
# Scalar extension of ordered ray refinements

For an exhaustive row the flag condition makes every ambient inclusion
universally injective. Hence even a nonflat extension preserves the
refinement as a family of actual submodules. The proof uses all grades
and does not require the ray to be primitive.
-/

public section

open scoped Pointwise TensorProduct
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup W] [Module R W] {r : ℕ}
    {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {P : ℤ → Submodule R W} {t : Fin r → R} {d : Fin r → ℕ}
    {C : ℤ → Fin (r + 1) → Submodule R W}
    (S : Type*) [CommRing S] [Algebra R S]

local notation "Pₛ" => fun n ↦ Submodule.baseChange S (P n)
local notation "tₛ" => fun i ↦ algebraMap R S (t i)

namespace IsRayScalarFlag

variable (H : IsRayScalarFlag α w P t d C)

include H

/-- Every principal-parts quotient of an exhaustive ordered row is flat,
without any primitivity assumption on the ray. -/
theorem flat_quotient (hex : ⨆ n, P n = ⊤) (k : ℤ) : Module.Flat R (W ⧸ P k) := by
  apply flat_quotient_of_flat_grades H.antitone hex
  intro n _
  have := (H.flag n).finite_projective_rankAtStalk_endpoints.2.1
  infer_instance

/-- Every step of an exhaustive refined row is universally injective
in the ambient representation. -/
theorem isPure_subtype (hex : ⨆ n, P n = ⊤) (k : ℤ) : (P k).subtype.IsPure := by
  have := H.flat_quotient hex k
  exact isPure_subtype_restrictScalars_of_flat_quotient (R := R) (P k)

/-- The intermediate steps are also pure in the representation. -/
theorem isPure_stage_subtype (hex : ⨆ n, P n = ⊤) (k : ℤ) (j : Fin (r + 1)) :
    (C k j).subtype.IsPure := by
  exact (H.isPure_subtype hex k).comp ((H.flag k).isPure_inclusion j)

/-- Extend an ordered row by images. Injectivity is only required for the
ambient steps, and only if a label has nonzero rank. -/
theorem baseChange (hp : (∃ i, d i ≠ 0) → ∀ n, Function.Injective ((P n).subtype.lTensor S)) :
    IsRayScalarFlag (baseChangeAction α S) w Pₛ tₛ d
      (fun n j ↦ (C n j).baseChange S) := by
  refine ⟨fun j ↦ (H.equivariant j).baseChange α S, fun n ↦ ?_⟩
  rw [baseChangeAction_of, ← map_zpow]
  simpa only [map_mul] using! (H.flag n).baseChange S (fun h ↦ hp h n)

/-- An exhaustive ordered row extends over every coefficient algebra. -/
theorem baseChange_of_iSup_eq_top (hex : ⨆ n, P n = ⊤) :
    IsRayScalarFlag (baseChangeAction α S) w Pₛ tₛ d
      (fun n j ↦ (C n j).baseChange S) :=
  H.baseChange S fun _ n ↦ (H.isPure_subtype hex n).lTensor_injective S

end IsRayScalarFlag

end QPainleve.IntegralTorus
