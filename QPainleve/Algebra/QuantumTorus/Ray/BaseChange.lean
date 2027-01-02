/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Algebra.Module.Filtration.Grade.BaseChange

/-! # Change of scalars for ray translates -/

public section

open scoped Pointwise TensorProduct
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M]
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (S : Type*) [CommSemiring S] [Algebra R S]
    {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "β" => o.intersectionForm v

/-- Extending each step as an image preserves the translation rule,
without flatness of the coefficient change. -/
theorem IsRayEquivariant.baseChange {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P) :
    IsRayEquivariant (baseChangeAction a S) v (fun i ↦ (P i).baseChange S) := by
  rw [isRayEquivariant_def] at hp ⊢
  intro n i
  rw [baseChangeAction_of, ← hp n i]
  exact (Submodule.baseChange_map (A := S) (a (of (ofAdd n))) (P i)).symm

/-- An extension that separates submodules detects the translation law. -/
theorem isRayEquivariant_baseChange_iff {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    (hi : Function.Injective (Submodule.baseChange S : Submodule R M → Submodule S (S ⊗[R] M)))
    {P : ℤ → Submodule R M} :
    IsRayEquivariant (baseChangeAction a S) v (fun n ↦ (P n).baseChange S) ↔
      IsRayEquivariant a v P := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.baseChange a S⟩
  rw [isRayEquivariant_def] at H ⊢
  intro χ n
  apply hi
  refine (Submodule.baseChange_map (A := S) (a (of (ofAdd χ))) (P n)).trans ?_
  simpa only [baseChangeAction_of] using! H χ n

/-- Constructing the family before or after changing the base gives identical images. -/
theorem rayOrderIso_baseChange (L : {L : Submodule R M // a (of (ofAdd β)) • L = L}) (i : ℤ) :
    ((rayOrderIso a hm L).val i).baseChange S =
      (rayOrderIso (baseChangeAction a S) hm ⟨L.val.baseChange S, by
        rw [baseChangeAction_of]
        exact ((Submodule.baseChange_map (A := S) (a (of (ofAdd β))) L.val).symm.trans
          (congrArg (Submodule.baseChange S) L.property))⟩).val i := by
  have H := (rayOrderIso a hm L).property.baseChange a S
  simpa using H.eq_zpow_smul (baseChangeAction a S) hm i

section

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    (S : Type*) [Ring S] [Algebra R S]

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
  exact Submodule.finite_projective_grade_baseChange_of_lattice_shifts S ht hanti hexh hw n

end

end QPainleve.IntegralTorus
