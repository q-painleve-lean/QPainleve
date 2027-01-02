/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.BaseChange

/-!
# Realizing scalar extension of primitive ray modules

The tensor product gives a realization even without flags or a flat
coefficient change. Primitivity allows translation of the single
finite projective grade at zero in each row.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti TensorProduct

namespace QPainleve.IntegralTorus.RayModule

universe u w s

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    (S : Type s) [CommRing S] [Algebra R S] (hu : ∀ i, IsPrimitive (v i))
    (X : RayModule.{u, w} o h q v)

local notation "qS" => Units.map (algebraMap R S : R →* S) q

variable [Finite ι]

/-- Scalar extension on the tensor product of sections. The image
filtrations admit the same witness to the diagonal condition. -/
abbrev baseChange : RayModule.{s, max s w} o h qS v := by
  have grade (i : ι) :
      let G := ((X.step i 0).baseChange S).Subquotient ((X.step i 1).baseChange S)
      Module.Finite S G ∧ Projective S G := by
    have := X.finite i
    have := X.projective i
    exact (X.equivariant i).finite_projective_grade_baseChange S
      (X.antitone i) (X.exhaustive i) (isPrimitive_def.mp (hu i)) 0
  exact {
    carrier := ModuleCat.of S (S ⊗[R] X.carrier)
    action := baseChangeAction X.action S
    step i n := (X.step i n).baseChange S
    antitone i _ _ h := Submodule.baseChange_mono S (X.antitone i h)
    exhaustive i := by rw [← Submodule.baseChange_iSup, X.exhaustive, Submodule.baseChange_top]
    equivariant i := (X.equivariant i).baseChange X.action S
    finite i := (grade i).1
    projective i := (grade i).2
    exists_cut := by
      obtain ⟨d, hs, _, _⟩ := X.exists_cut
      exact ⟨d, surjective_finite_projective_filtrationDiagonal_baseChange X.antitone X.exhaustive
        X.equivariant (fun i ↦ isPrimitive_def.mp (hu i)) S
        (fun i ↦ by have := X.projective i; infer_instance) hs⟩ }

@[simp] theorem baseChange_carrier :
    (X.baseChange S hu).carrier = ModuleCat.of S (S ⊗[R] X.carrier) := (rfl)

@[simp] theorem baseChange_action :
    (X.baseChange S hu).action = baseChangeAction X.action S := (rfl)

@[simp] theorem baseChange_step (i : ι) (n : ℤ) :
    (X.baseChange S hu).step i n = (X.step i n).baseChange S := (rfl)

/-- The map from the original module is a scalar extension, so its
universal property applies to all ray modules over the new ring. -/
theorem isScalarExtension_baseChange :
    IsScalarExtension X (X.baseChange S hu) (TensorProduct.mk R S X.carrier 1) where
  parameter := rfl
  isBaseChange := TensorProduct.isBaseChange R X.carrier S
  intertwine m x := by
    rw [baseChange_action, baseChangeAction_of, TensorProduct.mk_apply,
      TensorProduct.mk_apply, LinearMap.baseChange_tmul]
  step_eq i n := (baseChange_step S hu X i n).trans (Submodule.baseChange_eq_span _ _)

end QPainleve.IntegralTorus.RayModule
