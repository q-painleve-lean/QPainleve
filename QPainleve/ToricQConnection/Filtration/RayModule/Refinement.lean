/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule
public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
public import QPainleve.Algebra.Module.Filtration.Diagonal.ScalarFlag

/-!
# Integral ray modules at intermediate positions of ordered flags

A single simultaneous cut, at any positions, suffices to obtain a ray
module at every choice of positions. For a fixed position the two
parts of the flag on either side of a degree boundary give the whole
multiplicity of the ray. No primitivity or stability test is needed.
-/

public noncomputable section

open Module Submodule TauCeti TwistedMonoidAlgebra Multiplicative

namespace QPainleve.IntegralTorus.RayModule

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {q : Rˣ} {α : OrientedTorus o h q →ₐ[R] Module.End R W} {v : ι → N}
    {P : ι → ℤ → Submodule R W} {r : ι → ℕ} {t : ∀ i, Fin (r i) → R}
    {d : ∀ i, Fin (r i) → ℕ} {C : ∀ i, ℤ → Fin (r i + 1) → Submodule R W}
    (H : ∀ i, IsRayScalarFlag α (v i) (P i) (t i) (d i) (C i))

local notation "row(" j ")" => fun i n ↦ C i n (j i)

variable [Finite ι] (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hc : ∃ (c : ι → ℤ) (s : ∀ i, Fin (r i + 1)),
      Function.Surjective (filtrationDiagonal (fun i n ↦ C i n (s i)) c) ∧
      Module.Finite R (intersectionStep (fun i n ↦ C i n (s i)) c) ∧
      Projective R (intersectionStep (fun i n ↦ C i n (s i)) c))
    (j : ∀ i, Fin (r i + 1))

/-- Take the specified ordered stage of each row as an integral ray filtration. -/
@[expose] def ofScalarFlags : RayModule o h q v where
  carrier := ModuleCat.of R W
  action := α
  step := row(j)
  antitone i := antitone_int_of_succ_le fun n ↦
    (((H i).flag (n + 1)).mem_Icc (j i)).2.trans (((H i).flag n).mem_Icc (j i)).1
  exhaustive i := by
    refine top_unique ?_
    rw [← hex i]
    refine iSup_le fun n ↦ le_iSup_of_le (n - 1) ?_
    simpa only [sub_add_cancel] using (((H i).flag (n - 1)).mem_Icc (j i)).1
  equivariant i := (H i).equivariant (j i)
  finite i := (((H i).flag 0).finite_projective_rankAtStalk_subquotient_same_stage
    ((H i).flag (0 + 1)) (j i)).1
  projective i := (((H i).flag 0).finite_projective_rankAtStalk_subquotient_same_stage
    ((H i).flag (0 + 1)) (j i)).2.1
  exists_cut := by
    obtain ⟨c, s, hs, hf, hp⟩ := hc
    exact ⟨c - 1, surjective_finite_projective_filtrationDiagonal_sub_one_of_scalarFlag
      (A := fun i _ ↦ α (of (ofAdd (o.intersectionForm (v i)))))
      (t := fun i n l ↦ (↑(q ^ n) : R) * t i l)
      (C := C) (P := P) (s := s) (d := fun i _ ↦ d i)
      (fun i n _ _ ↦ (H i).flag n) hs hf hp j⟩

local notation "X" => ofScalarFlags H hex hc j

@[simp] theorem ofScalarFlags_carrier : (X).carrier = ModuleCat.of R W := by rfl

@[simp] theorem ofScalarFlags_step (i : ι) (n : ℤ) :
    (X).step i n = C i n (j i) := by rfl

@[simp] theorem ofScalarFlags_action :
    (X).action = α := by rfl

/-- All integral stages give the same total rank on every grade. -/
@[simp] theorem rankAtStalk_ofScalarFlags_grade (i : ι) (n : ℤ) (p : PrimeSpectrum R) :
    rankAtStalk (((X).step i n).Subquotient ((X).step i (n + 1))) p = ∑ l, d i l :=
  (((H i).flag n).finite_projective_rankAtStalk_subquotient_same_stage
    ((H i).flag (n + 1)) (j i)).2.2 p

end QPainleve.IntegralTorus.RayModule
