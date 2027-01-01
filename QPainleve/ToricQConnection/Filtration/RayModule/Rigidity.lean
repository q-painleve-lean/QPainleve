/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.RayModule.Linear
public import QPainleve.LinearAlgebra.End.FilteredCentralizer
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
import QPainleve.Algebra.Module.Filtration.Diagonal.Cokernel
import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.Module.Filtration.Diagonal.DivisionAlgebra
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.QuantumTorus.WeightAction.Separation

/-!
# Rigidity at positive index

The diagonal condition at one cut propagates finite cokernel to any
cut, including when several rows have the same direction. Infinite order
of the parameter gives joint separation. Stability and equal grade sizes
then imply that a nonzero morphism at equal positive index is invertible.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {v : ι → N}

open Multiplicative TwistedMonoidAlgebra

section

variable {R : Type u} [CommRing R] {q : Rˣ} (X : RayModule.{u, w} o h q v)

/-- Each grade is a translate of the grade at zero in its row. -/
theorem nonempty_gradeEquiv {i : ι} (hi : IsPrimitive (v i)) (n : ℤ) :
    Nonempty ((X.step i 0).Subquotient (X.step i 1) ≃ₗ[R]
      (X.step i n).Subquotient (X.step i (n + 1))) :=
  nonempty_gradeEquiv_of_lattice_shifts
    (fun m ↦ (exists_ray_shift X.equivariant m).imp fun _ h ↦ h.1 i)
    (isPrimitive_def.mp hi) n

/-- Finiteness of the initial grade suffices in every degree. -/
theorem finite_grade {i : ι} (hi : IsPrimitive (v i)) (n : ℤ) :
    Module.Finite R ((X.step i n).Subquotient (X.step i (n + 1))) := by
  have := X.finite i
  exact Module.Finite.equiv (X.nonempty_gradeEquiv hi n).some

/-- The diagonal cokernel is finite at every cut. No separation of the
directions is required since a surjective cut is part of the ray condition. -/
theorem finite_cokernel [Finite ι] (hu : ∀ i, IsPrimitive (v i)) (c : ι → ℤ) :
    Module.Finite R ((∀ i, X.carrier ⧸ X.step i (c i)) ⧸
      LinearMap.range (filtrationDiagonal X.step c)) := by
  obtain ⟨b, hb, _⟩ := X.exists_cut
  have he : b ≤ b ⊔ c := le_sup_left
  have hf := finite_cokernel_filtrationDiagonal_of_le X.antitone he (fun i ↦
    finite_filtrationInterval (F := X.step i) (fun j _ _ ↦ X.antitone i (by omega)) (he i)
      (fun j _ _ ↦ X.finite_grade (hu i) j))
    (by rw [LinearMap.range_eq_top.mpr hb]; infer_instance)
  exact Module.Finite.of_surjective _ (surjective_filtrationDiagonalCokernelMap X.antitone
    (show c ≤ b ⊔ c from le_sup_right))

end

variable {K : Type u} [Field K] {q : Kˣ} {X Y : RayModule.{u, w} o h q v}
    (hq : ¬ IsOfFinOrder q) (hu : ∀ i, IsPrimitive (v i))

include hq in
/-- The finite cut rules out a nonzero common intersection for an
infinite-order multiplier. Individual rows may still have a common kernel. -/
theorem iInf_step_eq_bot (X : RayModule.{u, w} o h q v) :
    (⨅ i, ⨅ n, X.step i n) = ⊥ := by
  obtain ⟨b, _, hb, _⟩ := X.exists_cut
  refine iInf_iInf_eq_bot X.action (v := v) ?_ (fun m i j ↦
    ((isRayEquivariant_def _ _ _).mp (X.equivariant i) m j).le) b
  intro m _
  exact fun h ↦ (Units.isOfFinOrder_val.not.mpr hq)
    (((algebraMap K m.ResidueField).injective.isOfFinOrder_iff).mp h)

include hu in
private theorem exists_common_shift (X Y : RayModule.{u, w} o h q v) (i : ι) (n : ℤ) :
    ∃ z, (X.step i 0).map (X.action z) = X.step i n ∧
      (Y.step i 0).map (Y.action z) = Y.step i n := by
  obtain ⟨m, hm⟩ := isPrimitive_def.mp (hu i)
  have hmn : (n • m) (v i) = n := by simp [hm]
  have he (Z : RayModule.{u, w} o h q v) :
      (Z.step i 0).map (Z.action (of (ofAdd (n • m)))) = Z.step i n := by
    exact ((isRayEquivariant_def _ _ _).mp (Z.equivariant i) (n • m) 0).trans
      (congrArg (Z.step i) (by rw [hmn, zero_add]))
  exact ⟨_, he X, he Y⟩

local notation "st(" X ")" => IsIndexStable (action X) (fun i ↦ step X i 0)
local notation "idx(" X ")" => LinearMap.index (filtrationDiagonal (step X) 0)
local notation "gr(" X "," i ")" => Submodule.Subquotient (step X i 0) (step X i 1)

variable [Finite ι] (hX : st(X)) (hY : st(Y))
    (hd : ∀ i, finrank K gr(X,i) = finrank K gr(Y,i))

include hq hu hX hY hd in
/-- A nonzero morphism between stable objects of equal positive index
and matching initial grade dimensions is an isomorphism. -/
theorem isIso_of_ne_zero (hi : 0 < idx(X)) (he : idx(X) = idx(Y))
    {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  have := X.finite_cokernel hu 0
  exact (isIso_iff f).mpr (hX.bijective_of_shifts hY hi he X.antitone X.exhaustive
    (iInf_step_eq_bot hq X)
    (fun i ↦ X.finite_grade (hu i))
    (fun i n ↦ (X.nonempty_gradeEquiv (hu i) n).some.finrank_eq.symm.trans
      ((hd i).trans (Y.nonempty_gradeEquiv (hu i) n).some.finrank_eq))
    (exists_common_shift hu X Y) (mt (linear_eq_zero_iff f).mp hf)
    (fun z ↦ LinearMap.ext (f.intertwine z))
    (fun i ↦ map_le_iff_le_comap.mpr (f.mapsTo i 0)))

include hq hu hX in
/-- Commutation with the action and preservation of the initial steps alone
force scalarity at index one, even over a field which is not algebraically closed. -/
theorem filteredCentralizer_eq_bot (hi : idx(X) = 1) :
    Module.End.filteredCentralizer (fun z ↦ X.action z) (fun i ↦ X.step i 0) = ⊥ := by
  have := X.finite_cokernel hu 0
  exact hX.filteredCentralizer_eq_bot_of_index_eq_one X.antitone X.exhaustive
    (iInf_step_eq_bot hq X)
    (fun i ↦ X.finite_grade (hu i))
    (fun i n ↦ (exists_common_shift hu X X i n).imp fun _ h ↦ h.1) hi

end QPainleve.IntegralTorus.RayModule
