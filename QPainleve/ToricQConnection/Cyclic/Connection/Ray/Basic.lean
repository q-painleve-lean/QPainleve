/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Restriction
public import QPainleve.ToricQConnection.Cyclic.Connection.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rows
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Module
import QPainleve.Algebra.QuantumTorus.Projection.Coordinates

/-!
# Normalized ray filtrations on torus sections of a cyclic connection

At any choice of ordered flag positions, shifting the negative end by one
period produces an affine ray module on the original torus sections.
The reference lattices come from the actual polynomial charts.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicConnection

universe u v w

variable {R : Type u} [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule
attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}
    (E : CyclicConnection.{u, v, w} q hI m a r)

local notation "M" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H" => Γ(M, U)
local notation "J" => Σ i, ι i

/-- The formal-chart rows agree with the steps defined using the
individual projections of the cyclic connection. -/
theorem cutRow_eq_step (s : ∀ i j, Fin (r i j + 1)) (l : J) (n : ℤ) :
    CyclicEndFlag.cutRow R (fun i j ↦ (E.factor i j).flag) E.decomp s l n =
      E.step l.1 l.2 n (s l.1 l.2) := by
  ext x
  exact (CyclicEndFlag.mem_cutRow R (fun i j ↦ (E.factor i j).flag) E.decomp s l n x).trans
    (by rw [mem_step, expansion_apply])

open Module Module.Basis QPainleve.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

variable [∀ i, Finite (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))
local notation "op" => torusAction R q hI (connection E)

/-- The ray module on the original torus sections, at any choice of
ordered stages. The reference lattices are the actual polynomial charts. -/
@[expose] def rayModule (s : ∀ l : (Σ i, ι i), Fin (r l.1 l.2 + 1)) : RayModule o h q ρ :=
  have hneg : ∀ i : Fin 2, i ≠ 0 ↔ i = 1 := by decide
  CyclicEndFlag.rayModule (fun l : (Σ i, ι i) ↦ (E.factor l.1 l.2).flag)
    (f := fun l ↦ E.expansion l.1 l.2) (fun l ↦ l.1 = 0)
    (torusAction_X R q hI E.connection).symm (fun l ↦ by split <;> simp)
    (fun l ↦ (E.expansion_mem_intertwiners_and_span_eq_top l.1 l.2).1)
    (E.span_range_pi_expansion 0 (fun _ ↦ Iff.rfl))
    (E.span_range_pi_expansion 1 (fun l ↦ hneg l.1))
    (fun _ ↦ 0) lastStage ((LaurentPresentation.restriction q hI).obj E.connection).lattices
    (fun x ↦ (LaurentPresentation.mem_restriction_obj_chart q hI E.connection 0 x).trans
      (E.mem_chartRange_iff_forall 0 (fun _ ↦ Iff.rfl) x))
    (fun x ↦ (LaurentPresentation.mem_restriction_obj_chart q hI E.connection 1 x).trans
      (E.mem_chartRange_iff_forall 1 (fun l ↦ hneg l.1) x))
    h hb hx hy s

open Multiplicative TwistedMonoidAlgebra

/-- The two projected generators on normalized sections act by the
original torus operators, independently of the flag positions. -/
theorem rayModule_action_generators (s : ∀ l : J, Fin (r l.1 l.2 + 1)) (z : H) :
    (E.rayModule h hb hx hy s).action (o.projectionX h q (b.coord 0)) z = (op).X.val z ∧
    (E.rayModule h hb hx hy s).action (of (ofAdd (b.coord 1))) z = (op).F.val z := by
  constructor
  · have he := map_projectionX_coord_zero h hb (op).lift
    rw [operators_lift] at he
    exact DFunLike.congr_fun (congrArg Units.val he) z
  · change (op).lift (coordinateEquiv o h q hb (of (ofAdd (b.coord 1)))) z = (op).F.val z
    rw [coordinateEquiv_of, Operators.lift_Z]
    simp [characterCoordinates_apply]

/-- A selected ray step is the corresponding cyclic connection step
shifted by one period at infinity. -/
@[simp] theorem rayModule_step (s : ∀ l : J, Fin (r l.1 l.2 + 1)) (l : J) (n : ℤ) :
    (E.rayModule h hb hx hy s).step l n =
      E.step l.1 l.2 (n + if l.1 = 0 then 0 else (m l.1 l.2 : ℤ)) (s l) := by
  rw [step_eq_expansionStep]
  rfl

/-- Identification with the rows of the two split formal charts in
every degree and at every flag position. Degree zero uses one extra
period at infinity, while the compensating cut recovers the input. -/
theorem rayModule_step_eq_cutRow (s : ∀ l : J, Fin (r l.1 l.2 + 1)) (l : J) (n : ℤ) :
    (E.rayModule h hb hx hy s).step l n =
      CyclicEndFlag.cutRow R (fun i j ↦ (E.factor i j).flag) E.decomp
        (fun i j ↦ s ⟨i, j⟩) l (n + if l.1 = 0 then 0 else (m l.1 l.2 : ℤ)) := by
  rw [rayModule_step, cutRow_eq_step]

end QPainleve.ToricQConnection.CyclicConnection
