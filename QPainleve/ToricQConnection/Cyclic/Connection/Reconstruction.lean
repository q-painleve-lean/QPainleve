/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rows
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Module
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Recognition
import QPainleve.Algebra.QuantumTorus.Projection.Coordinates

/-!
# Recovering a cyclic connection from its normalized ray filtrations

The product at a given end is indexed by the corresponding fibre of the
disjoint union of labels. The joint expansion spans the whole product,
including when the fibre is empty.

At the last flag stages, gluing at degree zero on the normalized rows
uses one extra period at infinity. To recover the given connection, we
glue at degree zero at the positive end and minus one period at the
negative end. The comparison on the torus fixes every section.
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
local notation "V(" b ")" => CyclicFactor.carrier (E.factor (b).1 (b).2)
local notation "f(" b ")" => E.expansion (b).1 (b).2
local notation "J" => Σ i, ι i

/-- All components at one end span simultaneously. The predicate may
describe the end either by equality or by excluding the opposite end. -/
theorem span_range_pi_expansion (i : Fin 2) {p : J → Prop}
    (hp : ∀ b, p b ↔ b.1 = i) :
    Submodule.span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun b : Subtype p ↦ V(b.val))
      (fun b ↦ f(b.val)))) = ⊤ := by
  let e : ι i ≃ Subtype p := (Equiv.sigmaSubtype i).symm.trans
    (Equiv.subtypeEquivRight fun b ↦ (hp b).symm)
  let W (b : Subtype p) : Type v := (E.factor b.val.1 b.val.2).carrier
  let g := LinearEquiv.piCongrLeft R⸨X⸩ W e
  apply Submodule.map_injective_of_injective g.symm.injective
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr g.symm.surjective,
    Submodule.map_span, ← Set.range_comp]
  refine Eq.trans ?_ ((span_range_torusExpansionComponents R i (E.decomp i).toLinearMap).trans
    (LinearMap.range_eq_top.mpr (E.decomp i).surjective))
  congr 2
  funext x j
  change E.expansion i j x = torusExpansionComponents R i (E.decomp i).toLinearMap x j
  rw [expansion_apply, torusExpansionComponents_apply]
  rfl

/-- The chart bound is a simultaneous bound on the same fibre of labels. -/
theorem mem_chartRange_iff_forall (i : Fin 2) {p : J → Prop}
    (hp : ∀ b, p b ↔ b.1 = i) (x : H) :
    x ∈ chartRange R M i ↔ ∀ b, p b →
      x ∈ (E.factor b.1 b.2).flag.expansionStep (E.expansion b.1 b.2) 0
        (Fin.last (r b.1 b.2)) := by
  rw [E.mem_chartRange_iff]
  simp only [hp, Sigma.forall, step_eq_expansionStep]
  constructor
  · rintro h _ j rfl
    exact h j
  · exact fun h j ↦ h i j rfl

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

local notation "Y" => rayModule E h hb hx hy lastStage
local notation "cut" => fun l : J ↦ (0 : ℤ) - ite (Sigma.fst l = 0) 0
  (m (Sigma.fst l) (Sigma.snd l) : ℤ)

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

/-- Identification with the rows of the two split formal charts in
every degree and at every flag position. Degree zero uses one extra
period at infinity, while the compensating cut recovers the input. -/
theorem rayModule_step_eq_cutRow (s : ∀ l : J, Fin (r l.1 l.2 + 1)) (l : J) (n : ℤ) :
    (E.rayModule h hb hx hy s).step l n =
      CyclicEndFlag.cutRow R (fun i j ↦ (E.factor i j).flag) E.decomp
        (fun i j ↦ s ⟨i, j⟩) l (n + if l.1 = 0 then 0 else (m l.1 l.2 : ℤ)) := by
  rw [cutRow_eq_step, step_eq_expansionStep]
  rfl

local notation "hc" => Orientation.coord_one_transverse_coord_zero o h hb

variable (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hv : ∀ l, IsPrimitive (ρ l))
    (hn : ∀ l, b.coord 0 (ρ l) ≠ 0)

/-- Gluing the normalized rows at their original chart bounds recovers
the relative difference connection. The comparison is uniquely determined
by the identity on the original torus sections. -/
theorem existsUnique_iso_connection :
    ∃! φ : RayModule.connection hq hv hn hc cut hI Y ≅ E.connection,
      ∀ z, φ.hom.hom.hom.hom.app U z =
        RayModule.connectionSectionsEquiv hq hv hn hc cut hI Y z := by
  apply (RayModule.existsUnique_iso_connection_app_eq_iff hq hv hn hc cut hI Y
    E.connection LinearMap.id).mpr
  refine ⟨⟨fun z ↦ ?_, fun z ↦ ?_⟩, fun i ↦ ?_⟩
  · exact (E.rayModule_action_generators h hb hx hy lastStage z).1
  · exact (E.rayModule_action_generators h hb hx hy lastStage z).2
  · have hs (l : J) := (E.factor l.1 l.2).flag.repr_zero_pos_iff_and_neg_iff (hx l)
    suffices he : chartRange R M i = (if i = 0 then
        {x | ∀ l, 0 < b.coord 0 (ρ l) → x ∈ (Y).step l (cut l)}
        else {x | ∀ l, b.coord 0 (ρ l) < 0 → x ∈ (Y).step l (cut l)}) by
      rw [he]
      exact Set.bijOn_id _
    ext x
    fin_cases i
    · change x ∈ chartRange R M 0 ↔ ∀ l, 0 < b.repr (ρ l) 0 → x ∈ (Y).step l (cut l)
      simp only [rayModule_step_eq_cutRow, sub_add_cancel, cutRow_eq_step, step_eq_expansionStep]
      exact E.mem_chartRange_iff_forall 0 (fun l ↦ (hs l).1) x
    · have hneg : ∀ i : Fin 2, i ≠ 0 ↔ i = 1 := by decide
      change x ∈ chartRange R M 1 ↔ ∀ l, b.repr (ρ l) 0 < 0 → x ∈ (Y).step l (cut l)
      simp only [rayModule_step_eq_cutRow, sub_add_cancel, cutRow_eq_step, step_eq_expansionStep]
      exact E.mem_chartRange_iff_forall 1 (fun l ↦ (hs l).2.trans (hneg _)) x

end QPainleve.ToricQConnection.CyclicConnection
