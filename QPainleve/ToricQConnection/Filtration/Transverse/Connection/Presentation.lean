/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Equivalence
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Functor
import QPainleve.CategoryTheory.Inserter.Ext

/-!
# Laurent presentation of the transverse connection

The two polynomial lattices only see the projected degrees and the cut.
The complementary character determines the shift. We keep the original
carrier so the recognition test can be applied to a given linear map.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open LaurentPolynomial Multiplicative TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

local instance (X : RayModule.{u, u} o h q v) :
    Module.Finite R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.1

local instance (X : RayModule.{u, u} o h q v) :
    Module.Projective R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.2

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)

local notation "hx" => (
  Module.Dual.isPrimitive_iff_exists_apply_eq_one.mpr
    (Exists.imp (fun _ hw ↦ And.left hw) (o.exists_apply_eq_one_and_intersectionForm_eq h hy)))

local notation "Z(" X ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (action X)))
  (Orientation.projectionX o h q x)
local notation "act(" X ")" => Module.compHom (carrier X)
  (AlgHom.toRingHom (laurentEval (R := R) Z(X)))
local notation "L(" X ")" => transverseLattices (antitone X) (exhaustive X)
  (And.left (Exists.choose_spec (exists_cut X))) hq (equivariant X) hu
  (finite X) (projective X) hx hb c

variable (X : RayModule.{u, u} o h q v)

/-- The Laurent presentation at the given cut, before gluing. The carrier
is definitionally the ray module with Laurent variable `q Zₓ`. -/
@[expose] def transversePresentation : LaurentPresentation.{u, u} q :=
  letI := act(X)
  { carrier := ModuleCat.of R[T;T⁻¹] X.carrier
    lattices := L(X)
    shift := X.action.projectionShift hy
    bijective := X.action.bijective_projectionShift hy }

local notation "P(" X ")" => transversePresentation hq hu hb hy c X

@[simp] theorem transversePresentation_shift_apply (m : X.carrier) :
    P(X).shift m = X.action (of (ofAdd y)) m := by
  let := act(X)
  exact X.action.projectionShift_apply hy m

@[simp] theorem transversePresentation_smul_T_one (m : X.carrier) :
    (T 1 : R[T;T⁻¹]) • (show P(X).carrier from m) = X.action (o.projectionX h q x) m := by
  change laurentEval (R := R) Z(X) (T 1) m = _
  rw [laurentEval_T_one]
  rfl

@[simp] theorem coe_transversePresentation_chart (i : Fin 2) :
    (P(X).lattices.chart i : Set P(X).carrier) =
      if i = 0 then {s | ∀ j, 0 < x (v j) → s ∈ X.step j (c j)}
      else {s | ∀ j, x (v j) < 0 → s ∈ X.step j (c j)} :=
  coe_transverseLattices_chart X.antitone X.exhaustive X.exists_cut.choose_spec.1
    hq X.equivariant hu X.finite X.projective hx hb c i

variable
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

/-- The transverse construction agrees as a relative connection, including
the inverse linearization on the torus, with gluing its Laurent presentation. -/
theorem connection_eq_glue :
    connection hq hu hb hy c hI X = LaurentPresentation.glue q hI P(X) := by
  apply (Inserter.eq_iff_hom_eq (connection_sheaf hq hu hb hy c hI X)).mpr
  have e := connection_iso hq hu hb hy c hI X
  erw [transverseConnection_def] at e
  rw [← RelativeDifferenceConnection.iso_hom, ← RelativeDifferenceConnection.iso_hom,
    LaurentPresentation.glue_iso, e]
  rfl

end QPainleve.IntegralTorus.RayModule
