/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Ray
public import QPainleve.Algebra.QuantumTorus.Gluing.Flag
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity

/-! # Equivariance at every stage of a refined cut -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra
open QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus Units Submodule

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {v : N} {m : Dual ℤ N} (hm : m v = 1)
    {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)
    (U : (End R H)ˣ) {B : (End R K)ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "ι" => vertex V id (· + 1) L D
local notation "P" => vertexSpan V id (· + 1) L D
local notation "p" => gluingOperators q l r U hu hv
local notation "α" => Equiv.symm (rayOperatorEquiv o h q hm) (p)
local notation "w" => o.transverse h m

/-- Translating the image of an invariant submodule transports the
vertex and keeps that submodule. -/
theorem of_smul_map_gluing_vertex {A : Submodule R H} (ha : A.map U.val = A)
    (n : Dual ℤ N) (i : ℤ) :
    α (of (ofAdd n)) • A.map (ι i) = A.map (ι (i + n w)) := by
  rw [of_smul_eq_ordered (α) hm, Equiv.apply_symm_apply]
  have hf : (p).F ^ n w • A.map (ι i) = A.map (ι (i + n w)) := by
    change (A.map (ι i)).map ((p).F ^ n w).val = _
    rw [← Submodule.map_comp]
    exact congrArg (fun f ↦ A.map f)
      (LinearMap.ext (gluingOperators_F_zpow_vertex q l r U hu hv (n w) i))
  have hx (j : ℤ) : (p).X • A.map (ι j) = A.map (ι j) := by
    change (A.map (ι j)).map (p).X.val = _
    have he : (A.map (ι j)).map (p).X.val =
        ((q ^ (-j) : Rˣ) : R) • (A.map U.val).map (ι j) := by
      rw [pointwise_smul_def, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
      exact congrArg (fun f ↦ A.map f)
        (LinearMap.ext (gluingOperators_X_vertex q l r U hu hv j))
    rw [he, ha, smul_eq_self_of_isUnit (q ^ (-j)).isUnit]
  rw [hf]
  exact MulAction.mem_fixedBy_zpow (g := (p).X) (hx _) _

variable {k : ℕ} {c : Fin k → R} {d : Fin k → ℕ}

/-- The refined positive rows are equivariant at every stage, including
steps with prescribed rank zero. -/
theorem isRayEquivariant_gluingIciFlagEquiv
    (hk : ∀ i, (ι i).ker ≤ l.range) (F : {F // IsScalarFlag U.val c d l.range ⊤ F}) (j) :
    IsRayEquivariant (α) (w)
      (fun i ↦ (gluingIciFlagEquiv q l r U.val hu hv c d i (hk i) F).val j) := by
  have ha := F.property.map_eq_self_of_map_last
    (by rw [Submodule.map_top, LinearMap.range_eq_top]; exact MulAction.surjective U) j
  rw [isRayEquivariant_def]
  intro n i
  rw [gluingIciFlagEquiv_apply, gluingIciFlagEquiv_apply, smul_sup',
    of_smul_gluing_vertexSpan, of_smul_map_gluing_vertex o h hm q l r U hu hv ha,
    Set.image_const_add_Ici, ← add_assoc, add_comm (n w) i]

/-- Indexing negative cuts in reverse gives equivariance at the opposite ray. -/
theorem isRayEquivariant_gluingIicFlagEquiv
    (hk : ∀ i, (ι i).ker ≤ r.range) (F : {F // IsScalarFlag U.val c d r.range ⊤ F}) (j) :
    IsRayEquivariant (α) (-(w))
      (fun i ↦ (gluingIicFlagEquiv q l r U.val hu hv c d (-i) (hk (-i)) F).val j) := by
  have ha := F.property.map_eq_self_of_map_last
    (by rw [Submodule.map_top, LinearMap.range_eq_top]; exact MulAction.surjective U) j
  rw [isRayEquivariant_def]
  intro n i
  rw [gluingIicFlagEquiv_apply, gluingIicFlagEquiv_apply, smul_sup',
    of_smul_gluing_vertexSpan, of_smul_map_gluing_vertex o h hm q l r U hu hv ha,
    Set.image_const_add_Iic, ← add_sub_assoc, map_neg, neg_add, neg_neg, add_comm (n w) (-i)]

end Orientation
