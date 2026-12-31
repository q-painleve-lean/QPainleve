/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Span
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Equivariance of the two opposite rows of the gluing

In the chosen ray basis the first coordinate acts within each vertex.
The transverse coordinate shifts all vertex indices. The positive and
negative half-lines therefore give rows at the two transverse rays.
-/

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

/-- Only the transverse degree matters for the action on vertex spans. -/
theorem of_smul_gluing_vertexSpan (n : Dual ℤ N) (S : Set ℤ) :
    α (of (ofAdd n)) • P S = P ((n w + ·) '' S) := by
  rw [of_smul_eq_ordered (α) hm, Equiv.apply_symm_apply]
  have hx (T : Set ℤ) : (p).X • P T = P T := by
    change (P T).map (p).X.val = P T
    rw [gluingOperators_X_val]
    exact map_gluingCoordinate_vertexSpan q l r U.val hu hv (MulAction.surjective U) T
  have hf : (p).F ^ n w • P S = P ((n w + ·) '' S) :=
    map_gluingOperators_F_zpow_vertexSpan q l r U hu hv (n w) S
  rw [hf]
  exact MulAction.mem_fixedBy_zpow (g := (p).X) (hx _) _

/-- The right half-lines form an equivariant row on the transverse ray. -/
theorem isRayEquivariant_gluing_Ici :
    IsRayEquivariant (α) (w) (fun i ↦ P (Set.Ici i)) := by
  rw [isRayEquivariant_def]
  intro n i
  rw [of_smul_gluing_vertexSpan, add_comm i]
  exact congrArg P ((OrderIso.addLeft (n w)).image_Ici i)

/-- The left half-lines, indexed in reverse order, give the opposite row. -/
theorem isRayEquivariant_gluing_Iic :
    IsRayEquivariant (α) (-(w)) (fun i ↦ P (Set.Iic (-i))) := by
  rw [isRayEquivariant_def]
  intro n i
  rw [of_smul_gluing_vertexSpan, map_neg, neg_add_rev, neg_neg]
  exact congrArg P ((OrderIso.addLeft (n w)).image_Iic (-i))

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

/-- Adjoining the image of an invariant submodule at the endpoint of the
positive half-line preserves equivariance. -/
theorem isRayEquivariant_gluing_Ici_sup_map {A : Submodule R H} (ha : A.map U.val = A) :
    IsRayEquivariant (α) (w) (fun i ↦ P (Set.Ici (i + 1)) ⊔ A.map (ι i)) := by
  rw [isRayEquivariant_def]
  intro n i
  rw [smul_sup', of_smul_gluing_vertexSpan,
    of_smul_map_gluing_vertex o h hm q l r U hu hv ha,
    Set.image_const_add_Ici, ← add_assoc, add_comm (n w) i]

/-- Adjoining the image of an invariant submodule at the endpoint of the
negative half-line preserves equivariance. -/
theorem isRayEquivariant_gluing_Iic_sup_map {A : Submodule R H} (ha : A.map U.val = A) :
    IsRayEquivariant (α) (-(w)) (fun i ↦ P (Set.Iic (-i - 1)) ⊔ A.map (ι (-i))) := by
  rw [isRayEquivariant_def]
  intro n i
  rw [smul_sup', of_smul_gluing_vertexSpan,
    of_smul_map_gluing_vertex o h hm q l r U hu hv ha,
    Set.image_const_add_Iic, ← add_sub_assoc, map_neg, neg_add, neg_neg, add_comm (n w) (-i)]

end Orientation
