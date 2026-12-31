/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Recovery
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Opposite

/-!
# Reconstruction from the two transverse rows

Both rows use decreasing indices here. The left tail at `i` consequently
recovers the negative row at `-i`. A missing row can be taken to be constant
at the full module.
-/

public section

open scoped Pointwise
open Module Submodule QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : N} {m : Dual ℤ N} (hm : m v = 1)

section

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {q : Rˣ}
    {a : OrientedTorus o h q →ₐ[R] A} {P Q : ℤ → Submodule R M}

/-- The coordinate preserves every mixed intersection on the transverse rows.
The rows need not be exhaustive or decreasing. -/
theorem X_smul_inf_transverse (hP : IsRayEquivariant a (o.transverse h m) P)
    (hQ : IsRayEquivariant a (-(o.transverse h m)) Q) (i j : ℤ) :
    (rayOperatorEquiv o h q hm a).X • (P i ⊓ Q j) = P i ⊓ Q j := by
  let X := (rayOperatorEquiv o h q hm a).X
  have he : X • (P i ⊓ Q j) = X • P i ⊓ X • Q j :=
    Submodule.map_inf (DistribSMul.toLinearMap R M X) (MulAction.injective X)
  exact he.trans (congrArg₂ (· ⊓ ·)
    (by simpa [X] using hP.X_smul a hm i)
    (by simpa [X] using hQ.X_smul a hm j))

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {a : OrientedTorus o h q →ₐ[R] End R M}
    {P Q : ℤ → Submodule R M}
    (hP : IsRayEquivariant a (o.transverse h m) P)
    (hQ : IsRayEquivariant a (-(o.transverse h m)) Q)

local notation "p" => rayOperatorEquiv o h q hm a
local notation "F" => Operators.F p
local notation "H" => (P 0 ⊓ Q 0 : Submodule R M)
local notation "K" => H ⊓ F • H
local notation "l" => Submodule.inclusion (inf_le_left : K ≤ H)
local notation "r" => shiftBack H F
local notation "V" => (fun _ : ℤ ↦ (H : Type _))
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V _root_.id (· + 1) L D
local notation "ι" => vertex V _root_.id (· + 1) L D
local notation "B" => vertexSpan V _root_.id (· + 1) L D

local notation "T" => Operators.orbitOperators (p) (X_smul_inf_transverse hm hP hQ 0 0)
local notation "α" => Equiv.symm (rayOperatorEquiv o h q hm) (T)

/-- The gluing of the zero intersection is uniquely identified with the original
representation by an intertwiner extending the inclusion at zero. It recovers
both decreasing rows, including the case of an absent transverse ray. -/
theorem existsUnique_gluingEquiv_of_transverse (hp : Antitone P) (hq : Antitone Q)
    (hs : P 1 ⊔ Q 0 = ⊤) (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤) :
    ∃! e : W ≃ₗ[R] M, (∀ x : H, e (ι 0 x) = x.val) ∧
      (∀ z, Function.Semiconj e (α z) (a z)) ∧
      (∀ i, (B (Set.Ici i)).map e.toLinearMap = P i) ∧
      (∀ i, (B (Set.Iic (-i))).map e.toLinearMap = Q i) := by
  let D' := fun i ↦ Q (-i)
  have hD : Monotone D' := fun _ _ hij ↦ hq (neg_le_neg hij)
  have hd : ⨆ i, D' i = ⊤ := ((Equiv.neg ℤ).iSup_comp (g := Q)).trans he'
  have hu (i : ℤ) : F • P i = P (i + 1) := by
    simpa [hm] using hP.F_smul a hm i
  have hv (i : ℤ) : F • D' i = D' (i + 1) := by
    simpa only [D', hm, o.intersectionForm_transverse, map_neg, neg_add] using hQ.F_smul a hm (-i)
  let e := orbitEquivOfOpposite hu hv hp hD hs he hd
  have heq : e.toLinearMap = assembleOrbit H F :=
    orbitEquivOfOpposite_toLinearMap hu hv hp hD hs he hd
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [← LinearEquiv.coe_toLinearMap, heq, assembleOrbit_vertex, zpow_zero, one_smul]
  · intro z
    have hz := (p).semiconj_assembleOrbit (X_smul_inf_transverse hm hP hQ 0 0)
      (coordinateEquiv o h q (o.rayBasis_orientation h hm) z)
    rw [← LinearEquiv.coe_toLinearMap, heq]
    rwa [← rayOperatorEquiv_symm_apply, ← rayOperatorEquiv_symm_apply,
      Equiv.symm_apply_apply] at hz
  · intro i
    rw [heq]
    exact map_assembleOrbit_vertexSpan_Ici_of_opposite hu hv hp hD hs hd i
  · intro i
    rw [heq]
    exact (map_assembleOrbit_vertexSpan_Iic_of_opposite hu hv hp hD hs he (-i)).trans
      (congrArg Q (neg_neg i))
  · rintro g ⟨hg, ht, -⟩
    have hf : Function.Semiconj g (translate (1 : ℤ) l r 1) (F • ·) := by
      change Function.Semiconj g _ (F).val
      rw [← Operators.orbitOperators_F_val (p) (X_smul_inf_transverse hm hP hQ 0 0),
        ← Equiv.apply_symm_apply (rayOperatorEquiv o h q hm) (T),
        rayOperatorEquiv_F, rayOperatorEquiv_F]
      exact ht _
    apply LinearEquiv.toLinearMap_injective
    rw [heq]
    exact eq_assembleOrbit_of_semiconj H F g.toLinearMap hf hg

end Orientation
