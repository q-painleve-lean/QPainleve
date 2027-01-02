/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.QuantumTorus.Intertwiner.Basic

/-! # Testing intertwiners and preservation of equivariant families on a ray -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M M' : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (b : OrientedTorus o h q →ₐ[R] Module.End R M') (e : M →ₗ[R] M')
    {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "p" => rayOperatorEquiv o h q hm a
local notation "p'" => rayOperatorEquiv o h q hm b
local notation "β" => o.intersectionForm v

/-- The two operators in ray coordinates test intertwiners of the original
actions, including the scalar normalization of the degree-one operator. -/
theorem semiconj_rayOperatorEquiv_iff :
    (∀ x, e ((p).X • x) = (p').X • e x) ∧ (∀ x, e ((p).F • x) = (p').F • e x) ↔
      ∀ z, Function.Semiconj e (a z) (b z) := by
  let E := coordinateEquiv o h q (o.rayBasis_orientation h hm)
  rw [← Operators.semiconj_lift_iff, E.surjective.forall]
  simp only [E, ← rayOperatorEquiv_symm_apply, Equiv.symm_apply_apply]

include hm in
/-- Commuting with the two monomials suffices even for noninvertible intertwiners. -/
theorem intertwines_iff_ray :
    (∀ z, Function.Semiconj e (a z) (b z)) ↔
      Function.Semiconj e (a (of (ofAdd m))) (b (of (ofAdd m))) ∧
      Function.Semiconj e (a (of (ofAdd β))) (b (of (ofAdd β))) := by
  rw [← semiconj_rayOperatorEquiv_iff a b e hm]
  change ((∀ x, e ((p).X.val x) = (p').X.val (e x)) ∧
    (∀ x, e ((p).F.val x) = (p').F.val (e x))) ↔ _
  simp only [rayOperatorEquiv_X, rayOperatorEquiv_F, LinearMap.smul_apply, map_smul,
    (q.isUnit.isSMulRegular M').eq_iff, Function.Semiconj]

variable {a b e} {P : ℤ → Submodule R M} {Q : ℤ → Submodule R M'}

/-- The image of any equivariant sequence under an intertwiner is equivariant. -/
theorem IsRayEquivariant.map (hp : IsRayEquivariant a v P)
    (he : ∀ z, Function.Semiconj e (a z) (b z)) :
    IsRayEquivariant b v (fun i ↦ (P i).map e) := by
  rw [isRayEquivariant_def] at hp ⊢
  intro n i
  rw [← hp n i]
  exact SetLike.coe_injective ((he (of (ofAdd n))).set_image (P i)).symm

include hm in
/-- For equivariant families, equality of all images reduces to equality at zero. -/
theorem IsRayEquivariant.map_eq_iff (hp : IsRayEquivariant a v P)
    (hq : IsRayEquivariant b v Q) (he : ∀ z, Function.Semiconj e (a z) (b z)) :
    (∀ i, (P i).map e = Q i) ↔ (P 0).map e = Q 0 := by
  refine ⟨fun H ↦ H 0, fun h₀ i ↦ ?_⟩
  exact ((hp.map he).eq_zpow_smul b hm i).trans
    ((congrArg (fun L ↦ (p').X ^ i • L) h₀).trans (hq.eq_zpow_smul b hm i).symm)

/-- For an intertwiner, an inclusion on a primitive ray propagates through
the whole chain with a fixed offset between the indexings. -/
theorem IsRayEquivariant.mapsTo_add_iff (hp : IsRayEquivariant a v P)
    (hq : IsRayEquivariant b v Q) (he : ∀ z, Function.Semiconj e (a z) (b z))
    (hu : IsPrimitive v) (c d n : ℤ) :
    Set.MapsTo e (P (c + n)) (Q (d + n)) ↔ Set.MapsTo e (P c) (Q d) := by
  change P (c + n) ≤ (Q (d + n)).comap e ↔ P c ≤ (Q d).comap e
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_le_iff_le_comap]
  exact ((hp.map he).le_iff_add_of_equivariant hu hq c d n).symm

end QPainleve.IntegralTorus
