/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.QuantumTorus.Intertwiner
import TauCeti.Algebra.Module.Submodule.Pointwise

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

include hm in
/-- Commuting with the two monomials suffices even for noninvertible intertwiners. -/
theorem intertwines_iff_ray :
    (∀ z, Function.Semiconj e (a z) (b z)) ↔
      Function.Semiconj e (a (of (ofAdd m))) (b (of (ofAdd m))) ∧
      Function.Semiconj e (a (of (ofAdd β))) (b (of (ofAdd β))) := by
  refine ⟨fun H ↦ ⟨H _, H _⟩, ?_⟩
  rintro ⟨hx, hf⟩
  have hu (x : M) : e ((p).X • x) = (p').X • e x := by
    change e ((p).X.val x) = (p').X.val (e x)
    rw [rayOperatorEquiv_X, rayOperatorEquiv_X, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx x]
  have hv (x : M) : e ((p).F • x) = (p').F • e x := by
    change e ((p).F.val x) = (p').F.val (e x)
    rw [rayOperatorEquiv_F, rayOperatorEquiv_F, hf x]
  have H := (Operators.semiconj_lift_iff (p) (p') e).mpr ⟨hu, hv⟩
  intro z
  have hz := H (coordinateEquiv o h q (o.rayBasis_orientation h hm) z)
  rwa [← rayOperatorEquiv_symm_apply, ← rayOperatorEquiv_symm_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hz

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
  obtain ⟨l, hl⟩ := isPrimitive_def.mp hu
  have hn : (n • l) v = n := by simp [hl]
  have hi := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd (n • l))).map b
  change P (c + n) ≤ (Q (d + n)).comap e ↔ P c ≤ (Q d).comap e
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_le_iff_le_comap, ← hn,
    ← (isRayEquivariant_def _ _ _).mp (hp.map he) (n • l) c,
    ← (isRayEquivariant_def _ _ _).mp hq (n • l) d]
  exact Submodule.pointwise_smul_le_pointwise_smul_iff (g := hi.unit)

end QPainleve.IntegralTorus
