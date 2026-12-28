/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import TauCeti.Algebra.Group.Action.Pow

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
  apply (semiconj_iff_of a b e).mpr
  intro n x
  change e (a (of (ofAdd n.toAdd)) x) = b (of (ofAdd n.toAdd)) (e x)
  rw [apply_of_eq_ordered o h q hm a n.toAdd, apply_of_eq_ordered o h q hm b n.toAdd,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  exact (apply_zpow_smul hu _ _).trans (congrArg (fun y ↦ (p').X ^ n.toAdd v • y)
    (apply_zpow_smul hv _ _))

variable {a b e} {P : ℤ → Submodule R M} {Q : ℤ → Submodule R M'}

/-- The image of any equivariant sequence under an intertwiner is equivariant. -/
theorem IsRayEquivariant.map (hp : IsRayEquivariant a v P)
    (he : ∀ z, Function.Semiconj e (a z) (b z)) :
    IsRayEquivariant b v (fun i ↦ (P i).map e) := by
  rw [isRayEquivariant_def] at hp ⊢
  intro n i
  rw [← hp n i]
  change ((P i).map e).map (b (of (ofAdd n))) = ((P i).map (a (of (ofAdd n)))).map e
  rw [← Submodule.map_comp, ← Submodule.map_comp,
    show b (of (ofAdd n)) ∘ₗ e = e ∘ₗ a (of (ofAdd n)) from LinearMap.ext fun x ↦
      (he (of (ofAdd n)) x).symm]

include hm in
/-- For equivariant families, equality of all images reduces to equality at zero. -/
theorem IsRayEquivariant.map_eq_iff (hp : IsRayEquivariant a v P)
    (hq : IsRayEquivariant b v Q) (he : ∀ z, Function.Semiconj e (a z) (b z)) :
    (∀ i, (P i).map e = Q i) ↔ (P 0).map e = Q 0 := by
  refine ⟨fun H ↦ H 0, fun h₀ i ↦ ?_⟩
  exact ((hp.map he).eq_zpow_smul b hm i).trans
    ((congrArg (fun L ↦ (p').X ^ i • L) h₀).trans (hq.eq_zpow_smul b hm i).symm)

end QPainleve.IntegralTorus
