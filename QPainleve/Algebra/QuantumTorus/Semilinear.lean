/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # A torus action from a semilinear automorphism and an eigenvector acting invertibly -/

public section

namespace QPainleve.IntegralTorus.Operators

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : Rˣ} {σ : A →+* A}

/-- A bijective semilinear operator and a coordinate acting invertibly
satisfying `σ(z) = q z` determine the two torus operators. -/
theorem existsUnique_of_semilinear (z : A) (hz : σ z = algebraMap R A q * z)
    (hσ : ∀ r, σ (algebraMap R A r) = algebraMap R A r)
    (F : M →ₛₗ[σ] M) (hF : Function.Bijective F)
    (hxbij : Function.Bijective (fun x : M ↦ z • x)) :
    ∃! p : Operators q (Module.End R M), (∀ x, p.X.val x = z • x) ∧
      ∀ x, p.F.val x = F x := by
  let G := F.restrictScalarsₛₗ (τ := RingHom.id R) hσ
  have he : ⇑G = ⇑F := LinearMap.coe_restrictScalarsₛₗ _ _
  have hu : IsUnit G := (Module.End.isUnit_iff G).mpr (he ▸ hF)
  have hx' : IsUnit (Algebra.lsmul R R M z) := (Module.End.isUnit_iff _).mpr hxbij
  let X := hx'.unit
  have hx (x) : X.val x = z • x := DFunLike.congr_fun hx'.unit_spec x
  have hg (x) : hu.unit.val x = F x := by rw [hu.unit_spec, he]
  have hr : hu.unit * X = Units.map (algebraMap R (Module.End R M)) q * X * hu.unit := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    change hu.unit.val (X.val x) =
      algebraMap R (Module.End R M) q (X.val (hu.unit.val x))
    rw [hg, hx, map_smulₛₗ, hz, mul_smul, algebraMap_smul, Module.algebraMap_end_apply, hx, hg]
  refine ⟨⟨X, hu.unit, hr⟩, ⟨hx, hg⟩, fun p hp ↦ ?_⟩
  exact Operators.ext (Units.ext (LinearMap.ext fun x ↦ (hp.1 x).trans (hx x).symm))
    (Units.ext (LinearMap.ext fun x ↦ (hp.2 x).trans (hg x).symm))

end QPainleve.IntegralTorus.Operators
