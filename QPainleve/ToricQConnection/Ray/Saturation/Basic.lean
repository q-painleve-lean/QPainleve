/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.ShortExact

/-!
# Saturation on a common torus space

The different rays can have different parameter actions on the
same underlying vector space. To form the gluing map on a subspace we
keep its ground-field module fixed, and check stability and saturation
separately at each ray.
-/

public noncomputable section

open LinearMap Module Submodule Function

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W]

/-- A torus subspace carries the ray's parameter action and is
closed under division by its normal parameter. -/
structure IsSaturated (D : LocalizedRay K R W) (S : Submodule K W) : Prop where
  /-- Stability under the parameter algebra. -/
  smul_mem : letI := D.torusModule; ∀ (r : R) x, x ∈ S → r • x ∈ S
  /-- Saturation at the parameter. -/
  of_parameter : letI := D.torusModule; ∀ x, D.parameter • x ∈ S → x ∈ S

variable {D : LocalizedRay K R W} {S : Submodule K W}

/-- The same subspace regarded over the local parameter algebra. -/
@[expose] def IsSaturated.submodule (h : D.IsSaturated S) :
    letI := D.torusModule; Submodule R W :=
  letI := D.torusModule
  { S.toAddSubmonoid with smul_mem' := h.smul_mem }

@[simp] theorem IsSaturated.mem_submodule (h : D.IsSaturated S) {x : W} :
    letI := D.torusModule; x ∈ h.submodule ↔ x ∈ S := Iff.rfl

@[simp] theorem IsSaturated.restrictScalars_submodule (h : D.IsSaturated S) :
    letI := D.torusModule
    letI := D.torusTower
    h.submodule.restrictScalars K = S := rfl

namespace IsSaturated

variable (h : D.IsSaturated S)

/-- The saturated subray with the original ground-field subspace as its torus. -/
abbrev subray : LocalizedRay K R S :=
  D.restrict h.submodule h.of_parameter

/-- The complementary ray with the ground-field quotient as its torus. -/
abbrev quotientRay : LocalizedRay K R (W ⧸ S) :=
  D.quotient h.submodule h.of_parameter

theorem toTorus_subray :
    h.subray.toTorus = (D.vertexToTorus 0).submoduleComap S := by
  ext x
  exact (D.coe_toTorus_restrict h.submodule h.of_parameter x).trans
    (congrArg (fun f ↦ f x.val) D.vertexToTorus_zero.symm)

theorem toTorus_quotientRay :
    h.quotientRay.toTorus = (S.comap (D.vertexToTorus 0)).mapQ S (D.vertexToTorus 0) le_rfl := by
  rw [← h.quotientRay.vertexToTorus_zero]
  exact D.vertexToTorus_quotient h.submodule h.of_parameter 0

@[simp↓] theorem coe_toTorus_subray (x : D.intersection S 0) :
    (h.subray.toTorus x : W) = D.toTorus x.val :=
  D.coe_toTorus_restrict h.submodule h.of_parameter x

@[simp↓] theorem toTorus_quotientRay_mk (x : D.vertex 0) :
    h.quotientRay.toTorus (Submodule.Quotient.mk x) = Submodule.Quotient.mk (D.toTorus x) :=
  D.toTorus_quotient_mk h.submodule h.of_parameter x

end IsSaturated

/-- The ray's coefficient action and the inverse of the normal parameter
can be read from any family of operators preserving the subspace. -/
theorem isSaturated_of_invariant {Λ : Type*} {a : Λ → Module.End K W}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) (D : LocalizedRay K R W)
    (hsmul : letI := D.torusModule; ∀ r : R, ∃ l, ∀ x, r • x = a l x)
    (hinv : ∃ l, LeftInverse (a l) D.torusParameter) :
    D.IsSaturated S := by
  let := D.torusModule
  constructor
  · intro r x hx
    obtain ⟨l, hl⟩ := hsmul r
    rw [hl]
    exact hs l hx
  · intro x hx
    obtain ⟨l, hl⟩ := hinv
    have hm : D.torusParameter x ∈ S := by rwa [torusParameter_apply]
    exact hl x ▸ (show a l (D.torusParameter x) ∈ S from hs l hm)

end QPainleve.ToricQConnection.LocalizedRay
