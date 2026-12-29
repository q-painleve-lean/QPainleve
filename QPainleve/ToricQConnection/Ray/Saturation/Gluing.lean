/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Saturation.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing

/-! # The gluing indices of saturated subrays and quotient rays -/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] {S : Submodule K W}

variable {ι : Type*} (B : ι → LocalizedRay K R W)
    (hS : ∀ i, (B i).IsSaturated S)

local notation "p" => (fun i ↦ LocalizedRay.toTorus (B i))

/-- The quotient gluing index depends only on the images of the local
maps in the quotient. No finiteness of the defects is needed. -/
theorem index_gluingDifference_quotientRay {P : ι → Submodule K W}
    (hp : ∀ i, LinearMap.range (B i).toTorus = P i) :
    (gluingDifference (fun i ↦ (hS i).quotientRay.toTorus)).index =
      (LinearMap.pi fun i ↦ ((P i).map S.mkQ).mkQ).index := by
  simp only [IsSaturated.toTorus_quotientRay]
  refine (index_gluingDifference_mapQ (fun i ↦ (B i).vertexToTorus 0) S).trans ?_
  exact congrArg (fun P : ι → Submodule K W ↦
    (LinearMap.pi fun i ↦ ((P i).map S.mkQ).mkQ).index)
    (funext fun i ↦ by rw [vertexToTorus_zero, hp])

/-- The subray retains the local kernel correction to the gluing index. -/
theorem index_gluingDifference_restrict
    [hk : Module.Finite K (ker (gluingDifference (fun i ↦ (hS i).subray.toTorus)))] :
    (gluingDifference (fun i ↦ (hS i).subray.toTorus)).index =
      diagonalIndex (fun i ↦ LinearMap.range (B i).toTorus) S +
        finrank K (∀ i, ker (B i).toTorus) := by
  let q := fun i ↦ (B i).vertexToTorus 0
  have he : q = (p) := funext fun _ ↦ vertexToTorus_zero _
  let value (f : ∀ i, (B i).vertex 0 →ₗ[K] W) :=
    diagonalIndex (fun i ↦ LinearMap.range (f i)) S + (finrank K (∀ i, ker (f i)) : ℤ)
  have hres : (fun i ↦ (hS i).subray.toTorus) = (fun i ↦ (q i).submoduleComap S) :=
    funext fun i ↦ (hS i).toTorus_subray
  have : Module.Finite K (ker (gluingDifference (fun i ↦ (q i).submoduleComap S))) := by
    rw [← hres]
    exact hk
  rw [hres]
  exact (index_gluingDifference_submoduleComap q S).trans (congrArg value he)

/-- Saturation gives finite defects on both sides and an additive
gluing index, including in the presence of torsion. -/
theorem finite_and_index_gluingDifference_restrict_quotient
    [Module.Finite K (ker (gluingDifference (fun i ↦ (B i).toTorus)))]
    [Module.Finite K ((ι → W) ⧸ range (gluingDifference (fun i ↦ (B i).toTorus)))]
    [Module.Finite K ((∀ i, S ⧸ (LinearMap.range (B i).toTorus).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((LinearMap.range (B i).toTorus).comap S.subtype).mkQ))] :
    let a := gluingDifference (fun i ↦ (hS i).subray.toTorus)
    let c := gluingDifference (fun i ↦ (hS i).quotientRay.toTorus)
    Module.Finite K (ker a) ∧ Module.Finite K ((ι → S) ⧸ range a) ∧
      Module.Finite K (ker c) ∧ Module.Finite K ((ι → W ⧸ S) ⧸ range c) ∧
      (gluingDifference (p)).index = a.index + c.index := by
  let q := fun i ↦ (B i).vertexToTorus 0
  have he : q = (p) := funext fun _ ↦ vertexToTorus_zero _
  have hk : Module.Finite K (ker (gluingDifference q)) := he.symm ▸
    (inferInstance : Module.Finite K (ker (gluingDifference (p))))
  have hc : Module.Finite K ((ι → W) ⧸ range (gluingDifference q)) := by
    rw [he]
    infer_instance
  let test (f : ∀ i, (B i).vertex 0 →ₗ[K] W) :=
    Module.Finite K ((∀ i, S ⧸ (LinearMap.range (f i)).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((LinearMap.range (f i)).comap S.subtype).mkQ))
  have ht : test q := by rw [he]; unfold test; infer_instance
  unfold test at ht
  have := finite_and_index_gluingDifference_submoduleComap_mapQ q S
  dsimp only
  rw [show (fun i ↦ (hS i).subray.toTorus) =
      (fun i ↦ ((B i).vertexToTorus 0).submoduleComap S) from funext fun i ↦
        (hS i).toTorus_subray, show (fun i ↦ (hS i).quotientRay.toTorus) =
      (fun i ↦ (S.comap ((B i).vertexToTorus 0)).mapQ S ((B i).vertexToTorus 0) le_rfl) from
        funext fun i ↦ (hS i).toTorus_quotientRay]
  rw [← he]
  exact this

end QPainleve.ToricQConnection.LocalizedRay
