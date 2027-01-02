/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Recognition.Basic
import QPainleve.Algebra.QuantumTorus.Projection.Equivariant

/-! # Transporting a ray filtration into prescribed transverse coordinates -/

public section

open Module Submodule TauCeti
open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {B : Operators q (Module.End R M)} {c : ι → ℤ}
    {L : Fin 2 → Set M} {P Q : ι → ℤ → Submodule R M}
variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : ι → N} {x y : Dual ℤ N}

open Multiplicative TwistedMonoidAlgebra

namespace RayModule

variable (X : RayModule o h q v) (e : X.carrier ≃ₗ[R] M)

/-- Transport the filtration to a new module with specified generators and
chart images. The witness to the diagonal condition is transported at its
own cut, independently of the cut defining the two charts. -/
theorem isTransverseFiltration_map
    (hz : Function.Semiconj e (X.action (o.projectionX h q x)) B.X.val)
    (hf : Function.Semiconj e (X.action (of (ofAdd y))) B.F.val)
    (hl : ∀ i, e '' (if i = (0 : Fin 2) then {s | ∀ j, 0 < x (v j) → s ∈ X.step j (c j)}
      else {s | ∀ j, x (v j) < 0 → s ∈ X.step j (c j)}) = L i) :
    IsTransverseFiltration B (x ∘ v) (y ∘ v) c L
      (fun i n ↦ (X.step i n).map e.toLinearMap) := by
  refine ⟨fun i _ _ hle ↦ map_mono (X.antitone i hle), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← Submodule.map_iSup, X.exhaustive, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  · intro i n
    rw [Function.comp_apply, ← projectionX_smul_step (X.equivariant i) x n]
    exact SetLike.coe_injective (hz.set_image (X.step i n)).symm
  · intro i n
    rw [Function.comp_apply, ← (isRayEquivariant_def _ _ _).mp (X.equivariant i) y n]
    exact SetLike.coe_injective (hf.set_image (X.step i n)).symm
  · intro i
    have := X.finite i
    exact Module.Finite.equiv (Subquotient.congr e rfl rfl)
  · intro i
    have := X.projective i
    exact Projective.of_equiv (Subquotient.congr e rfl rfl)
  · obtain ⟨d, hd, hfin, hproj⟩ := X.exists_cut
    refine ⟨d, ?_, ?_⟩
    · let S (Q : ι → ℤ → Submodule R M) := Function.Surjective (filtrationDiagonal Q d)
      change S _
      rw [show (fun i n ↦ (X.step i n).map e.toLinearMap) =
          fun i n ↦ (X.step i n).comap e.symm.toLinearMap from
          funext fun _ ↦ funext fun _ ↦ map_equiv_eq_comap_symm e _]
      unfold S
      rw [filtrationDiagonal_def]
      exact (surjective_pi_mkQ_comap_iff_of_surjective (fun i ↦ X.step i (d i))
        (f := e.symm.toLinearMap) e.symm.surjective).mpr (by rwa [← filtrationDiagonal_def])
    · have hmap := (Submodule.orderIsoMapComap e).map_iInf (fun i ↦ X.step i (d i))
      simp only [orderIsoMapComap_apply] at hmap
      let g := e.ofSubmodules (intersectionStep X.step d)
        (intersectionStep (fun i n ↦ (X.step i n).map e.toLinearMap) d)
        (by rw [intersectionStep_def, intersectionStep_def]; exact hmap)
      exact ⟨Module.Finite.equiv g, Projective.of_equiv g⟩
  · intro i
    rw [← hl i]
    ext m
    obtain ⟨s, rfl⟩ := e.surjective m
    rw [e.injective.mem_set_image]
    split <;> simp only [Function.comp_apply, Set.mem_ofPred_eq, mem_map_equiv,
      LinearEquiv.symm_apply_apply]

end RayModule

end QPainleve.IntegralTorus
