/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-!
# Intersections on a submodule and stability via perfect gluing

Restrict the local steps to a submodule of the common module by inverse
image. For any choice of distinguished triangle realizing gluing on the
submodule, its fibre has Euler characteristic the induced diagonal index.
Stability requires these fibres to be perfect in addition to the sign test.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap

universe u v w

namespace Submodule

section

variable {ι : Type v} {W : Type u} {K : Type*} [Ring K]
    [AddCommGroup W] [Module K W]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} K)]
    (P : ι → Submodule K W) (S : Submodule K W)

local notation "L" T:arg => fun i ↦ Submodule.comap (Submodule.subtype T) (P i)

variable {U : DerivedCategory (ModuleCat.{max u v} K)}
    {g : U ⟶ (singleFunctor (ModuleCat.{max u v} K) 0).obj
      (ModuleCat.of K (S × ∀ i, (P i).comap S.subtype))}
    {δ : (singleFunctor (ModuleCat.{max u v} K) 0).obj (ModuleCat.of K (ι → S)) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g ((singleFunctor (ModuleCat.{max u v} K) 0).map
      (ModuleCat.ofHom (gluingDifference fun i ↦ ((P i).comap S.subtype).subtype))) δ ∈
      distTriang _)

include hT

theorem homologyEulerChar_gluing_eq_diagonalIndex [Nontrivial K] :
    homologyEulerChar U = diagonalIndex P S := by
  rw [diagonalIndex_def, homologyEulerChar_gluingDifference (fun i ↦ ((L S) i).subtype) hT,
    index_gluingDifference_of_injective _ (fun _ ↦ injective_subtype _)]
  exact congrArg (fun Q : ι → Submodule K S ↦
    (LinearMap.pi fun i ↦ (Q i).mkQ).index) (funext fun i ↦ range_subtype _)

theorem isPerfect_gluing_iff [IsSemisimpleRing K] :
    IsPerfect K U ↔ Module.Finite K (ker (LinearMap.pi fun i ↦ ((L S) i).mkQ)) ∧
      Module.Finite K ((∀ i, S ⧸ (L S) i) ⧸
        LinearMap.range (LinearMap.pi fun i ↦ ((L S) i).mkQ)) := by
  have h :=
    isPerfect_gluingDifference_iff_of_injective (fun i ↦ ((L S) i).subtype)
      hT (fun _ ↦ injective_subtype _)
  exact h.trans (iff_of_eq (congrArg (fun Q : ι → Submodule K S ↦
    Module.Finite K (ker (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
      Module.Finite K ((∀ i, S ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ)))
      (funext fun i ↦ range_subtype _)))

end

variable {ι : Type v} {W : Type u} {K : Type*} [DivisionRing K]
    [AddCommGroup W] [Module K W]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} K)] (P : ι → Submodule K W)

local notation "L" T:arg => fun i ↦ Submodule.comap (Submodule.subtype T) (P i)
local notation "G" T:arg => LinearMap.gluingDifference fun i ↦ Submodule.subtype ((L T) i)
local notation "A" => singleFunctor (ModuleCat K) 0

/-- Stability is equivalent to perfectness and the Euler sign on the
gluing fibre of every proper nonzero invariant submodule. The test works
for any choice of fibre triangle. -/
theorem isIndexStable_iff_perfect_gluing {Λ : Type*} (B : Λ → Module.End K W) :
    IsIndexStable B P ↔
      ∀ S : Submodule K W, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (B l).invtSubmodule) →
      ∀ (U : DerivedCategory (ModuleCat.{max u v} K))
        (g : U ⟶ (A).obj (ModuleCat.of K (S × ∀ i, (L S) i)))
        (δ : (A).obj (ModuleCat.of K (ι → S)) ⟶ U⟦(1 : ℤ)⟧),
        Triangle.mk g ((A).map (ModuleCat.ofHom (G S))) δ ∈ distTriang _ →
          IsPerfect K U ∧ homologyEulerChar U ≤ 0 := by
  rw [isIndexStable_iff]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  constructor
  · intro h U g δ hT
    rw [isPerfect_gluing_iff P S hT, homologyEulerChar_gluing_eq_diagonalIndex P S hT]
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intro h
    obtain ⟨U, g, δ, hT⟩ := distinguished_cocone_triangle₁ ((A).map (ModuleCat.ofHom (G S)))
    specialize h U g δ hT
    rw [isPerfect_gluing_iff P S hT, homologyEulerChar_gluing_eq_diagonalIndex P S hT] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

end Submodule
