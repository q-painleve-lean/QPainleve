/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Intersection
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Saturation

/-!
# Detecting index-one stability on all subdiagrams with perfect gluing

When the invariant intersections have finite defects, every destabilizing
submodule gives a perfect gluing fibre. Conversely, monic subdiagrams with
smaller local steps can only decrease the Euler characteristic.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap

universe u v w

namespace Submodule

variable {ι : Type v} {W : Type u} {K : Type*} [DivisionRing K]
    [AddCommGroup W] [Module K W]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} K)] {P : ι → Submodule K W}
    {Λ : Type*} {B : Λ → Module.End K W}

local notation "L" T:arg => fun i ↦ Submodule.comap (Submodule.subtype T) (P i)
local notation "A" => singleFunctor (ModuleCat K) 0

/-- Stability at index one is detected by the sign of the Euler characteristic
on all proper subdiagrams with perfect gluing. A subdiagram can be proper
even if its common vertex is the whole ambient module. -/
theorem isIndexStable_iff_forall_perfect_subdiagram
    (hi : (LinearMap.pi fun i ↦ (P i).mkQ).index = 1)
    (hfin : ∀ S : Submodule K W, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (B l).invtSubmodule) →
      Module.Finite K ((∀ i, S ⧸ (L S) i) ⧸
        LinearMap.range (LinearMap.pi fun i ↦ ((L S) i).mkQ))) :
    IsIndexStable B P ↔
      ∀ (S : Submodule K W) (T : ι → Submodule K S), (∀ l, S ∈ (B l).invtSubmodule) →
        T ≤ (L S) → (S ≠ ⊤ ∨ T ≠ (L S)) →
      ∀ (U : DerivedCategory (ModuleCat.{max u v} K))
        (g : U ⟶ (A).obj (ModuleCat.of K (S × ∀ i, T i)))
        (δ : (A).obj (ModuleCat.of K (ι → S)) ⟶ U⟦(1 : ℤ)⟧),
        Triangle.mk g ((A).map (ModuleCat.ofHom
          (gluingDifference fun i ↦ (T i).subtype))) δ ∈ distTriang _ →
        IsPerfect K U → homologyEulerChar U ≤ 0 := by
  constructor
  · intro hs S T hv h hproper U g δ hT hU
    let p i := (T i).subtype
    have := ((isPerfect_gluingDifference_iff p hT).mp hU).2
    have hS : ∀ l, LinearMap.range S.subtype ∈ (B l).invtSubmodule := by
      rwa [range_subtype]
    have hT' : (fun i ↦ LinearMap.range (p i)) = T := funext fun _ ↦ range_subtype _
    rw [homologyEulerChar_gluingDifference p hT]
    apply le_of_not_gt
    rw [hs.index_gluingDifference_pos_iff S.injective_subtype hS
      (show (fun i ↦ LinearMap.range (p i)) ≤ L S by rwa [hT'])
      (fun i ↦ (T i).injective_subtype) hi, hT']
    rintro ⟨h₁, h₂⟩
    exact hproper.elim (fun h ↦ h (S.range_subtype.symm.trans (range_eq_top.mpr h₁)))
      (fun h ↦ h h₂)
  · intro h
    rw [isIndexStable_iff_perfect_gluing P B]
    intro S hb ht hv U g δ hT
    have hk := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos
      (show 0 < (LinearMap.pi fun i ↦ (P i).mkQ).index by omega))
    have hU := (isPerfect_gluing_iff P S hT).mpr
      ⟨finiteDimensional_ker_pi_mkQ_comap P S.injective_subtype, hfin S hb ht hv⟩
    exact ⟨hU, h S (L S) hv le_rfl (.inl ht) U g δ hT hU⟩

end Submodule
