/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.Data.Set.Function

/-!
# Products of modules, coordinatewise equivalences and increasing unions
-/

public section

/-- Splitting a family of maps along a predicate amounts to taking the
product of the two maps indexed by the complementary subtypes. -/
theorem LinearMap.piEquivPiSubtypeProd_comp_pi {ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) (p : ι → Prop) [DecidablePred p] :
    (LinearEquiv.piEquivPiSubtypeProd R p N).toLinearMap ∘ₗ LinearMap.pi f =
      (LinearMap.pi fun i : Subtype p ↦ f i.val).prod
        (LinearMap.pi fun i : {i // ¬p i} ↦ f i.val) :=
  LinearMap.ext fun x ↦ LinearEquiv.piEquivPiSubtypeProd_apply R p N (LinearMap.pi f x)

namespace LinearEquiv

variable {I R : Type*} [Semiring R] {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Coordinatewise equivalences preserve and reflect vanishing on the prescribed
set of indices. This includes the tails corresponding to regular lattices and their shifts. -/
theorem bijOn_piCongrRight_zero (e : ∀ i, V i ≃ₗ[R] W i) (s : Set I) :
    Set.BijOn (LinearEquiv.piCongrRight e) {x | ∀ i ∈ s, x i = 0} {y | ∀ i ∈ s, y i = 0} := by
  apply Equiv.bijOn_piCongrRight (fun i ↦ (e i).toEquiv) s (fun _ ↦ {0}) (fun _ ↦ {0})
  intro i _
  exact (e i).toEquiv.bijOn fun x ↦ by simp

end LinearEquiv

namespace Submodule

/-- Finite products commute with increasing unions of submodules, including
the empty product. -/
theorem iSup_pi_of_monotone {ι R : Type*} [Finite ι] [Semiring R]
    {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (G : ∀ i, J → Submodule R (V i)) (hm : ∀ i, Monotone (G i)) :
    (⨆ j, Submodule.pi Set.univ fun i ↦ G i j) =
      Submodule.pi Set.univ fun i ↦ ⨆ j, G i j := by
  simp only [← iInf_comap_proj, comap_iSup_of_directed _ (hm _).directed_le]
  exact iSup_iInf_eq_iInf_iSup_of_monotone
    (P := fun j i ↦ (G i j).comap (LinearMap.proj i)) fun _ _ h i ↦ comap_mono (hm i h)

end Submodule
