/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Prod

/-! # Graphs in the quotient Grassmannian -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian TensorProduct

namespace Module.Grassmannian

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {r : ℕ} [Module.Finite R V] [Module.Projective R V]
    (hv : ∀ p, rankAtStalk (R := R) V p = r) (D : W →ₗ[R] V)

/-- The graph x = D y, in the order V × W, as a subbundle of corank r. -/
def graphRight : G(r, V × W; R) :=
  ofSurjective (LinearMap.id.coprod (-D))
    (LinearMap.surjective_coprod_of_surjective_left (-D) Function.surjective_id) hv

theorem toSubmodule_graphRight :
    (graphRight hv D).toSubmodule = ker (LinearMap.id.coprod (-D)) := by
  rw [graphRight, toSubmodule_ofSurjective]

@[simp] theorem mem_graphRight (x : V × W) :
    x ∈ (graphRight hv D).toSubmodule ↔ x.1 = D x.2 := by
  rw [toSubmodule_graphRight, mem_ker]
  simp [← sub_eq_add_neg, sub_eq_zero]

theorem graphRight_injective :
    Function.Injective (graphRight (W := W) hv) := by
  intro D E he
  ext y
  have hx : (D y, y) ∈ (graphRight hv D).toSubmodule := by simp
  rw [he, mem_graphRight] at hx
  exact hx

@[simp] theorem graphRight_inj {E : W →ₗ[R] V} :
    graphRight hv D = graphRight hv E ↔ D = E :=
  (graphRight_injective hv).eq_iff

theorem toSubmodule_graphRight_eq_range :
    (graphRight hv D).toSubmodule = range (D.prod LinearMap.id) := by
  ext x
  rw [mem_graphRight, mem_range]
  simp [Prod.ext_iff, eq_comm]

/-- Extending scalars on a graph gives the graph of the extended map. -/
theorem graphRight_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (TensorProduct.prodRight R S S V W).grassmannianCongr ((graphRight hv D).baseChange S) =
      graphRight (fun p ↦ (rankAtStalk_baseChange p).trans (hv _)) (D.baseChange S) := by
  apply Module.Grassmannian.ext
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_baseChange,
    toSubmodule_graphRight_eq_range, toSubmodule_graphRight_eq_range, ← range_baseChange]
  apply (LinearEquiv.refl S (S ⊗[R] W)).map_range_of_intertwine
  intro x
  simp [baseChange_eq_lTensor, TensorProduct.prodRight_lTensor_prod]

end Module.Grassmannian
