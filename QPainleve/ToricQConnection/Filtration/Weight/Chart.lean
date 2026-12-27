/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.ScalarExtension
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Local frames over a faithfully flat cover
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

open TensorProduct

namespace HasWeightFiltration

universe w

/-- On a trivializing cover the coordinate of the boundary evaluation is a unit. -/
theorem isUnit_eval_one {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {V : Type*} [AddCommMonoid V] [Module R V]
    (e : S ≃ₗ[S] S ⊗[R] V) (p : V ≃ₗ[R] R) :
    IsUnit (Module.Dual.baseChange S p.toLinearMap (e 1)) :=
  ((e.trans (LinearEquiv.baseChange R S _ _ p)).trans
    (AlgebraTensorModule.rid R S S)).isUnit_apply_one

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]

/-- A frame only on a faithfully flat cover suffices to check the chart
conditions, including recomputation of windows after further extensions. -/
theorem iff_chart_of_faithfullyFlat {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R} {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}
    {S : Type w} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    (z : ∀ l, S ⊗[R] L l) (hz : ∀ l, span S {z l} = ⊤)
    (t : ι → Sˣ) (ht : ∀ i, Module.Dual.baseChange S (p i) (z (β i)) = (t i : S)) :
    HasWeightFiltration.{w} a wgt β p d q P ↔
      HasToricFiltration.{w} (fun l ↦ (a l).baseChange₂ S (z l)) wgt
        (fun i ↦ (a (β i)).baseChange₂ S (z (β i))) d (Units.map (algebraMap R S) q) t
        (fun i n ↦ (P i n).baseChange S) := by
  refine Iff.trans ⟨fun hp ↦ hp.baseChange S, fun hp ↦ HasWeightFiltration.of_baseChange
    (S := S) hp⟩ ?_
  exact iff_chart _ _ _ _ _ _ _ z hz t ht

variable (a : ∀ l, L l →ₗ[R] Module.End R M) (wgt : Λ → ι → ℤ)
    (β : ι → Λ) (ev : ∀ i, L (β i) ≃ₗ[R] R)
    (d : ι → ℤ) (q : Rˣ) (P : ι → ℤ → Submodule R M)

/-- Every frame over a faithfully flat extension computes the intrinsic predicate.
The boundary units are determined by the frame and the original evaluation maps. -/
theorem iff_of_frame {S : Type w} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (e : ∀ l, S ≃ₗ[S] S ⊗[R] L l) :
    HasWeightFiltration.{w} a wgt β (fun i ↦ (ev i).toLinearMap) d q P ↔
      HasToricFiltration.{w} (fun l ↦ (a l).baseChange₂ S (e l 1)) wgt
        (fun i ↦ (a (β i)).baseChange₂ S (e (β i) 1)) d (Units.map (algebraMap R S) q)
        (fun i ↦ (isUnit_eval_one (e (β i)) (ev i)).unit)
        (fun i n ↦ (P i n).baseChange S) := by
  refine iff_chart_of_faithfullyFlat (fun l ↦ e l 1) (fun l ↦ ?_) _
    (fun i ↦ (isUnit_eval_one (e (β i)) (ev i)).unit_spec.symm)
  exact (e l).span_singleton_apply_eq_top_iff.mpr Ideal.span_singleton_one

end HasWeightFiltration

end QPainleve.ToricQConnection
