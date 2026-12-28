/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
import QPainleve.LinearAlgebra.TensorProduct.Intersection
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Arbitrary base change of toric filtrations

The intersection after the first extension is compared with the tensor
product only for positive Euler characteristic. A second extension computes
the intersection anew, even for nonflat maps.
-/

public section

open TensorProduct Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Tower

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

namespace QPainleve.ToricQConnection

/-- The canonical scalar extension of a positive window is the window
computed from the extended steps. -/
noncomputable def WindowCondition.comparisonEquiv {χ : ℤ} {U : ι → Submodule R M}
    (hs : WindowCondition S χ U) (h : 0 < χ) :
    (S ⊗[R] ↥(⨅ i, U i)) ≃ₗ[S] ↥(⨅ i, (U i).baseChange S) :=
  ((⨅ i, U i).baseChangeEquivOfInjective ((hs.injective h).lTensor_injective S)).trans
    (LinearEquiv.ofEq _ _ (hs.comparison h))

@[simp] theorem WindowCondition.comparisonEquiv_tmul {χ : ℤ} {U : ι → Submodule R M}
    (hs : WindowCondition S χ U) (h : 0 < χ) (s : S) (x : ↥(⨅ i, U i)) :
    (hs.comparisonEquiv h (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [comparisonEquiv]

/-- Two consecutive scalar extensions satisfy the same window conditions
when both the first and the composite extensions do. -/
theorem WindowCondition.baseChange {χ : ℤ} {U : ι → Submodule R M}
    (hs : WindowCondition S χ U) (ht : WindowCondition T χ U) :
    WindowCondition T χ (fun i ↦ (U i).baseChange S) := by
  have hi := map_injective_of_injective
    (AlgebraTensorModule.cancelBaseChange R S T T M).injective
  constructor
  · intro h
    have := hs.finite h
    exact Module.Finite.equiv (hs.comparisonEquiv h)
  · intro h
    have := hs.projective h
    exact Module.Projective.of_equiv (hs.comparisonEquiv h)
  · intro h p
    have := hs.finite h
    have := hs.projective h
    rw [← Module.rankAtStalk_eq_of_equiv (hs.comparisonEquiv h), Module.rankAtStalk_baseChange]
    exact hs.rank h _
  · intro h
    rw [← hs.comparison h]
    exact isPure_subtype_baseChange S (hs.injective h)
  · intro h
    apply hi
    rw [← hs.comparison h, map_cancelBaseChange_baseChange_baseChange,
      map_cancelBaseChange_iInf_baseChange, ht.comparison h]
  · intro h
    apply hi
    rw [Submodule.map_bot, map_cancelBaseChange_iInf_baseChange, ht.vanish h]

end QPainleve.ToricQConnection

end Tower

namespace QPainleve.ToricQConnection

universe w

/-- The universal separation test includes separation on the original module. -/
theorem UniversalSteps.separated_self
    {R : Type w} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] {d : ι → ℤ} {P : ι → ℤ → Submodule R M}
    (H : UniversalSteps.{w} d P) (i : ι) : ⨅ n, P i n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have he : (1 : R) ⊗ₜ[R] x ∈ ⨅ n, (P i n).baseChange R :=
    (mem_iInf _).mpr fun n ↦ tmul_mem_baseChange_of_mem _ ((mem_iInf _).mp hx n)
  rw [H.separated, Submodule.mem_bot] at he
  simpa using congrArg (TensorProduct.lid R M) he

variable [Fintype ι] {Λ : Type*} {A : Λ → Module.End R M} {wgt : Λ → ι → ℤ}
    {Z : ι → Module.End R M} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
    {P : ι → ℤ → Submodule R M}

/-- The window and step conditions are preserved over every coefficient algebra. -/
theorem UniversalSteps.baseChange (hp : UniversalSteps.{w} d P)
    (S : Type w) [CommRing S] [Algebra R S] :
    UniversalSteps.{w} d (fun i n ↦ (P i n).baseChange S) where
  antitone i _ _ h := baseChange_mono S (hp.antitone i h)
  injective i n := isPure_subtype_baseChange S (hp.injective i n)
  exhaustive i := by rw [← baseChange_iSup, hp.exhaustive, baseChange_top]
  separated T _ _ i := by
    let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    apply map_injective_of_injective (AlgebraTensorModule.cancelBaseChange R S T T M).injective
    rw [Submodule.map_bot, map_cancelBaseChange_iInf_baseChange, hp.separated]
  windows T _ _ u := by
    let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact (hp.windows S u).baseChange (hp.windows T u)

/-- Extend all operators and steps along an arbitrary map of coefficient rings.
The conditions are universal in further extensions of the new base. -/
theorem HasToricFiltration.baseChange (hp : HasToricFiltration.{w} A wgt Z d q t P)
    (S : Type w) [CommRing S] [Algebra R S] :
    HasToricFiltration.{w} (fun l ↦ (A l).baseChange S) wgt (fun i ↦ (Z i).baseChange S) d
      (Units.map (algebraMap R S) q) (fun i ↦ Units.map (algebraMap R S) (t i))
      (fun i n ↦ (P i n).baseChange S) where
  __ := hp.toUniversalSteps.baseChange S
  homogeneous l i n := by rw [← baseChange_map, hp.homogeneous]
  scalar i n x hx := by
    have hs := baseChange_apply_mem_baseChange
      (f := Z i - (↑(t i * q ^ n) : R) • LinearMap.id)
      (Q := P i (n + 1)) (hp.scalar i n) hx
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hs
    rw [← map_zpow, ← map_mul, Units.coe_map]
    erw [algebraMap_smul S]
    exact hs

end QPainleve.ToricQConnection
