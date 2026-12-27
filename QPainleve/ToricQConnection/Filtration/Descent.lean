/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.RingTheory.Flat.ProjectiveDescent
import QPainleve.LinearAlgebra.TensorProduct.Intersection
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Faithfully flat detection of toric filtration conditions

To test the universal conditions over a ring T, pull the cover back to T.
Only positive windows require comparison with the original intersection.
-/

public section

open TensorProduct Submodule

namespace QPainleve.ToricQConnection

variable {ι R M S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- Descend the window conditions from a cover of the base and a compatible
pure extension of the test ring. -/
theorem WindowCondition.of_baseChange [Finite ι] {T B : Type*}
    [CommRing T] [Algebra R T] [CommRing B] [Algebra R B] [Algebra S B] [Algebra T B]
    [IsScalarTower R S B] [IsScalarTower R T B] (hb : (Algebra.linearMap T B).IsPure)
    {χ : ℤ} {U : ι → Submodule R M}
    (hs : WindowCondition B χ (fun i ↦ (U i).baseChange S)) : WindowCondition T χ U := by
  let e : (S ⊗[R] ↥(⨅ i, U i)) ≃ₗ[S] ↥(⨅ i, (U i).baseChange S) :=
    (Submodule.toBaseChange.toLinearEquiv S (⨅ i, U i)).trans
      (LinearEquiv.ofEq _ _ (baseChange_iInf_of_flat S U))
  have hp (h : 0 < χ) : Module.Finite R ↥(⨅ i, U i) ∧ Module.Projective R ↥(⨅ i, U i) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk ↥(⨅ i, U i) p = χ.toNat := by
    have := hs.finite h
    have := hs.projective h
    have := Module.Finite.equiv e.symm
    have := Module.Projective.of_equiv e.symm
    apply Module.finite_projective_rank_of_baseChange (S := S)
    erw [Module.rankAtStalk_eq_of_equiv (N := ↥(⨅ i, (U i).baseChange S)) e]
    exact hs.rank h
  refine ⟨fun h ↦ (hp h).1, fun h ↦ (hp h).2.1, fun h ↦ (hp h).2.2, ?_, ?_, ?_⟩
  · intro h
    apply (isPure_subtype_baseChange_iff (S := S)).mp
    rw [baseChange_iInf_of_flat S]
    exact hs.injective h
  · intro h
    refine le_antisymm (le_iInf fun i ↦ baseChange_mono T (iInf_le _ i)) ?_
    apply iInf_baseChange_le_of_tower hb
    have he := congrArg (Submodule.map
      (AlgebraTensorModule.cancelBaseChange R S B B M).toLinearMap) (hs.comparison h)
    rw [← baseChange_iInf_of_flat S, map_cancelBaseChange_baseChange_baseChange,
      map_cancelBaseChange_iInf_baseChange] at he
    exact he.ge
  · intro h
    apply iInf_baseChange_eq_bot_of_tower hb
    rw [← map_cancelBaseChange_iInf_baseChange (S := S), hs.vanish h, Submodule.map_bot]

universe w z

variable [Fintype ι] {Λ : Type*} {A : Λ → Module.End R M} {wgt : Λ → ι → ℤ}
    {Z : ι → Module.End R M} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
    {P : ι → ℤ → Submodule R M}

/-- A faithfully flat extension detects the step and window conditions, including
the intersection recomputed over every further base. -/
theorem UniversalSteps.of_baseChange {S : Type z} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    (hp : UniversalSteps.{max w z} d (fun i n ↦ (P i n).baseChange S)) :
    UniversalSteps.{w} d P where
  antitone i _ _ h := (baseChange_le_iff (A := S)).mp (hp.antitone i h)
  injective i n := (isPure_subtype_baseChange_iff (S := S)).mp (hp.injective i n)
  exhaustive i := by
    apply baseChange_injective (A := S)
    rw [baseChange_top, baseChange_iSup, hp.exhaustive]
  separated T _ _ i := by
    let : Algebra S (T ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    apply iInf_baseChange_eq_bot_of_tower
      (Module.FaithfullyFlat.isPure_linearMap T (T ⊗[R] S))
    rw [← map_cancelBaseChange_iInf_baseChange (S := S), hp.separated, Submodule.map_bot]
  windows T _ _ u := by
    let : Algebra S (T ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    exact WindowCondition.of_baseChange (Module.FaithfullyFlat.isPure_linearMap T (T ⊗[R] S))
      (hp.windows (T ⊗[R] S) u)

/-- The filtration conditions can be checked after one faithfully flat extension.
The module, operators and filtration steps are given over the original ring. -/
theorem HasToricFiltration.of_baseChange {S : Type z} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    (hp : HasToricFiltration.{max w z} (fun l ↦ (A l).baseChange S) wgt
      (fun i ↦ (Z i).baseChange S) d (Units.map (algebraMap R S) q)
      (fun i ↦ Units.map (algebraMap R S) (t i)) (fun i n ↦ (P i n).baseChange S)) :
    HasToricFiltration.{w} A wgt Z d q t P where
  toUniversalSteps := UniversalSteps.of_baseChange (S := S) hp.toUniversalSteps
  homogeneous l i n := by
    apply baseChange_injective (A := S)
    rw [baseChange_map, hp.homogeneous]
  scalar i n x hx := by
    apply (one_tmul_mem_baseChange_iff (A := S) _ _).mp
    have hs := hp.scalar i n ((1 : S) ⊗ₜ[R] x)
      ((one_tmul_mem_baseChange_iff _ _).mpr hx)
    rw [← map_zpow, ← map_mul, Units.coe_map, LinearMap.baseChange_tmul] at hs
    erw [algebraMap_smul S] at hs
    rwa [tmul_sub, tmul_smul]

end QPainleve.ToricQConnection
