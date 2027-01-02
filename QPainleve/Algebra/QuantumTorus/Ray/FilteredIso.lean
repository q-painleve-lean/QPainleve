/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange
public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Hom
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# Descending a filtered intertwining isomorphism

The indexing family can include all the intermediate stages on all
marked rays. Testing the image of one step per family member suffices.
The chosen degrees need not agree, even on a single ray.
-/

public section

open scoped TensorProduct
open Module TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W V : Type*} [CommRing R] {q : Rˣ}
    [AddCommMonoid W] [Module R W] [AddCommMonoid V] [Module R V]
    {α : OrientedTorus o h q →ₐ[R] Module.End R W}
    {β : OrientedTorus o h q →ₐ[R] Module.End R V}
    {ι : Type*} {w : ι → N} (hw : ∀ i, IsPrimitive (w i))
    {P : ι → ℤ → Submodule R W} {Q : ι → ℤ → Submodule R V}
    (hP : ∀ i, IsRayEquivariant α (w i) (P i))
    (hQ : ∀ i, IsRayEquivariant β (w i) (Q i))
    {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

include hw hP hQ

/-- An isomorphism upstairs descends to a unique filtered isomorphism
on the original torus representations precisely when it respects the
coactions, intertwines the extended actions and matches one cut for
each equivariant row. -/
theorem existsUnique_filteredIso_baseChange_iff (g : S ⊗[R] W ≃ₗ[S] S ⊗[R] V) :
    (∃! f : W ≃ₗ[R] V, f.baseChange R S W V = g ∧
      (∀ a, Function.Semiconj f (α a) (β a)) ∧ ∀ i n, (P i n).map f.toLinearMap = Q i n) ↔
    (ModuleDescent.baseChange R S W).CompatibleHom (ModuleDescent.baseChange R S V) g.toLinearMap ∧
      (∀ z, Function.Semiconj g (baseChangeAction α S z) (baseChangeAction β S z)) ∧
      ∀ i, ∃ n, ((P i n).baseChange S).map g.toLinearMap = (Q i n).baseChange S := by
  constructor
  · rintro ⟨f, ⟨rfl, hf, he⟩, _⟩
    refine ⟨ModuleDescent.compatibleHom_baseChange S f.toLinearMap,
      intertwines_baseChangeAction α S β f.toLinearMap hf, fun i ↦ ⟨0, ?_⟩⟩
    rw [LinearEquiv.coe_baseChange, ← Submodule.baseChange_map, he]
  · rintro ⟨hg, hi, he⟩
    obtain ⟨f, rfl, hu⟩ := hg.existsUnique_linearEquiv_baseChange_eq
    have hf : ∀ a, Function.Semiconj f (α a) (β a) :=
      (CentralBaseChange.intertwines_baseChangeAction_iff R S α β
        LinearMap.baseChange_injective (e := f.toLinearMap)).mp fun z ↦ by
        rw [← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap]
        simpa only [baseChangeAction_def, TwistedMonoidAlgebra.baseChangeAction_def,
          AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using
          hi (TwistedMonoidAlgebra.baseChange _ _ (fun a b ↦ by
            rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]; rfl) z)
    refine ⟨f, ⟨rfl, hf, fun i ↦ ?_⟩, fun e h ↦ hu e h.1⟩
    let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
    obtain ⟨n, hn⟩ := he i
    rw [LinearEquiv.coe_baseChange, ← Submodule.baseChange_map, Submodule.baseChange_inj] at hn
    exact congrFun (((hP i).map hf).eq_of_apply_eq (hw i) (hQ i) (k := n) hn)

end QPainleve.IntegralTorus
