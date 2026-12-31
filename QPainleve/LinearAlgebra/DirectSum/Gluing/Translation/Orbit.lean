/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Basic
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Presentation
import QPainleve.LinearAlgebra.DirectSum.Gluing.Assemble
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Order.SuccPred.Int

/-!
# Gluing the integer translates of a submodule

Each vertex is a copy of `H`. Two consecutive copies are joined along
`H ⊓ F • H`, by inclusion on the left and by shifting back on the right.
The comparison with the ambient module is defined without any generation
assumption. Its injectivity can be tested at just one cut.
-/

public noncomputable section

open scoped Pointwise
open Module LinearMap.GeneralLinearGroup Set Submodule Order

open QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace Submodule

section

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (H : Submodule R M) (F : (End R M)ˣ)

/-- The right leg of the overlap, expressed in the coordinates of the next copy. -/
def shiftBack : ↥(H ⊓ F • H) →ₗ[R] H :=
  ((toLinearEquiv F).submoduleMap H).symm.toLinearMap.comp (inclusion inf_le_right)

@[simp] theorem coe_shiftBack (x : ↥(H ⊓ F • H)) :
    (shiftBack H F x).val = F⁻¹ • x.val := by rfl

/-- Both overlap legs are injective, including the leg expressed in shifted coordinates. -/
theorem shiftBack_injective : Function.Injective (shiftBack H F) :=
  ((toLinearEquiv F).submoduleMap H).symm.injective.comp
    (Submodule.inclusion_injective inf_le_right)

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (H : Submodule R M) (F : (End R M)ˣ)

local notation "K" => H ⊓ F • H
local notation "l" => Submodule.inclusion (inf_le_left : K ≤ H)
local notation "r" => shiftBack H F
local notation "V" => (fun _ : ℤ ↦ (H : Type _))
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V _root_.id (· + 1) L D
local notation "ι" => vertex V _root_.id (· + 1) L D
local notation "B" => vertexSpan V _root_.id (· + 1) L D
local notation "A" => (fun i : ℤ ↦ F ^ i • H)

private def copiesEquiv :
    W ≃ₗ[R] Gluing (fun i ↦ ↥(A i)) _root_.id (· + 1)
      (fun i ↦ Submodule.inclusion (inf_le_left : A i ⊓ A (i + 1) ≤ A i))
      (fun i ↦ Submodule.inclusion (inf_le_right : A i ⊓ A (i + 1) ≤ A (i + 1))) :=
  equivOfSubmodules V _root_.id (· + 1) L D A
    (fun i ↦ (toLinearEquiv (F ^ i)).ofSubmodules H (A i) rfl)
    (by
      intro i x
      change F ^ i • x.val = F ^ (i + 1) • F⁻¹ • x.val
      rw [zpow_add_one, mul_smul, smul_inv_smul])
    (by
      intro i y hy
      have h : F ^ i • (K) = A i ⊓ A (i + 1) := by
        change _ = _ ⊓ F ^ (i + 1) • H
        rw [zpow_add_one, mul_smul]
        exact map_inf _ (toLinearEquiv (F ^ i)).injective
      replace hy : y ∈ F ^ i • (K) := h.ge hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩)

local notation "ρ" => MonoidHom.comp (Units.coeHom (End R M)) (zpowersHom _ F)

private theorem orbit_compatible (x : ↥(K)) :
    H.subtype (l x) = ρ (Multiplicative.ofAdd (1 : ℤ)) (H.subtype (r x)) := by
  change x.val = F ^ (1 : ℤ) • (r x).val
  rw [coe_shiftBack, zpow_one, smul_inv_smul]

/-- Send the copy at `i` to the translate by `F ^ i`. -/
def assembleOrbit : W →ₗ[R] M :=
  liftEquivariant (1 : ℤ) l r (ρ) H.subtype (orbit_compatible H F)

local notation "π" => assembleOrbit H F

@[simp] theorem assembleOrbit_vertex (i : ℤ) (x : H) :
    π (ι i x) = F ^ i • x.val :=
  liftEquivariant_vertex (1 : ℤ) l r (ρ) H.subtype (orbit_compatible H F) i x

@[simp] theorem assembleOrbit_translate (i : ℤ) (z : W) :
    π (translate (1 : ℤ) l r i z) = F ^ i • π z :=
  liftEquivariant_translate (1 : ℤ) l r (ρ) H.subtype (orbit_compatible H F) i z

/-- A map extending the inclusion at zero and commuting with the one-step
translation agrees with assembly everywhere. -/
theorem eq_assembleOrbit_of_semiconj (g : W →ₗ[R] M)
    (hf : Function.Semiconj g (translate (1 : ℤ) l r 1) F.val)
    (hg : ∀ x : H, g (ι 0 x) = x.val) : g = π :=
  eq_liftEquivariant_of_semiconj 1 l r F H.subtype (orbit_compatible H F) g hf hg

private theorem assembleOrbit_eq_comp :
    π = (assemble A _root_.id (· + 1)).comp (copiesEquiv H F).toLinearMap := by
  apply QPainleve.DirectSum.Gluing.hom_ext
  intro i x
  rw [assembleOrbit_vertex, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, copiesEquiv,
    equivOfSubmodules_vertex, assemble_vertex]
  rfl

/-- The selected copies map onto the sum of their translates. -/
theorem map_assembleOrbit_vertexSpan (S : Set ℤ) :
    (B S).map (π) = ⨆ i ∈ S, F ^ i • H := by
  rw [assembleOrbit_eq_comp, Submodule.map_comp, copiesEquiv, map_equivOfSubmodules_vertexSpan,
    map_assemble_vertexSpan]

/-- Every edge maps onto the corresponding translated intersection. -/
theorem map_assembleOrbit_range_edge (i : ℤ) :
    (edge V _root_.id (· + 1) L D i).range.map (π) = F ^ i • H ⊓ F ^ (i + 1) • H := by
  rw [assembleOrbit_eq_comp, Submodule.map_comp, copiesEquiv, map_equivOfSubmodules_range_edge,
    map_assemble_range_edge]
  rfl

/-- The assembly map has image the sum of all translates. -/
theorem range_assembleOrbit : (π).range = ⨆ i : ℤ, F ^ i • H := by
  rw [assembleOrbit_eq_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    range_assemble]

/-- The relations are generated by the overlaps exactly when the first positive translate
meets the entire nonpositive tail inside the vertex at zero. -/
theorem injective_assembleOrbit_iff :
    Function.Injective (π) ↔ (⨆ k ∈ Iic (0 : ℤ), F ^ k • H) ⊓ F • H ≤ H := by
  rw [assembleOrbit_eq_comp]
  refine (EquivLike.injective_comp (copiesEquiv H F) (assemble A _root_.id (· + 1))).trans ?_
  constructor
  · intro h
    have e := biSup_inf_biSup_le_of_injective_assemble A _root_.id (· + 1)
      (fun j ↦ wcovBy_succ j) h (Set.Subset.refl (Iic 0)) (singleton_subset_iff.mpr
        (show (1 : ℤ) ∈ Ici 0 by decide))
    simpa only [iSup_singleton, zpow_zero, one_smul, zpow_one] using e
  intro h
  refine (injective_assemble_iff A).mpr fun a i _ ↦ ?_
  let f := toLinearEquiv (F ^ (-i))
  rw [← map_le_map_iff_of_injective f.injective, map_inf _ f.injective]
  have e (k : ℤ) : (F ^ k • H).map f.toLinearMap = F ^ (-i + k) • H := by
    rw [zpow_add, mul_smul]
    rfl
  change _ ⊓ (F ^ (i + 1) • H).map f.toLinearMap ≤ (F ^ i • H).map f.toLinearMap
  rw [e, e, neg_add_cancel_left, neg_add_cancel, zpow_zero, one_smul, zpow_one]
  refine le_trans (inf_le_inf ?_ le_rfl) h
  simp only [Submodule.map_iSup, e]
  exact iSup₂_le fun k hk ↦ le_biSup A (show -i + k ∈ Iic 0 from by simpa using hk.2)

end Submodule
