/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import QPainleve.Geometry.Toric.Algebraic.Lattice.Equiv
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv

import TauCeti.Geometry.Toric.Algebraic.Cone.Barycenter
import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ClassGroup

/-!
# Transport of toric fans along integral lattice equivalences

An integral lattice equivalence transports each cone by its real extension and
induces a native `FanEquiv`. This lets fans originally presented in different
lattices be compared in the same lattice.

## Main declarations

* `TauCeti.Toric.Fan.mapEquiv` and `TauCeti.Toric.Fan.mapEquivIso`: transport a fan along an
  integral lattice equivalence together with the induced `FanEquiv`.
* `TauCeti.Toric.Fan.cones_eq_of_subset_of_support_subset` and
  `TauCeti.Toric.Fan.cones_eq_of_isComplete_of_subset`: rigidity of fans with matching support.
* `TauCeti.Toric.FanEquiv.coneEquiv_bot`, `TauCeti.Toric.FanEquiv.mapsTo_coneEquiv`, and
  `TauCeti.Toric.FanEquiv.eq_of_rayEquiv_eq`: cone action and uniqueness of fan equivalences on a
  complete fan.
-/

public noncomputable section

namespace TauCeti.Toric.Fan

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  (Φ : Fan i) (hi' : IsIntegralLattice i') (e : N ≃+ N')

local notation "E" => Φ.lattice.extendEquiv hi' e
local notation "F" => LinearEquiv.toLinearMap (Φ.lattice.extendEquiv hi' e)

/-- The image fan consists of the images of the source cones under the real extension. -/
def mapEquiv : Fan i' where
  lattice := hi'
  cones := PointedCone.map F '' Φ.cones
  finite_cones := Φ.finite_cones.image _
  isToricCone := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (isToricCone_map_equiv_iff (Φ.lattice.extendEquiv_apply_lattice hi' e)).mpr
      (Φ.isToricCone hσ)
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    have hmap : (τ.map (E).symm.toLinearMap).map F = τ := by
      rw [PointedCone.map_map, LinearEquiv.comp_symm, PointedCone.map_id]
    exact ⟨τ.map (E).symm.toLinearMap, Φ.mem_of_isFaceOf hσ
      (PointedCone.IsFaceOf.of_map_injective (E).injective (hmap.symm ▸ hτ)), hmap⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have hmap : (σ ⊓ τ).map F = σ.map F ⊓ τ.map F := by
      apply SetLike.coe_injective
      simp only [PointedCone.coe_map, Submodule.coe_inf]
      exact Set.image_inter (E).injective
    rw [← hmap]
    exact (Φ.inf_isFaceOf_left hσ hτ).map_equiv E

/-- The set of cones of the transported fan is the image of the original set of cones. -/
theorem mapEquiv_cones : (Φ.mapEquiv hi' e).cones = PointedCone.map F '' Φ.cones := (rfl)

/-- A subfan whose support contains that of the ambient fan contains all its cones. -/
theorem cones_eq_of_subset_of_support_subset {Ψ : Fan i} (h : Φ.cones ⊆ Ψ.cones)
    (hs : Ψ.support ⊆ Φ.support) : Φ.cones = Ψ.cones := by
  refine Set.Subset.antisymm h fun σ hσ ↦ ?_
  have ht := Ψ.isToricCone hσ
  have haσ := barycenter_mem Ψ.lattice ht
  obtain ⟨τ, hτ, ha⟩ := Φ.mem_support.mp (hs (Ψ.mem_support.mpr ⟨σ, hσ, haσ⟩))
  have hface := Ψ.inf_isFaceOf_left hσ (h hτ)
  have hle : σ ≤ τ :=
    (eq_of_isFaceOf_of_barycenter_mem Ψ.lattice ht hface ⟨haσ, ha⟩).ge.trans inf_le_right
  exact Φ.mem_of_isFaceOf hτ (Ψ.isFaceOf_of_le (h hτ) hσ hle)

/-- A complete fan contains every cone of any fan that contains all its cones. -/
theorem cones_eq_of_isComplete_of_subset {Ψ : Fan i} (hc : Φ.IsComplete)
    (h : Φ.cones ⊆ Ψ.cones) : Φ.cones = Ψ.cones :=
  Φ.cones_eq_of_subset_of_support_subset h (fun x _ ↦ Φ.mem_support.mpr (Φ.isComplete_iff.mp hc x))

/-- Transporting a complete fan along an integral equivalence gives a complete fan. -/
theorem IsComplete.mapEquiv {Φ : Fan i} (hc : Φ.IsComplete) :
    (Φ.mapEquiv hi' e).IsComplete := by
  rw [isComplete_iff]
  intro x
  obtain ⟨σ, hσ, hx⟩ := Φ.isComplete_iff.mp hc ((Φ.lattice.extendEquiv hi' e).symm x)
  exact ⟨σ.map _, ⟨σ, hσ, rfl⟩, _, hx, LinearEquiv.apply_symm_apply _ _⟩

/-- An integral equivalence induces a fan equivalence onto the transported fan. -/
def mapEquivIso : FanEquiv Φ (Φ.mapEquiv hi' e) where
  latticeEquiv := e
  realEquiv := E
  map_lattice := Φ.lattice.extendEquiv_apply_lattice hi' e
  map_mem σ := by
    rw [mapEquiv_cones]
    constructor
    · rintro ⟨τ, hτ, h⟩
      have h' := congrArg (PointedCone.map (E).symm.toLinearMap) h
      rw [PointedCone.map_map, PointedCone.map_map, LinearEquiv.symm_comp, PointedCone.map_id,
        PointedCone.map_id] at h'
      exact h' ▸ hτ
    · exact Set.mem_image_of_mem _

/-- The integral map of the image fan equivalence is the original lattice equivalence. -/
@[simp]
theorem mapEquivIso_latticeEquiv : (Φ.mapEquivIso hi' e).latticeEquiv = e := (rfl)

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanEquiv

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ)

/-- A fan equivalence sends the zero cone to the zero cone. -/
@[simp]
theorem coneEquiv_bot (hΦ : (⊥ : PointedCone ℝ V) ∈ Φ.cones)
    (hΨ : (⊥ : PointedCone ℝ V') ∈ Ψ.cones) :
    e.coneEquiv ⟨⊥, hΦ⟩ = ⟨⊥, hΨ⟩ := by
  apply Subtype.ext
  rw [e.coneEquiv_apply_coe]
  ext x
  simp [PointedCone.mem_map, eq_comm]

/-- The real map of a fan equivalence sends a cone into its image cone. -/
theorem mapsTo_coneEquiv (σ : Φ.cones) :
    Set.MapsTo e.toFanHom.realMap (σ.val : Set V) (e.coneEquiv σ).val := by
  rw [coneEquiv_apply_coe, toFanHom_realMap]
  exact fun x hx ↦ PointedCone.mem_map.mpr ⟨x, hx, rfl⟩

/-- Fan equivalences from a complete fan are determined by their action on rays. -/
theorem eq_of_rayEquiv_eq (hc : Φ.IsComplete) {f g : FanEquiv Φ Ψ}
    (h : f.rayEquiv = g.rayEquiv) : f = g := by
  apply FanEquiv.ext
  have := Ψ.lattice.free
  let b := Module.Free.chooseBasis ℤ N'
  apply AddEquiv.ext
  intro x
  apply b.ext_elem_iff.mpr
  intro j
  let m := (b.coord j).toAddMonoidHom
  have hm : m.comp f.latticeEquiv.toAddMonoidHom = m.comp g.latticeEquiv.toAddMonoidHom := by
    apply hc.characterDivisor_injective
    funext ρ
    simp only [characterDivisor_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, ← primitiveGenerator_rayEquiv, h]
  exact DFunLike.congr_fun hm x

end TauCeti.Toric.FanEquiv
