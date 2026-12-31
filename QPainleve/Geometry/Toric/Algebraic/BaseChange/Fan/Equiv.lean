/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.Equiv
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Morphism

/-!
# Scheme isomorphisms from fan equivalences over a ring

An equivalence of finite fans induces an isomorphism of the associated toric schemes over any
commutative ring `R`, refining `TauCeti.Toric.FanHom.schemeMap`.

## Main declarations

* `TauCeti.Toric.FanEquiv.schemeIso`: the scheme isomorphism induced by a `FanEquiv`.
* `TauCeti.Toric.FanEquiv.mapsTo_affineChartι` and
  `TauCeti.Toric.FanEquiv.preimage_range_zeroChart`: compatibility with affine cone charts and the
  dense-torus zero-cone chart.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.FanEquiv

universe u

variable {N N' : Type u} {V V' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V] [AddCommGroup V']
  [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- An equivalence of fans induces an isomorphism of their toric schemes over the same ring. -/
noncomputable def schemeIso (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] :
    Φ.finiteFanScheme R ≅ Ψ.finiteFanScheme R where
  hom := e.toFanHom.schemeMap R
  inv := e.symm.toFanHom.schemeMap R
  hom_inv_id := by
    rw [← FanHom.schemeMap_comp, ← toFanHom_trans, self_trans_symm,
      toFanHom_refl, FanHom.schemeMap_id]
  inv_hom_id := by
    rw [← FanHom.schemeMap_comp, ← toFanHom_trans, symm_trans_self,
      toFanHom_refl, FanHom.schemeMap_id]

/-- The forward morphism is the toric morphism of the underlying fan map. -/
@[simp]
theorem schemeIso_hom (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] :
    (e.schemeIso R).hom = e.toFanHom.schemeMap R :=
  (rfl)

/-- The inverse morphism is the toric morphism of the inverse fan map. -/
@[simp]
theorem schemeIso_inv (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] :
    (e.schemeIso R).inv = e.symm.toFanHom.schemeMap R :=
  (rfl)

/-- The toric morphism of a fan equivalence is an isomorphism. -/
instance isIso_schemeMap (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] :
    IsIso (e.toFanHom.schemeMap R) :=
  inferInstanceAs (IsIso (e.schemeIso R).hom)

/-- A fan equivalence and its inverse induce inverse morphisms of schemes. -/
@[reassoc (attr := simp)]
theorem schemeMap_comp_symm (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] :
    e.toFanHom.schemeMap R ≫ e.symm.toFanHom.schemeMap R =
      𝟙 (Φ.finiteFanScheme R) :=
  (e.schemeIso R).hom_inv_id

/-- A fan equivalence carries a cone chart into the chart of the image cone. -/
theorem mapsTo_affineChartι (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R] (σ : Φ.cones) :
    Set.MapsTo (e.toFanHom.schemeMap R) (Set.range (Φ.affineChartι R σ))
      (Set.range (Ψ.affineChartι R (e.coneEquiv σ))) := by
  rintro _ ⟨x, rfl⟩
  rw [← Scheme.Hom.comp_apply, e.toFanHom.affineChartι_comp_schemeMap_of_mapsTo R
    σ (e.coneEquiv σ) (e.mapsTo_coneEquiv σ), Scheme.Hom.comp_apply]
  exact Set.mem_range_self _

private theorem mapsTo_zeroChart (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R]
    (hΦ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (hΨ : (⊥ : PointedCone ℝ V') ∈ Ψ.cones) :
    Set.MapsTo (e.toFanHom.schemeMap R)
      (Set.range (Φ.affineChartι R ⟨⊥, hΦ⟩)) (Set.range (Ψ.affineChartι R ⟨⊥, hΨ⟩)) := by
  rw [← e.coneEquiv_bot hΦ hΨ]
  exact e.mapsTo_affineChartι R _

/-- A fan equivalence identifies the preimage of the zero-cone chart. -/
theorem preimage_range_zeroChart (e : FanEquiv Φ Ψ) (R : Type u) [CommRing R]
    (hΦ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (hΨ : (⊥ : PointedCone ℝ V') ∈ Ψ.cones) :
    e.toFanHom.schemeMap R ⁻¹' Set.range (Ψ.affineChartι R ⟨⊥, hΨ⟩) =
      Set.range (Φ.affineChartι R ⟨⊥, hΦ⟩) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (e.mapsTo_zeroChart R hΦ hΨ)
  simpa only [← Scheme.Hom.comp_apply, schemeMap_comp_symm, Scheme.Hom.id_base,
    TopCat.coe_id, id_eq] using e.symm.mapsTo_zeroChart R hΨ hΦ hx

end TauCeti.Toric.FanEquiv
