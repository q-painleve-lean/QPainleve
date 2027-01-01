/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Restriction images after pullback -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    {T U : X.Opens} {W V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hv : V ≤ p ⁻¹ᵁ U) (hp : W ≤ p ⁻¹ᵁ T)

include hU hV hv in
/-- The image of restriction on a pulled back module is generated over the
new chart ring by the pullbacks of the old restriction image. Only the charts
need to be affine. Neither flatness nor injectivity of restrictions is required. -/
theorem range_map_pullback_eq_span_image (ht : T ≤ U) (hw : W ≤ V) :
    let := ((pullback p).obj M).restrictionModule hw
    Set.range (((pullback p).obj M).presheaf.map (homOfLE hw).op) =
      (Submodule.span Γ(Y, V) (p.pullbackSectionsLE M T W hp ''
        Set.range (M.presheaf.map (homOfLE ht).op)) : Set Γ((pullback p).obj M, W)) := by
  let N := (pullback p).obj M
  let := Scheme.restrictionAlgebra hw
  let := N.restrictionModule hw
  have := N.isScalarTower_restriction hw
  let r := N.sectionsRestrictionLinearMap hw (fun _ ↦ rfl)
  have he : ⇑r = ⇑(N.presheaf.map (homOfLE hw).op) :=
    funext (N.sectionsRestrictionLinearMap_apply hw (fun _ ↦ rfl))
  have h : p.pullbackSectionsLE M T W hp '' Set.range (M.presheaf.map (homOfLE ht).op) =
      r '' Set.range (p.pullbackSectionsLE M U V hv) := by
    rw [← Set.range_comp, ← Set.range_comp]
    apply congrArg Set.range
    funext x
    rw [he, Function.comp_apply, Function.comp_apply, Scheme.Hom.pullbackSectionsLE_map,
      Scheme.Hom.presheaf_map_pullbackSectionsLE]
  have hm := Submodule.map_span r (Set.range (p.pullbackSectionsLE M U V hv))
  rw [p.span_range_pullbackSectionsLE M hU hV hv, Submodule.map_top] at hm
  rw [h]
  exact (congrArg Set.range he.symm).trans (congrArg SetLike.coe hm)

include hU hV hv in
/-- A map on the new overlap preserves a chart image if it does so on the
pullbacks of sections on the old chart. The target need not descend. -/
theorem mapsTo_range_map_pullback_iff (ht : T ≤ U) (hw : W ≤ V) {N : Y.Modules}
    (f : Γ((pullback p).obj M, W) →ₗ[Γ(Y, W)] Γ(N, W)) :
    Set.MapsTo f (Set.range (((pullback p).obj M).presheaf.map (homOfLE hw).op))
        (Set.range (N.presheaf.map (homOfLE hw).op)) ↔
      Set.MapsTo (f ∘ p.pullbackSectionsLE M T W hp) (Set.range (M.presheaf.map (homOfLE ht).op))
        (Set.range (N.presheaf.map (homOfLE hw).op)) := by
  let A := (pullback p).obj M
  let := Scheme.restrictionAlgebra hw
  let := A.restrictionModule hw
  let := N.restrictionModule hw
  have := A.isScalarTower_restriction hw
  have := N.isScalarTower_restriction hw
  let r := N.sectionsRestrictionLinearMap hw (fun _ ↦ rfl)
  have he : ⇑r = ⇑(N.presheaf.map (homOfLE hw).op) :=
    funext (N.sectionsRestrictionLinearMap_apply hw (fun _ ↦ rfl))
  rw [range_map_pullback_eq_span_image p M hU hV hv hp ht hw, ← he,
    ← Set.mapsTo_image_iff, ← LinearMap.coe_range]
  exact Submodule.span_le (p := (LinearMap.range r).comap (f.restrictScalars Γ(Y, V)))

section Cover

variable {ι : Type*} {U : ι → X.Opens} {V : ι → Y.Opens}
    (hu : ∀ i, IsAffineOpen (U i)) (ha : ∀ i, IsAffineOpen (V i))
    (hc : ⨆ i, V i = ⊤) (hW : IsAffineOpen W)
    (ht : ∀ i, T ≤ U i) (hw : ∀ i, W ≤ V i) (hvu : ∀ i, V i ≤ p ⁻¹ᵁ U i)

include hu ha hc hW hvu in
/-- The extension test for a map defined only after pullback may be applied to the
original chart images. Only the charts on the new scheme have to cover. -/
theorem existsUnique_appₗ_eq_iff_mapsTo_pullbackSectionsLE {N : Y.Modules}
    [N.IsQuasicoherent] (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (hw i)).op))
    (f : Γ((pullback p).obj M, W) →ₗ[Γ(Y, W)] Γ(N, W)) :
    (∃! φ : (pullback p).obj M ⟶ N, φ.appₗ W = f) ↔
      ∀ i, Set.MapsTo (f ∘ p.pullbackSectionsLE M T W hp)
        (Set.range (M.presheaf.map (homOfLE (ht i)).op))
        (Set.range (N.presheaf.map (homOfLE (hw i)).op)) := by
  rw [existsUnique_appₗ_eq_iff_mapsTo hW ha hc hw hn]
  exact forall_congr' fun i ↦
    mapsTo_range_map_pullback_iff p M (hu i) (ha i) (hvu i) hp (ht i) (hw i) f

include hu ha hc hW hvu in
/-- A linear equivalence on the new overlap gives a global isomorphism
exactly when it and its inverse preserve the original generators. -/
theorem existsUnique_iso_appₗ_eq_iff_mapsTo_pullbackSectionsLE (N : X.Modules)
    [N.IsQuasicoherent]
    (hm : ∀ i, Function.Injective
      (((pullback p).obj M).presheaf.map (homOfLE (hw i)).op))
    (hn : ∀ i, Function.Injective
      (((pullback p).obj N).presheaf.map (homOfLE (hw i)).op))
    (e : Γ((pullback p).obj M, W) ≃ₗ[Γ(Y, W)] Γ((pullback p).obj N, W)) :
    (∃! φ : (pullback p).obj M ≅ (pullback p).obj N, φ.hom.appₗ W = e.toLinearMap) ↔
      ∀ i, Set.MapsTo (e ∘ p.pullbackSectionsLE M T W hp)
        (Set.range (M.presheaf.map (homOfLE (ht i)).op))
        (Set.range (((pullback p).obj N).presheaf.map (homOfLE (hw i)).op)) ∧
        Set.MapsTo (e.symm ∘ p.pullbackSectionsLE N T W hp)
          (Set.range (N.presheaf.map (homOfLE (ht i)).op))
          (Set.range (((pullback p).obj M).presheaf.map (homOfLE (hw i)).op)) := by
  rw [existsUnique_iso_appₗ_eq_iff_bijOn hW ha hc hw hm hn]
  refine forall_congr' fun i ↦ ?_
  refine Iff.trans ?_ (and_congr
    (mapsTo_range_map_pullback_iff p M (hu i) (ha i) (hvu i) hp (ht i) (hw i)
      (N := (pullback p).obj N) e.toLinearMap)
    (mapsTo_range_map_pullback_iff p N (hu i) (ha i) (hvu i) hp (ht i) (hw i)
      (N := (pullback p).obj M) e.symm.toLinearMap))
  constructor
  · exact fun h ↦ ⟨h.mapsTo, (h.equiv_symm (e := e.toEquiv)).mapsTo⟩
  · exact fun h ↦ e.toEquiv.bijOn' h.1 h.2

end Cover

end AlgebraicGeometry.Scheme.Modules
