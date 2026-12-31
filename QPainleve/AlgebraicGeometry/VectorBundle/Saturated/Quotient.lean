/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic

/-! # Factoring bundle maps through saturated quotients on a normal curve -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X}

variable {W : Submodule X.functionField ((genericFiber X).obj E).obj} (f : E ⟶ F)

/-- The projection away from a saturated subbundle kills exactly the
prescribed subspace on the generic fiber. -/
@[simp↓] theorem ker_genericFiber_map_quotientSaturatedSubbundleπ
    (E : FiniteLocallyFreeSheaf X) (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
    LinearMap.ker ((genericFiber X).map (E.quotientSaturatedSubbundleπ W hX)).hom.hom = W := by
  rw [← range_genericFiber_map_eq_ker _ _ (E.shortExact_quotientSaturatedSubbundle W hX).exact,
    range_genericFiber_map_saturatedSubbundleι]

/-- A bundle map vanishes on the saturated subbundle exactly when the
generic subspace is contained in its generic kernel. -/
theorem saturatedSubbundleι_comp_eq_zero_iff :
    E.saturatedSubbundleι W hX ≫ f = 0 ↔ W ≤ LinearMap.ker ((genericFiber X).map f).hom.hom := by
  rw [← (genericFiber X).map_eq_zero_iff, Functor.map_comp]
  conv_rhs => rw [← E.range_genericFiber_map_saturatedSubbundleι W hX, LinearMap.range_le_ker_iff]
  constructor
  · intro h
    exact congrArg (fun g ↦ g.hom.hom) h
  · intro h
    exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext h)

variable (hw : W ≤ LinearMap.ker ((genericFiber X).map f).hom.hom)

/-- The map from the quotient by the saturation of a generic subspace
annihilated by `f`. -/
def quotientSaturatedSubbundleDesc : E.quotientSaturatedSubbundle W hX ⟶ F :=
  ObjectProperty.homMk (cokernel.desc (E.saturatedSubbundleι W hX).hom f.hom
    (congrArg (·.hom) ((saturatedSubbundleι_comp_eq_zero_iff hX f).mpr hw)))

/-- The underlying sheaf map of the descent is the canonical cokernel descent. -/
@[simp] theorem quotientSaturatedSubbundleDesc_hom :
    (quotientSaturatedSubbundleDesc hX f hw).hom =
      cokernel.desc (E.saturatedSubbundleι W hX).hom f.hom
        (congrArg (·.hom) ((saturatedSubbundleι_comp_eq_zero_iff hX f).mpr hw)) := (rfl)

@[reassoc (attr := simp)]
theorem quotientSaturatedSubbundleπ_desc :
    E.quotientSaturatedSubbundleπ W hX ≫ quotientSaturatedSubbundleDesc hX f hw = f := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, quotientSaturatedSubbundleπ_hom]
  exact cokernel.π_desc (E.saturatedSubbundleι W hX).hom f.hom
    (congrArg (·.hom) ((saturatedSubbundleι_comp_eq_zero_iff hX f).mpr hw))

/-- A map out of the quotient is determined by its composite with the projection. -/
theorem eq_quotientSaturatedSubbundleDesc_iff
    {g : E.quotientSaturatedSubbundle W hX ⟶ F} :
    g = quotientSaturatedSubbundleDesc hX f hw ↔ E.quotientSaturatedSubbundleπ W hX ≫ g = f := by
  refine ⟨fun h ↦ h ▸ quotientSaturatedSubbundleπ_desc hX f hw, fun h ↦ ?_⟩
  apply ObjectProperty.hom_ext
  exact (cancel_epi (E.quotientSaturatedSubbundleπ W hX).hom).mp
    (congrArg (·.hom) (h.trans (quotientSaturatedSubbundleπ_desc hX f hw).symm))

private theorem genericFiber_map_desc_comp :
    ((genericFiber X).map (quotientSaturatedSubbundleDesc hX f hw)).hom.hom.comp
      ((genericFiber X).map (E.quotientSaturatedSubbundleπ W hX)).hom.hom =
        ((genericFiber X).map f).hom.hom := by
  rw [← ModuleCat.hom_comp, ← ObjectProperty.FullSubcategory.comp_hom,
    ← Functor.map_comp, quotientSaturatedSubbundleπ_desc]

/-- Descending to the quotient preserves the generic image. -/
@[simp↓] theorem range_genericFiber_map_quotientSaturatedSubbundleDesc :
    LinearMap.range ((genericFiber X).map (quotientSaturatedSubbundleDesc hX f hw)).hom.hom =
      LinearMap.range ((genericFiber X).map f).hom.hom := by
  rw [← genericFiber_map_desc_comp hX f hw]
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (genericFiber_map_surjective (E.quotientSaturatedSubbundleπ W hX)))).symm

/-- The descended map is a monomorphism of sheaves precisely for the
full generic kernel. -/
theorem mono_quotientSaturatedSubbundleDesc_iff :
    Mono (quotientSaturatedSubbundleDesc hX f hw).hom ↔
      W = LinearMap.ker ((genericFiber X).map f).hom.hom := by
  rw [← genericFiber_map_injective_iff]
  change Function.Injective ((genericFiber X).map
    (quotientSaturatedSubbundleDesc hX f hw)).hom.hom ↔ _
  have hi := Submodule.comap_injective_of_surjective
    (f := ((genericFiber X).map (E.quotientSaturatedSubbundleπ W hX)).hom.hom)
    (genericFiber_map_surjective (E.quotientSaturatedSubbundleπ W hX))
  rw [← LinearMap.ker_eq_bot, ← hi.eq_iff, ← LinearMap.ker_comp, genericFiber_map_desc_comp,
    Submodule.comap_bot, ker_genericFiber_map_quotientSaturatedSubbundleπ, eq_comm]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
