/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Quotient
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Degree

/-! # A degree bound for arbitrary maps of vector bundles on a normal curve -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

section Transport

variable (f : E ⟶ F) [IsIso f.hom]
    {W : Submodule X.functionField ((genericFiber X).obj E).obj}
    {W' : Submodule X.functionField ((genericFiber X).obj F).obj}
    (h : W.map ((genericFiber X).map f).hom.hom = W')

/-- Restrict a bundle isomorphism to saturations whenever it identifies
the prescribed generic subspaces. -/
def saturatedSubbundleIsoOfMap :
    (E.saturatedSubbundle W hX).obj ≅ (F.saturatedSubbundle W' hX).obj := by
  have hw : W = W'.comap ((genericFiber X).map f).hom.hom := by
    rw [← h, Submodule.comap_map_eq_of_injective (genericFiber_map_injective f)]
  have := (isPullback_saturatedSubbundleMap hX f hw).isIso_fst_of_isIso
  exact asIso (saturatedSubbundleMap hX f hw.le).hom

@[reassoc (attr := simp↓)]
theorem saturatedSubbundleIsoOfMap_hom_comp_ι :
    (saturatedSubbundleIsoOfMap hX f h).hom ≫ (F.saturatedSubbundleι W' hX).hom =
      (E.saturatedSubbundleι W hX).hom ≫ f.hom :=
  congrArg (fun g ↦ g.hom)
    (saturatedSubbundleMap_comp_ι hX f (Submodule.map_le_iff_le_comap.mp h.le))

@[reassoc (attr := simp↓)]
theorem saturatedSubbundleIsoOfMap_inv_comp_ι :
    (saturatedSubbundleIsoOfMap hX f h).inv ≫ (E.saturatedSubbundleι W hX).hom ≫ f.hom =
      (F.saturatedSubbundleι W' hX).hom := by
  rw [Iso.inv_comp_eq, saturatedSubbundleIsoOfMap_hom_comp_ι]

end Transport

omit [IsProper (X ↘ Spec (.of k))] in
/-- An isomorphism of bundles carries each saturated generic subspace
to a saturation of the same degree. -/
theorem degree_saturatedSubbundle_map_of_isIso (f : E ⟶ F) [IsIso f.hom]
    (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
    degree k (F.saturatedSubbundle (W.map ((genericFiber X).map f).hom.hom) hX) =
      degree k (E.saturatedSubbundle W hX) :=
  (degree_congr k (saturatedSubbundleIsoOfMap hX f (W := W) rfl)).symm

/-- The saturation of the image of a bundle map has degree at least the
degree of the source minus the degree of the saturated generic kernel.
The sheaf image need not be a subbundle of the target. -/
theorem degree_sub_degree_saturatedSubbundle_ker_le_degree_saturatedSubbundle_range
    (f : E ⟶ F) :
    degree k E -
        degree k (E.saturatedSubbundle (LinearMap.ker ((genericFiber X).map f).hom.hom) hX) ≤
      degree k (F.saturatedSubbundle (LinearMap.range ((genericFiber X).map f).hom.hom) hX) := by
  let g := quotientSaturatedSubbundleDesc hX f le_rfl
  have : Mono g.hom := (mono_quotientSaturatedSubbundleDesc_iff hX f le_rfl).mpr rfl
  have h := degree_saturatedSubbundle_le_degree_saturatedSubbundle_map hX g (W := ⊤) k
  rw [degree_saturatedSubbundle_top, degree_quotientSaturatedSubbundle, Submodule.map_top,
    range_genericFiber_map_quotientSaturatedSubbundleDesc] at h
  exact h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
