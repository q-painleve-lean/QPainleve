/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveBundle.Pushforward
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import QPainleve.AlgebraicGeometry.LineBundle.Clopen
import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Induction
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact

/-!
# Determinant of the dual of a vector bundle

We reduce to constant rank on the clopen rank loci, then induct on the rank
using the universal quotient on the projective bundle.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles projectiveBundle FiniteLocallyFreeSheaf

universe u

variable {X Y : Scheme.{u}}

/-- Duality preserves and reflects the zero bundle. -/
@[simp↓] theorem FiniteLocallyFreeSheaf.isZero_dual_obj_iff (E : FiniteLocallyFreeSheaf X) :
    IsZero E.dual.obj ↔ IsZero E.obj := by
  rw [E.dual.isZero_obj_iff_forall_rank_eq_zero, E.isZero_obj_iff_forall_rank_eq_zero, rank_dual]

namespace LineBundleClass

/-- Pullback commutes with the determinant class of the dual bundle. -/
theorem pullback_mk_det_dual (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    pullback f (mk E.dual.det) = mk ((FiniteLocallyFreeSheaf.pullback f).obj E).dual.det := by
  rw [pullback_mk_det]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    (detCongr (pullbackDualIso f E))⟩

private lemma mk_det_dual_of_rank (E : FiniteLocallyFreeSheaf X)
    (r : ℕ) (h : ∀ x, E.rank x = r) : mk E.dual.det = (mk E.det)⁻¹ := by
  refine rank_induction (fun E _ ↦ mk E.dual.det = (mk E.det)⁻¹) ?_ ?_ ?_ E r h
  · intro X E he
    have hd := E.isZero_dual_obj_iff.mpr he
    rw [mk_det_eq_one_of_isZero (E := E) he, mk_det_eq_one_of_isZero (E := E.dual) hd, inv_one]
  · intro X E F M f g hz hs r _ ih
    let T := InvertibleSheaf.toFiniteLocallyFree X
    have hd := Scheme.Modules.shortExact_pre_app hs (T.obj M).property (𝟙_ X.Modules)
    rw [mk_det_of_shortExact (E := (T.obj M).dual) (F := F.dual) (G := E.dual) hd,
      mk_det_of_shortExact (E := E) (F := F) (G := T.obj M) hs, ih, mul_inv_rev,
      mk_det_toFiniteLocallyFree, inv_mk M]
    congr 1
    rw [← mk_det_toFiniteLocallyFree M.dual]
    exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
      (detCongr ((Scheme.Modules.isFiniteLocallyFree X).isoMk (eqToIso M.dual_obj.symm)))⟩
  · intro X E r hr ih
    apply pullback_projection_injective E (fun x ↦ by rw [hr]; lia)
    rw [pullback_mk_det_dual, pullback_inv, pullback_mk_det]
    exact ih

/-- Dualizing a vector bundle inverts its determinant class, even for varying rank. -/
@[simp]
theorem mk_det_dual (E : FiniteLocallyFreeSheaf X) : mk E.dual.det = (mk E.det)⁻¹ := by
  let g := E.rank.map (ULift.up.{u})
  let U (v) : X.Opens := (g.fiberClopens v).toOpens
  apply eq_of_pullback_eq_of_clopenCover (U := U) g.iSup_toOpens_fiberClopens
    (fun _ _ h ↦ TopologicalSpace.Opens.coe_disjoint.mp
      (TopologicalSpace.Clopens.coe_disjoint.mpr (g.pairwise_disjoint_fiberClopens h)))
  intro v
  rw [pullback_mk_det_dual, pullback_inv, pullback_mk_det]
  apply mk_det_dual_of_rank _ v.down
  intro x
  rw [rank_pullback_apply]
  exact congrArg ULift.down (LocallyConstant.mem_fiberClopens.mp
    (show (U v).ι x ∈ g.fiberClopens v from x.property))

end LineBundleClass

end TauCeti.AlgebraicGeometry
