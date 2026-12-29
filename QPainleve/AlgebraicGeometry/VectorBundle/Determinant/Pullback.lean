/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
# Pullback of determinant classes
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open FiniteLocallyFreeSheaf

universe u

variable {X Y : Scheme.{u}}

namespace LineBundleClass

/-- Determinant classes of finite locally free sheaves commute with arbitrary pullback. -/
@[simp↓]
theorem pullback_mk_det (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    pullback f (mk E.det) = mk ((FiniteLocallyFreeSheaf.pullback f).obj E).det := by
  rw [pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso (pullbackDetIso f E)⟩

/-- Pulling back the determinant class of a vector bundle twisted by a line bundle
gives the determinant class of the twist of the two pullbacks. The rank of `E`
may vary on `X`. -/
theorem pullback_mk_det_tensor (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X)
    (L : InvertibleSheaf X) :
    pullback f (mk (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det) =
      mk (((FiniteLocallyFreeSheaf.pullback f).obj E) ⊗
        (InvertibleSheaf.toFiniteLocallyFree Y).obj ((InvertibleSheaf.pullback f).obj L)).det := by
  rw [pullback_mk_det]
  refine mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    (detCongr ((Scheme.Modules.isFiniteLocallyFree Y).isoMk ?_))⟩
  rw [pullback_obj_obj]
  change _ ≅ ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⊗
    ((InvertibleSheaf.pullback f).obj L).obj
  rw [pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
  exact (Functor.Monoidal.μIso (Scheme.Modules.pullback f) E.obj L.obj).symm

/-- Pullback commutes with the determinant class of the dual bundle. -/
theorem pullback_mk_det_dual (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    pullback f (mk E.dual.det) = mk ((FiniteLocallyFreeSheaf.pullback f).obj E).dual.det := by
  rw [pullback_mk_det]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    (detCongr (pullbackDualIso f E))⟩

end LineBundleClass

end TauCeti.AlgebraicGeometry
