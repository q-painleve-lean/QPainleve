/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Geometric
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Comparison
import QPainleve.AlgebraicGeometry.Modules.LocalSections
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap

/-! # Geometric index stability under arbitrary base change -/

public noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {A : Y.Modules} {B : T.Modules} [MonObj A] [MonObj B]
    {I : Type*} {W : Mod Y.Modules A} {P : I → Subobject W.X}
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a]

private theorem isMonHom_pullbackComp {S : Scheme.{u}} (x : S ⟶ T) :
    IsMonHom (M := (pullback x).obj ((pullback f).obj A)) ((pullbackComp x f).hom.app A) :=
  NatTrans.isMonHom_app (F := pullback f ⋙ pullback x) (G := pullback (x ≫ f)) (X := A)
    (hF := Functor.monObjObj (F := pullback x) ((pullback f).obj A))
    (one := η[A]) (mul := μ[A]) (pullbackComp x f).hom (by simp) (by simp) (by simp) (by simp)

/-- Pullback preserves stability if the change of acting algebra is epi.
On a geometric point every section then lifts, including sections that
do not come from the original base. -/
theorem GeometricallyIndexStable.baseChange (h : GeometricallyIndexStable W P) [Epi a] :
    GeometricallyIndexStable ((Mod.baseChange (pullback f) a).obj W)
      (fun i ↦ pulled f (P i)) := by
  erw [geometricallyIndexStable_iff] at h ⊢
  intro K _ _ x
  have hcomp := isMonHom_pullbackComp (A := A) f x
  let c := (pullback x).map a ≫ (pullbackComp x f).hom.app A
  refine (isStableOn_pullback_baseChange_iff _ W P a x c rfl).mpr ?_
  apply (h (x ≫ f)).restrict c
  obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (.of K)))
  apply exists_unitHom_comp_eq_of_surjective_app_top
  apply Hom.appTop_surjective_of_epi_of_neighborhood c z
  intro U hU
  exact top_unique fun y _ ↦ (Subsingleton.elim z y) ▸ hU

/-- Stability after restriction to a lifted point implies stability at
the original point even when the comparison of algebras is not epi. -/
theorem GeometricallyIndexStable.comp
    (h : GeometricallyIndexStable ((Mod.baseChange (pullback f) a).obj W)
      (fun i ↦ pulled f (P i)))
    {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ T) :
    IsStableOn (K := K) (moduleSpecΓFunctor (R := .of K))
      (((pullback (x ≫ f)).mapMod A).obj W) (fun i ↦ pulled (x ≫ f) (P i)) := by
  erw [geometricallyIndexStable_iff] at h
  have hcomp := isMonHom_pullbackComp (A := A) f x
  let c := (pullback x).map a ≫ (pullbackComp x f).hom.app A
  exact IsStableOn.of_restrict c ((isStableOn_pullback_baseChange_iff _ W P a x c rfl).mp (h x))

end AlgebraicGeometry.Scheme.Modules.Filtration
