/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
public import Mathlib.RingTheory.FiniteLength
import QPainleve.RingTheory.Length.FiniteType
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.PrincipalParts
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.FiniteColength
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.SectionsMap
import TauCeti.RingTheory.Length
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! # Colength in the bundle of a generic span

An arbitrary submodule of sections over an affine open of a normal
curve has finite colength in the sections of its saturation. Both
lattices realize the same principal parts at each end.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {E : FiniteLocallyFreeSheaf X}
    {A : X.Opens} [Nonempty A] (hA : IsAffineOpen A)
    (S : Submodule Γ(X, A) Γ(E.obj, A))

variable [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)
    (hL : L ≤ Submodule.span X.functionField (E.sectionsToGenericFiber A '' S))

/-- A lattice lies in the sections of the saturation exactly when its
generic values span a subspace of the prescribed generic fiber. -/
theorem le_range_appₗ_saturatedSubbundleι_iff :
    S ≤ LinearMap.range ((E.saturatedSubbundleι L hX).hom.appₗ A) ↔
      Submodule.span X.functionField (E.sectionsToGenericFiber A '' S) ≤ L := by
  rw [Submodule.span_le, Set.image_subset_iff]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ by
    rw [LinearMap.mem_range]
    simp only [Hom.appₗ_apply]
    exact E.exists_saturatedSubbundleι_app_eq_iff L hX

include hA hL in
/-- In the saturation of any subspace of the generic span, membership
in `S` imposes only a finite length condition on sections. -/
theorem isFiniteLength_quotient_comap_saturatedSubbundleι :
    IsFiniteLength Γ(X, A) (Γ((E.saturatedSubbundle L hX).obj, A) ⧸
      S.comap ((E.saturatedSubbundleι L hX).hom.appₗ A)) := by
  have := IsNormalScheme.isDedekindDomain_of_isAffineOpen hX hA
  have := finite_sections_of_isAffineOpen (E.saturatedSubbundle L hX).obj A hA
  apply Module.IsTorsion.isFiniteLength
  rwa [isTorsion_quotient_comap_appₗ_iff hA, range_genericFiber_map_saturatedSubbundleι]

include hA hX in
/-- Each principal parts map has the same image on an arbitrary lattice
as on the sections of its saturation. Joint surjectivity at the two
ends of a curve is not required. -/
theorem image_eq_image_saturatedSubbundleι [JacobsonSpace X]
    (hS : Submodule.span X.functionField (E.sectionsToGenericFiber A '' S) = L)
    {U : X.Opens} (i : A ⟶ U) (hU : IsAffineOpen U)
    {P : Type*} [AddMonoid P] {G : Type*} [FunLike G Γ(E.obj, A) P]
    [AddMonoidHomClass G Γ(E.obj, A) P] (f : G)
    (hf : ∀ t, f (E.obj.presheaf.map i.op t) = 0) :
    f '' S = f '' LinearMap.range ((E.saturatedSubbundleι L hX).hom.appₗ A) := by
  let j := (E.saturatedSubbundleι L hX).hom
  let N := S.comap (j.appₗ A)
  have : IsAffine A.toScheme := hA
  let W : X.affineOpens := ⟨A, hA⟩
  have hn := isFiniteLength_quotient_comap_saturatedSubbundleι hA S hX L hS.ge
  let D := ofFiniteColength W N hn
  have hc := closure_stalkSupport_quotient_ofFiniteColength_subset W N hn
  let g := (f : Γ(E.obj, A) →+ P).comp (j.appₗ A).toAddMonoidHom
  have hg (t) : g ((E.saturatedSubbundle L hX).obj.presheaf.map i.op t) = 0 := by
    change f (j.appₗ A _) = 0
    rw [Hom.appₗ_apply, j.naturality_apply]
    exact hf _
  have he := D.image_sections_eq_range i hc hU g hg
  change (f ∘ (j.appₗ A)) '' D.sections A = Set.range (f ∘ (j.appₗ A)) at he
  rw [Set.image_comp, Set.range_comp, ← Submodule.map_coe, D.sections_eq W,
    ofFiniteColength_submodule,
    Submodule.map_comap_eq_of_le ((le_range_appₗ_saturatedSubbundleι_iff S hX L).mpr hS.le)] at he
  exact he

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

include hA hL in
/-- Over a Jacobson base the affine quotient is finite over the base ring.
For a field this gives finite codimension inside the saturation. -/
theorem finite_quotient_comap_saturatedSubbundleι (k : Type u) [CommRing k] [IsJacobsonRing k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    Module.Finite k (Γ((E.saturatedSubbundle L hX).obj, A) ⧸
      S.comap ((E.saturatedSubbundleι L hX).hom.appₗ A)) := by
  have := finiteType_sections_of_locallyOfFiniteType k X ⟨A, hA⟩
  exact (isFiniteLength_quotient_comap_saturatedSubbundleι hA S hX L hL).finite_of_finiteType k

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
