/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.SingleFunctors
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Detection
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-! # Comparing a lower bound with ordinary cohomology on closed support

The t-structure may live on a category of diagrams or of perfect complexes.
The only comparison data used here are a full functor commuting with shifts
and nonpositive lifts of degree-zero skyscrapers on the relevant supports.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace CategoryTheory.Functor

open _root_.DerivedCategory Order TopologicalSpace

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [IsLocallyNoetherian X]
  (F : C ⥤ DerivedCategory X.Modules) [F.CommShift ℤ] [F.Full] (v : TStructure C)

/-- A lower bound in the source is an ordinary lower bound whenever
the cohomology below it is coherent and supported on closed points,
provided the point sheaves on those supports lift to the nonpositive side. -/
theorem isGE_obj_of_stalkSupport_subset_closedPoints (Y : C) (a b : ℤ)
    [v.IsGE Y b] [(F.obj Y).IsGE a]
    (hq : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj (F.obj Y)).IsQuasicoherent)
    (hf : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj (F.obj Y)).IsFiniteType)
    (hs : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj (F.obj Y)).stalkSupport ⊆ closedPoints X)
    (hp : ∀ i ∈ Set.Ico a b, ∀ x ∈ ((homologyFunctor _ i).obj (F.obj Y)).stalkSupport,
      ∃ Z, v.IsLE Z 0 ∧ Nonempty (F.obj Z ≅ (singleFunctor _ 0).obj (skyscraperResidueField x))) :
    (F.obj Y).IsGE b :=
  (isGE_iff_subsingleton_hom_from_skyscraperResidueField a b hq hf hs).mpr
    fun i hi x hx ↦ F.subsingleton_hom_singleFunctor_obj_of_isGE
      (singleFunctors X.Modules) v (hp i hi x hx) Y i b hi.2

/-- A sheaf supported on closed points cannot occur in a single degree
strictly below the source bound unless it is zero, assuming lifts on its support. -/
theorem isZero_of_iso_singleFunctor_obj_of_stalkSupport_subset_closedPoints
    (Y : C) (a b : ℤ) (hab : a < b) [v.IsGE Y b]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (e : F.obj Y ≅ (singleFunctor _ a).obj M) (hs : M.stalkSupport ⊆ closedPoints X)
    (hp : ∀ x ∈ M.stalkSupport,
      ∃ Z, v.IsLE Z 0 ∧ Nonempty (F.obj Z ≅ (singleFunctor _ 0).obj (skyscraperResidueField x))) :
    IsZero M := by
  let i : (homologyFunctor X.Modules a).obj ((singleFunctor _ a).obj M) ≅ M :=
    (singleFunctorCompHomologyFunctorIso X.Modules a).app M
  have := SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) i.symm
  have hK := (DQCoh.singleFunctor_obj_mem_iff M a).mpr inferInstance
  have := DQCoh.mem_iff.mp hK a
  apply IsZero.of_iso _ i.symm
  apply (isZero_homology_iff_subsingleton_hom_from_skyscraperResidueField a
    (by rwa [stalkSupport_eq_of_iso i])).mpr
  intro x hx
  rw [stalkSupport_eq_of_iso i] at hx
  exact e.homToEquiv.subsingleton_congr.mp
    (F.subsingleton_hom_singleFunctor_obj_of_isGE (singleFunctors X.Modules) v (hp x hx) Y a b hab)

omit [IsLocallyNoetherian X] in
/-- If closed points of the support have codimension at most two, a shifted
torsion sheaf below the source bound with zero torsion divisor must vanish
if the point sheaves on its support lift to the nonpositive side. -/
theorem isZero_of_iso_singleFunctor_obj_of_torsionDivisor_eq_zero
    [IrreducibleSpace X] [IsNoetherian X]
    (Y : C) (a b : ℤ) (hab : a < b) [v.IsGE Y b]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (e : F.obj Y ≅ (singleFunctor _ a).obj M)
    (hX : ∀ x : X, IsClosed ({x} : Set X) → x ∈ M.stalkSupport → coheight x ≤ 2)
    (ht : genericPoint X ∉ M.stalkSupport) (hd : M.torsionDivisor ht = 0)
    (hp : ∀ x ∈ M.stalkSupport,
      ∃ Z, v.IsLE Z 0 ∧ Nonempty (F.obj Z ≅ (singleFunctor _ 0).obj (skyscraperResidueField x))) :
    IsZero M :=
  F.isZero_of_iso_singleFunctor_obj_of_stalkSupport_subset_closedPoints v Y a b hab M e
    (M.stalkSupport_subset_closedPoints_of_torsionDivisor_eq_zero ht hX hd) hp

end CategoryTheory.Functor
