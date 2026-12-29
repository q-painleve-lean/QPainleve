/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Subobject.Stability
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Subobject.Basic

/-!
# Intersections in the localized vertex heart

The arrows used for gluing, localization and finite defects need only
generate the respective maps to the common vertex after applying the
diagram. The common vertex can have arbitrary endomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits LinearMap Submodule

universe u

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J R : Type*} [Category* J] [DivisionRing R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {K : Type*} {c d : K → J} (r : ∀ l, c l ⟶ d l)
    {D : K → Type*} [∀ l, Category* (D l)] (L : ∀ l, ModuleCat.{u} R ⥤ D l)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "G" X:arg p:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable [(NatTrans.commonIsoLocus (NatTrans.edgeComparison r L) ⊓
    finiteDiagramDefects (R := R) p e).ι.PreservesMonomorphisms]
    [∀ l, PreservesLimitsOfShape WalkingCospan (L l)]
    (X : (NatTrans.commonIsoLocus (NatTrans.edgeComparison r L) ⊓
      finiteDiagramDefects (R := R) p e).FullSubcategory)
    (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)
    (he : ∀ k (f : a k ⟶ w), ∃ g : b k ⟶ w, X.obj.map f = X.obj.map (e k) ≫ X.obj.map g)
    (hr : ∀ l (f : c l ⟶ w), ∃ g : d l ⟶ w, X.obj.map f = X.obj.map (r l) ≫ X.obj.map g)

include hq hp he hr

/-- The vertex heart admits all invariant intersections exactly when
the induced diagonals have finite defects. -/
theorem hasVertexIntersections_iff_hasFiniteDiagonalDefects :
    X.HasVertexIntersections w ↔ HasFiniteDiagonalDefects (Loops X.obj w) (Steps X.obj p) := by
  constructor
  · intro h
    rw [hasFiniteDiagonalDefects_iff]
    intro S _ _ hv
    obtain ⟨hk, hc, -⟩ :=
      X.finite_and_index_invariantVertexEmbedding p e inf_le_right hq hp h ⟨S, hv⟩
    exact ⟨hk, hc⟩
  intro hf
  rw [ObjectProperty.FullSubcategory.hasVertexIntersections_iff]
  intro S
  obtain ⟨⟨hk, hc⟩, -⟩ := (finiteDiagramDefects_iff p e X.obj).mp X.property.2
  rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hq)] at hk
  rw [Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv _)] at hc
  obtain ⟨hk', hc'⟩ := hf.finite_of_invariant S.val S.property
  obtain ⟨Y, i, hi, hY, -⟩ := X.obj.exists_largest_subdiagram w S.val
  have heq : range (i.app w).hom = S.val :=
    (hY w).trans (X.obj.iInf_comap_eq_of_invariant S.val S.property)
  have hs {k l : J} (f : k ⟶ l)
      (hf : ∀ a : k ⟶ w, ∃ b : l ⟶ w, X.obj.map a = X.obj.map f ≫ X.obj.map b) :
      range (i.app k).hom = (range (i.app l).hom).comap (X.obj.map f).hom := by
    rw [hY, hY, X.obj.iInf_comap_eq_comap_iInf S.val f hf]
  have (k : ι) : Mono (X.obj.map (p k)) := (ModuleCat.mono_iff_injective _).mpr (hq k)
  obtain ⟨-, hcy, -⟩ := X.obj.finite_and_index_gluingDifference_of_saturated p i
    (fun k ↦ (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac (i.naturality (p k))))
    (fun k ↦ hs (p k) (hp k)) S.val heq
  refine ⟨intersectionSubobject p e r L (X := X) i (fun k ↦ hs (e k) (he k))
    (fun l ↦ hs (r l) (hr l)) hcy, ?_⟩
  intro k
  rw [ObjectProperty.FullSubcategory.vertexRange_eq, vertexSubobject_intersectionSubobject,
    ModuleCat.subobjectModule_mk]
  exact hY k

/-- An intrinsic stability test in the localized finite-defect category.
The intersection condition supplies finiteness also in the reverse direction. -/
theorem isIndexStable_iff_hasVertexIntersections_and_forall_subobject :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      X.HasVertexIntersections w ∧ ∀ T : Subobject X, X.vertexRange w T ≠ ⊤ →
        (G (Subobject.underlying.obj T).obj p).index ≤ 0 := by
  have hf := X.hasVertexIntersections_iff_hasFiniteDiagonalDefects p e r L hq hp he hr
  constructor
  · intro hs
    exact ⟨hf.mpr hs.finiteDefects,
      X.index_gluingDifference_nonpos_of_vertexRange_ne_top p e inf_le_right hq hs⟩
  · rintro ⟨h, ht⟩
    exact (X.isIndexStable_iff_forall_subobject_of_hasVertexIntersections
      p e inf_le_right hq hp h).mpr ht

end CategoryTheory.ObjectProperty.FullSubcategory
