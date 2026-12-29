/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Iterate.Comparison
public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Preserves
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Defects
public import QPainleve.CategoryTheory.ObjectProperty.Subobject

/-!
# Subobjects of the vertex heart with loop localizations

Only the marked edges must be cartesian. An inclusion at a localization
edge can differ from the full inverse image by elementwise torsion.
-/

public section

open CategoryTheory CategoryTheory.Functor LinearMap

universe u

namespace CategoryTheory

variable {J R K : Type*} [Category* J] [Ring R] [IsNoetherianRing R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {c d : I → J} (e : ∀ k, c k ⟶ d k)
    {a b : K → J} (s : ∀ l, a l ⟶ a l) (t : ∀ l, b l ⟶ b l)
    (r : ∀ l, a l ⟶ b l) (h : ∀ l, r l ≫ t l = s l ≫ r l)

local notation "P" =>
  NatTrans.commonIsoLocus (NatTrans.iterateEdgeComparison (R := R) s t r h) ⊓
    finiteDiagramDefects (R := R) p e
local notation "G" X:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))

section

variable {X Y : J ⥤ ModuleCat.{u} R} (i : Y ⟶ X) [Mono i]
    (he : ∀ k, range (i.app (c k)).hom = (range (i.app (d k)).hom).comap (X.map (e k)).hom)

include he

/-- After checking the marked edges, the two remaining obstructions
are eventual containment at the localization edges and the gluing cokernel. -/
theorem Functor.commonIsoLocus_iterateEdgeComparison_inf_finiteDiagramDefects_iff
    (hX : (P) X) :
    (P) Y ↔
      (∀ l x, (X.map (r l)).hom x ∈ range (i.app (b l)).hom →
        ∃ k : ℕ, ((X.map (s l)).hom ^ k) x ∈ range (i.app (a l)).hom) ∧
        Module.Finite R ((ι → Y.obj w) ⧸ range (G Y)) := by
  rw [ObjectProperty.prop_inf_iff,
    NatTrans.commonIsoLocus_iterateEdgeComparison_iff_of_mono s t r h i hX.1]
  exact and_congr_right fun _ ↦ finiteDiagramDefects_iff_of_isPullback p e i hX.2
    fun k ↦ (CommSq.mk (i.naturality (e k))).isPullback_iff_range_eq_comap.mpr (he k)

end

/-- An ambient subobject satisfying the two tests lifts to the heart,
and every lift must satisfy both tests. -/
theorem ObjectProperty.FullSubcategory.exists_subobject_iterateEdgeComparison_iff
    (X : (NatTrans.commonIsoLocus (NatTrans.iterateEdgeComparison (R := R) s t r h) ⊓
      finiteDiagramDefects (R := R) p e).FullSubcategory)
    {Y : J ⥤ ModuleCat.{u} R} (i : Y ⟶ X.obj) [Mono i]
    (he : ∀ k, range (i.app (c k)).hom =
      (range (i.app (d k)).hom).comap (X.obj.map (e k)).hom) :
    (∃ T, (P).ι.subobjectOrderHom X T = Subobject.mk i) ↔
      (∀ l x, (X.obj.map (r l)).hom x ∈ range (i.app (b l)).hom →
        ∃ k : ℕ, ((X.obj.map (s l)).hom ^ k) x ∈ range (i.app (a l)).hom) ∧
        Module.Finite R ((ι → Y.obj w) ⧸ range (G Y)) :=
  (X.exists_subobject_iff i).trans
    (commonIsoLocus_iterateEdgeComparison_inf_finiteDiagramDefects_iff p e s t r h i he X.property)

end CategoryTheory
