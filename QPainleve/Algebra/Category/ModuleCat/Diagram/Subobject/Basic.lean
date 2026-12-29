/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Defects
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Intersection
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Cartesian
public import QPainleve.CategoryTheory.ObjectProperty.Subobject

/-!
# Lifting a diagram of intersections into the vertex heart

The arrows used for localization and those with finite defects may differ.
Both families are tested by inverse images. Only the cokernel of the gluing
difference remains to be checked. The distinguished vertex may have loops.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits LinearMap

universe u

namespace CategoryTheory.Functor

variable {J : Type*} [Category* J] {R : Type*} [Ring R] [IsNoetherianRing R]
    {ι : Type u} {w₀ : J} {j : ι → J} (p : ∀ i, j i ⟶ w₀)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {K : Type*} {c d : K → J} (r : ∀ l, c l ⟶ d l)
    {D : K → Type*} [∀ l, Category* (D l)] (L : ∀ l, ModuleCat.{u} R ⥤ D l)

local notation "P" =>
  NatTrans.commonIsoLocus (NatTrans.edgeComparison r L) ⊓ finiteDiagramDefects (R := R) p e
local notation "G" X:arg =>
  LinearMap.gluingDifference fun k ↦ ModuleCat.Hom.hom (Functor.map X (p k))

variable {X : (NatTrans.commonIsoLocus (NatTrans.edgeComparison r L) ⊓
      finiteDiagramDefects (R := R) p e).FullSubcategory}
    {Y : J ⥤ ModuleCat.{u} R} (i : Y ⟶ X.obj) [Mono i]
    [∀ l, PreservesLimit (cospan (i.app (d l)) (X.obj.map (r l))) (L l)]
    (he : ∀ k, range (i.app (a k)).hom =
      (range (i.app (b k)).hom).comap (X.obj.map (e k)).hom)
    (hr : ∀ l, range (i.app (c l)).hom =
      (range (i.app (d l)).hom).comap (X.obj.map (r l)).hom)

include he hr in
/-- The only obstruction to membership of an inverse-image subdiagram
is the cokernel of the gluing difference. -/
theorem commonIsoLocus_inf_finiteDiagramDefects_iff_finite_gluingCokernel :
    (P) Y ↔ Module.Finite R ((ι → Y.obj w₀) ⧸ range (G Y)) := by
  rw [ObjectProperty.prop_inf_iff, and_iff_right
    (NatTrans.commonIsoLocus_edgeComparison_of_range_eq_comap r L i X.property.1 hr)]
  exact finiteDiagramDefects_iff_of_isPullback p e i X.property.2 fun k ↦
    (CommSq.mk (i.naturality (e k))).isPullback_iff_range_eq_comap.mpr (he k)

variable (hc : Module.Finite R ((ι → Y.obj w₀) ⧸
    range (gluingDifference fun k ↦ (Y.map (p k)).hom)))

/-- The intersection subobject in the full subcategory of diagrams satisfying
the localization and finiteness conditions. -/
def intersectionSubobject : Subobject X :=
  X.subobjectOfMono i <| by
    apply (commonIsoLocus_inf_finiteDiagramDefects_iff_finite_gluingCokernel p e r L i he hr).mpr
    exact hc

variable [(NatTrans.commonIsoLocus (NatTrans.edgeComparison r L) ⊓
    finiteDiagramDefects (R := R) p e).ι.PreservesMonomorphisms]

include he hr in
/-- The ambient subobject lifts exactly when the gluing cokernel is finite. -/
theorem exists_intersectionSubobject_iff :
    (∃ S, (P).ι.subobjectOrderHom X S = Subobject.mk i) ↔
      Module.Finite R ((ι → Y.obj w₀) ⧸ range (G Y)) :=
  (X.exists_subobject_iff i).trans
    (commonIsoLocus_inf_finiteDiagramDefects_iff_finite_gluingCokernel p e r L i he hr)

/-- The lifted intersection has the prescribed ambient subobject. -/
@[simp↓] theorem subobjectOrderHom_intersectionSubobject :
    (P).ι.subobjectOrderHom X (intersectionSubobject p e r L i he hr hc) = Subobject.mk i := by
  unfold intersectionSubobject
  exact X.subobjectOrderHom_subobjectOfMono i _

@[simp] theorem vertexSubobject_intersectionSubobject (k : J) :
    X.vertexSubobject k (intersectionSubobject p e r L i he hr hc) = Subobject.mk (i.app k) := by
  rw [intersectionSubobject, ObjectProperty.FullSubcategory.subobjectOfMono_eq]
  exact ObjectProperty.vertexSubobject_mk _ _

/-- If every vertex admits a cartesian arrow to the common vertex, this
is the largest subobject lying over the prescribed submodule there. -/
theorem le_intersectionSubobject_iff
    (h : ∀ k, ∃ f : k ⟶ w₀, range (i.app k).hom =
      (range (i.app w₀).hom).comap (X.obj.map f).hom) (S : Subobject X) :
    S ≤ intersectionSubobject p e r L i he hr hc ↔
      X.vertexSubobject w₀ S ≤ Subobject.mk (i.app w₀) := by
  rw [← vertexSubobject_intersectionSubobject p e r L i he hr hc]
  rw [intersectionSubobject, ObjectProperty.FullSubcategory.subobjectOfMono_eq]
  apply ObjectProperty.le_mk_iff_vertexSubobject_le
  intro k
  obtain ⟨f, hf⟩ := h k
  exact ⟨f, (CommSq.mk (i.naturality f)).isPullback_iff_range_eq_comap.mpr hf⟩

end CategoryTheory.Functor
