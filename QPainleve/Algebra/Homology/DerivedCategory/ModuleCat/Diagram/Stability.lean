/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Gluing
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Subobject.LocalizedIntersection

/-!
# Index stability via the Euler characteristic of gluing fibres

Intersection with a loop-invariant subspace gives a genuine subobject.
Its derived gluing fibre is perfect and has Euler characteristic the
induced diagonal index. Test the sign on arbitrary subobjects in the
same category, without imposing saturation on the test objects.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open TauCeti.DerivedDeRham LinearMap Submodule

universe u v v'

namespace CategoryTheory.ObjectProperty.FullSubcategory

section Semisimple

variable {J R : Type*} [Category* J] [Ring R] [IsSemisimpleRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))

variable (hP : P ≤ finiteDiagramDefects p e)
    (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

include hP hq hp in
/-- The intersection subobject realizes the induced index on the derived side. -/
theorem isPerfect_and_homologyEulerChar_invariantVertexEmbedding
    (h : X.HasVertexIntersections w) (S : X.obj.invariantSubmodules w)
    {U : DerivedCategory (ModuleCat.{u} R)}
    (hU : (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)).obj.IsGluingFiber p U) :
    IsPerfect R U ∧ homologyEulerChar U = diagonalIndex (Steps X.obj p) S.val := by
  refine ⟨hU.isPerfect_of_finiteDiagramDefects (hP _
    (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)).property),
    hU.homologyEulerChar_eq_index.trans ?_⟩
  exact (X.finite_and_index_invariantVertexEmbedding p e hP hq hp h S).2.2.symm

end Semisimple

variable {J R : Type*} [Category* J] [DivisionRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable (hP : P ≤ finiteDiagramDefects p e)
    (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

local notation "Underlying" T:arg => FullSubcategory.obj (Subobject.underlying.obj T)

include hP hq in
/-- The intersection index bounds the Euler characteristic even for
nonsaturated subobjects. Equality detects cartesian squares at the selected edges. -/
theorem homologyEulerChar_le_diagonalIndex_vertexRange (T : Subobject X)
    {U : DerivedCategory (ModuleCat.{u} R)} (hU : (Underlying T).IsGluingFiber p U) :
    homologyEulerChar U ≤ diagonalIndex (Steps X.obj p) (X.vertexRange w T) ∧
      (diagonalIndex (Steps X.obj p) (X.vertexRange w T) = homologyEulerChar U ↔
        ∀ i, X.vertexRange (j i) T = (X.vertexRange w T).comap (X.obj.map (p i)).hom) := by
  rw [hU.homologyEulerChar_eq_index]
  exact X.index_gluingDifference_le_diagonalIndex_vertexRange p e hP hq T

include hP hq in
/-- At Euler characteristic one the sign detects which subobjects
preserve every vertex entering the gluing map. -/
theorem homologyEulerChar_pos_iff_vertexRange_eq_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    {V : DerivedCategory (ModuleCat.{u} R)} (hV : X.obj.IsGluingFiber p V)
    (hi : homologyEulerChar V = 1)
    (T : Subobject X) {U : DerivedCategory (ModuleCat.{u} R)}
    (hU : (Underlying T).IsGluingFiber p U) :
    0 < homologyEulerChar U ↔ X.vertexRange w T = ⊤ ∧ ∀ i, X.vertexRange (j i) T = ⊤ := by
  rw [hV.homologyEulerChar_eq_index] at hi
  rw [hU.homologyEulerChar_eq_index]
  exact X.index_gluingDifference_pos_iff_vertexRange_eq_top p e hP hq hs hi T

include hP hq hp in
/-- Transport the index test to numerical functions on the heart. The
open weight interval detects nonzero proper common images. Only the
objects in that interval have to be compared with gluing fibres. -/
theorem isIndexStable_iff_forall_mono_weight_mem_Ioo
    (h : X.HasVertexIntersections w) {B : Type*} [Preorder B] [Zero B]
    (r : P.FullSubcategory → B) (d : B) (χ : P.FullSubcategory → ℤ)
    (hr : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f →
      (r Y ∈ Set.Ioo 0 d ↔ range (f.hom.app w).hom ≠ ⊥ ∧ range (f.hom.app w).hom ≠ ⊤))
    (hχ : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → r Y ∈ Set.Ioo 0 d →
      ∃ U, Y.obj.IsGluingFiber p U ∧ χ Y = homologyEulerChar U) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → r Y ∈ Set.Ioo 0 d → χ Y ≤ 0 := by
  let Q : ∀ ⦃Y : P.FullSubcategory⦄, (Y ⟶ X) → Prop := fun ⦃Y⦄ _ ↦ r Y ∈ Set.Ioo 0 d
  have hq₂ (S : X.obj.invariantSubmodules w) (hb : S.val ≠ ⊥) (ht : S.val ≠ ⊤) :
      Q (X.invariantVertexEmbedding w h S).arrow := by
    apply (hr (X.invariantVertexEmbedding w h S).arrow inferInstance).mpr
    rw [← vertexRange_apply, vertexRange_invariantVertexEmbedding]
    exact ⟨hb, ht⟩
  rw [X.isIndexStable_iff_forall_selected_mono p e hP hq hp h Q
    (fun _ f hf hQ ↦ ((hr f hf).mp hQ).2) hq₂]
  refine forall_congr' fun Y ↦ forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_
  change (r Y ∈ Set.Ioo 0 d → _) ↔ _
  refine forall_congr' fun hy ↦ ?_
  obtain ⟨U, hU, he⟩ := hχ f hf hy
  rw [he, hU.homologyEulerChar_eq_index]

end CategoryTheory.ObjectProperty.FullSubcategory

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J R : Type*} [Category* J] [DivisionRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {K : Type*} {c d : K → J} (r : ∀ l, c l ⟶ d l)
    {D : K → Type*} [∀ l, Category* (D l)] (L : ∀ l, ModuleCat.{u} R ⥤ D l)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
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

/-- A stability criterion with the actual derived gluing comparison.
Existence and perfectness of the fibres are automatic for every test object. -/
theorem isIndexStable_iff_hasVertexIntersections_and_forall_gluingFiber :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      X.HasVertexIntersections w ∧
      ∀ T : Subobject X, X.vertexRange w T ≠ ⊤ →
        ∀ U, (Subobject.underlying.obj T).obj.IsGluingFiber p U → homologyEulerChar U ≤ 0 := by
  rw [X.isIndexStable_iff_hasVertexIntersections_and_forall_subobject p e r L hq hp he hr]
  refine and_congr_right fun _ ↦ forall_congr' fun T ↦ forall_congr' fun _ ↦ ?_
  constructor
  · intro ht U hU
    exact hU.homologyEulerChar_eq_index.trans_le ht
  · intro ht
    obtain ⟨U, hU⟩ := (Subobject.underlying.obj T).obj.exists_isGluingFiber p
    exact hU.homologyEulerChar_eq_index.symm.trans_le (ht U hU)

end CategoryTheory.ObjectProperty.FullSubcategory
