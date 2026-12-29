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
Its derived gluing fibre has Euler characteristic the induced diagonal index
over any ring. Test the sign on arbitrary subobjects in the
same category, without imposing saturation on the test objects.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open TauCeti.DerivedDeRham LinearMap Submodule

universe u v v'

namespace CategoryTheory.ObjectProperty.FullSubcategory

section Ring

variable {J R : Type*} [Category* J] [Ring R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))

variable (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

include hq hp in
/-- The intersection subobject realizes the induced index on the derived side. -/
theorem homologyEulerChar_invariantVertexEmbedding
    (h : X.HasVertexIntersections w) (S : X.obj.invariantSubmodules w)
    {U : DerivedCategory (ModuleCat.{u} R)}
    (hU : (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)).obj.IsGluingFiber p U) :
    homologyEulerChar U = diagonalIndex (Steps X.obj p) S.val :=
  hU.homologyEulerChar_eq_index.trans
    (X.finite_iff_and_index_invariantVertexEmbedding p hq hp h S).2

end Ring

variable {J R : Type*} [Category* J] [DivisionRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

local notation "Underlying" T:arg => FullSubcategory.obj (Subobject.underlying.obj T)
local notation "G" X:arg p:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "SubCoker" T:arg p:arg => (_ ⧸ range (G (Underlying T) p))

include hq in
/-- The intersection index bounds the Euler characteristic even for
nonsaturated subobjects. Equality detects cartesian squares at the selected edges. -/
theorem homologyEulerChar_le_diagonalIndex_vertexRange (T : Subobject X)
    [Module.Finite R (ker (LinearMap.pi fun i ↦
      (((Steps X.obj p) i).comap (X.vertexRange w T).subtype).mkQ))]
    [Module.Finite R (SubCoker T p)]
    {U : DerivedCategory (ModuleCat.{u} R)} (hU : (Underlying T).IsGluingFiber p U) :
    homologyEulerChar U ≤ diagonalIndex (Steps X.obj p) (X.vertexRange w T) ∧
      (diagonalIndex (Steps X.obj p) (X.vertexRange w T) = homologyEulerChar U ↔
        ∀ i, X.vertexRange (j i) T = (X.vertexRange w T).comap (X.obj.map (p i)).hom) := by
  rw [hU.homologyEulerChar_eq_index]
  exact X.index_gluingDifference_le_diagonalIndex_vertexRange p hq T

include hq in
/-- At Euler characteristic one the sign detects which subobjects
preserve every vertex entering the gluing map. -/
theorem homologyEulerChar_pos_iff_vertexRange_eq_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    {V : DerivedCategory (ModuleCat.{u} R)} (hV : X.obj.IsGluingFiber p V)
    (hi : homologyEulerChar V = 1)
    (T : Subobject X) [Module.Finite R (SubCoker T p)] {U : DerivedCategory (ModuleCat.{u} R)}
    (hU : (Underlying T).IsGluingFiber p U) :
    0 < homologyEulerChar U ↔ X.vertexRange w T = ⊤ ∧ ∀ i, X.vertexRange (j i) T = ⊤ := by
  rw [hV.homologyEulerChar_eq_index] at hi
  rw [hU.homologyEulerChar_eq_index]
  exact X.index_gluingDifference_pos_iff_vertexRange_eq_top p hq hs hi T

include hq hp in
/-- Transport the index test to numerical functions on the heart. The
open weight interval selects only proper images and includes the canonical
lifts of all nonzero proper invariant submodules. These lifts need finite
gluing kernels. Only objects in the interval need finite gluing cokernels
and a comparison with gluing fibres. -/
theorem isIndexStable_iff_forall_mono_weight_mem_Ioo
    (h : X.HasVertexIntersections w) {B : Type*} [Preorder B] [Zero B]
    (r : P.FullSubcategory → B) (d : B) (χ : P.FullSubcategory → ℤ)
    (hr : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f →
      r Y ∈ Set.Ioo 0 d → range (f.hom.app w).hom ≠ ⊤)
    (hl : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      r (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)) ∈ Set.Ioo 0 d)
    (hk : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Module.Finite R (ker (G (Underlying (X.invariantVertexEmbedding w h S)) p)))
    (hc : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → r Y ∈ Set.Ioo 0 d →
      Module.Finite R (_ ⧸ range (G Y.obj p)))
    (hχ : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → r Y ∈ Set.Ioo 0 d →
      ∃ U, Y.obj.IsGluingFiber p U ∧ χ Y = homologyEulerChar U) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → r Y ∈ Set.Ioo 0 d → χ Y ≤ 0 := by
  let Q : ∀ ⦃Y : P.FullSubcategory⦄, (Y ⟶ X) → Prop := fun ⦃Y⦄ _ ↦ r Y ∈ Set.Ioo 0 d
  rw [X.isIndexStable_iff_forall_selected_mono p hq hp h Q hr hl hk hc]
  refine forall_congr' fun Y ↦ forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_
  change (r Y ∈ Set.Ioo 0 d → _) ↔ _
  refine forall_congr' fun hy ↦ ?_
  obtain ⟨U, hU, he⟩ := hχ f hf hy
  rw [he, hU.homologyEulerChar_eq_index]

include hq hp in
/-- It suffices to realize the numerical character on the open weight interval
by perfect gluing fibres. Intersection subobjects in the interval supply the
necessary kernel bounds even when other subobjects are not saturated. -/
theorem isIndexStable_iff_of_perfect_gluingFiber
    (h : X.HasVertexIntersections w) {B : Type*} [Preorder B] [Zero B]
    (r : P.FullSubcategory → B) (d : B) (χ : P.FullSubcategory → ℤ)
    (hr : ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ X), Mono f →
      r A ∈ Set.Ioo 0 d → range (f.hom.app w).hom ≠ ⊤)
    (hl : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      r (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)) ∈ Set.Ioo 0 d)
    (hχ : ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ X), Mono f → r A ∈ Set.Ioo 0 d →
      ∃ U, A.obj.IsGluingFiber p U ∧ IsPerfect R U ∧ χ A = homologyEulerChar U) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ X), Mono f → r A ∈ Set.Ioo 0 d → χ A ≤ 0 := by
  refine X.isIndexStable_iff_forall_mono_weight_mem_Ioo p hq hp h r d χ hr hl ?_ ?_ ?_
  · intro S h₀ h₁
    let T := X.invariantVertexEmbedding w h S
    obtain ⟨_, hG, hU, -⟩ := hχ T.arrow inferInstance (hl S h₀ h₁)
    exact (hG.isPerfect_iff.mp hU).1
  · intro A f hf hw
    obtain ⟨_, hG, hU, -⟩ := hχ f hf hw
    exact (hG.isPerfect_iff.mp hU).2
  · intro A f hf hw
    obtain ⟨U, hG, -, hu⟩ := hχ f hf hw
    exact ⟨U, hG, hu⟩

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
