/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Subobject.VertexRange
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Stability
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Defects

import QPainleve.Algebra.Category.ModuleCat.Index
import QPainleve.Algebra.Category.ModuleCat.Pullback

/-!
# Index inequalities on actual subobjects of diagrams

Within a full subcategory of diagrams with finite defects, the index
can only increase on replacing the local images by full inverse images.
This gives a stability test whenever the intersections exist.
-/

public section

open CategoryTheory CategoryTheory.Functor LinearMap Submodule

universe u

namespace CategoryTheory.ObjectProperty.FullSubcategory

section Ring

variable {J R : Type*} [Category* J] [Ring R] [IsNoetherianRing R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "G" X:arg p:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))

variable (hP : P ≤ finiteDiagramDefects p e)
    (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

include hP hq hp in
/-- The diagonal for every invariant subspace of a diagram admitting
intersections has finite defects. Its index is the gluing index of the
largest lift. -/
theorem finite_and_index_invariantVertexEmbedding
    (h : X.HasVertexIntersections w) (S : X.obj.invariantSubmodules w) :
    Module.Finite R (ker (LinearMap.pi fun i ↦
      (((Steps X.obj p) i).comap S.val.subtype).mkQ)) ∧
    Module.Finite R ((∀ i, S.val ⧸ ((Steps X.obj p) i).comap S.val.subtype) ⧸
      range (LinearMap.pi fun i ↦ (((Steps X.obj p) i).comap S.val.subtype).mkQ)) ∧
    diagonalIndex (Steps X.obj p) S.val =
      (G (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)).obj p).index := by
  let T := X.invariantVertexEmbedding w h S
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have (i : ι) : Mono (X.obj.map (p i)) := (ModuleCat.mono_iff_injective _).mpr (hq i)
  obtain ⟨⟨hk, hc⟩, -⟩ :=
    (finiteDiagramDefects_iff p e _).mp (hP _ (Subobject.underlying.obj T).property)
  have hS := X.vertexRange_invariantVertexEmbedding w h S
  rw [vertexRange_apply] at hS
  have hs (i : ι) := X.vertexRange_invariantVertexEmbedding_eq_comap w h S (p i) (hp i)
  simp only [vertexRange_apply] at hs
  obtain ⟨hfin, he⟩ :=
    X.obj.finite_iff_and_index_gluingDifference_eq_diagonalIndex_of_saturated p T.arrow.hom
      (fun i ↦ (ModuleCat.mono_iff_injective _).mp
        (mono_of_mono_fac (T.arrow.hom.naturality (p i)))) hs S.val hS
  obtain ⟨hk', hc'⟩ := hfin.mp ⟨hk, hc⟩
  exact ⟨hk', hc', he.symm⟩

end Ring

variable {J R : Type*} [Category* J] [DivisionRing R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "G" X:arg p:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable (hP : P ≤ finiteDiagramDefects p e)
    (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

local notation "Underlying" T:arg => FullSubcategory.obj (Subobject.underlying.obj T)

include hP hq in
/-- Enlarging a subobject to the intersection over its common image can
only increase the gluing index. Equality detects the inverse image
condition at each of the selected vertices separately. -/
theorem index_gluingDifference_le_diagonalIndex_vertexRange
    (T : Subobject X) :
    (G (Underlying T) p).index ≤ diagonalIndex (Steps X.obj p) (X.vertexRange w T) ∧
      (diagonalIndex (Steps X.obj p) (X.vertexRange w T) = (G (Underlying T) p).index ↔
        ∀ i, X.vertexRange (j i) T = (X.vertexRange w T).comap (X.obj.map (p i)).hom) := by
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have (i : ι) : Mono (X.obj.map (p i)) := (ModuleCat.mono_iff_injective _).mpr (hq i)
  have hy (i : ι) : Mono ((Underlying T).map (p i)) :=
    mono_of_mono_fac (T.arrow.hom.naturality (p i))
  have := ((finiteDiagramDefects_iff p e _).mp (hP _ (Subobject.underlying.obj T).property)).1.2
  have hk := ((finiteDiagramDefects_iff p e _).mp (hP _ X.property)).1.1
  rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hq)] at hk
  have := finiteDimensional_ker_pi_mkQ_comap (Steps X.obj p)
    (range (T.arrow.hom.app w).hom).injective_subtype
  obtain ⟨hl, he⟩ := index_gluingDifference_le_diagonalIndex_range
    (P := Steps X.obj p) (p := fun i ↦ ((Underlying T).map (p i)).hom)
    ((ModuleCat.mono_iff_injective (T.arrow.hom.app w)).mp inferInstance)
    (fun i ↦ range_le_comap_range_of_comp_eq
      (congrArg ModuleCat.Hom.hom (T.arrow.hom.naturality (p i))))
    (fun i ↦ (ModuleCat.mono_iff_injective _).mp (hy i))
  simp only [vertexRange_apply]
  refine ⟨hl, he.trans (funext_iff.trans (forall_congr' fun i ↦ ?_))⟩
  let sq := CommSq.mk (T.arrow.hom.naturality (p i))
  exact sq.flip.isPullback_iff_range_eq_comap.symm.trans
    (IsPullback.flip_iff.trans sq.isPullback_iff_range_eq_comap)

include hP hq in
/-- Stability bounds all subobjects with deficient common image. The
subobjects need not themselves be intersections. -/
theorem index_gluingDifference_nonpos_of_vertexRange_ne_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    (T : Subobject X) (ht : X.vertexRange w T ≠ ⊤) :
    (G (Underlying T) p).index ≤ 0 :=
  (X.index_gluingDifference_le_diagonalIndex_vertexRange p e hP hq T).1.trans
    (hs.nonpos ht (X.vertexRange_mem_invtSubmodule T))

include hP hq hp in
/-- It suffices to test the canonical intersection subobjects over
nonzero proper invariant subspaces. -/
theorem isIndexStable_iff_forall_invariantVertexEmbedding
    (h : X.HasVertexIntersections w) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
        (G (Subobject.underlying.obj (X.invariantVertexEmbedding w h S)).obj p).index ≤ 0 := by
  constructor
  · intro hs S _ ht
    apply X.index_gluingDifference_nonpos_of_vertexRange_ne_top p e hP hq hs
    rwa [vertexRange_invariantVertexEmbedding]
  · intro ht
    rw [isIndexStable_iff]
    intro S hb hs hv
    obtain ⟨hk, hc, hi⟩ := X.finite_and_index_invariantVertexEmbedding p e hP hq hp h ⟨S, hv⟩
    exact ⟨hk, hc, hi.trans_le (ht ⟨S, hv⟩ hb hs)⟩

include hP hq hp in
/-- A numerical test on all monomorphisms. The test may select any
monos with proper common image, provided it includes the intersection
over each nonzero proper invariant submodule. -/
theorem isIndexStable_iff_forall_selected_mono
    (h : X.HasVertexIntersections w)
    (Q : ∀ ⦃Y : P.FullSubcategory⦄, (Y ⟶ X) → Prop)
    (hq₁ : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → Q f →
      range (f.hom.app w).hom ≠ ⊤)
    (hq₂ : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Q (X.invariantVertexEmbedding w h S).arrow) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f →
        Q f → (G Y.obj p).index ≤ 0 := by
  constructor
  · intro hs Y f hf hy
    have hn : X.vertexRange w (Subobject.mk f) ≠ ⊤ := by
      rw [vertexRange_mk]
      exact hq₁ f hf hy
    let τ := NatTrans.gluingDifference fun i ↦ (evaluation J (ModuleCat R)).map (p i)
    have he := τ.index_app_eq_of_iso (P.ι.mapIso (Subobject.underlyingIso f))
    refine le_trans (le_of_eq ?_)
      (X.index_gluingDifference_nonpos_of_vertexRange_ne_top p e hP hq hs _ hn)
    simpa only [τ, NatTrans.gluingDifference_app_hom] using! he.symm
  · intro ht
    rw [X.isIndexStable_iff_forall_invariantVertexEmbedding p e hP hq hp h]
    exact fun S hb hs ↦ ht _ inferInstance (hq₂ S hb hs)

include hP hq hp in
/-- Testing the sign on subobjects is equivalent to stability as soon as
the full subcategory contains the intersections of this diagram. -/
theorem isIndexStable_iff_forall_subobject_of_hasVertexIntersections
    (h : X.HasVertexIntersections w) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ T : Subobject X, X.vertexRange w T ≠ ⊤ → (G (Underlying T) p).index ≤ 0 := by
  refine ⟨X.index_gluingDifference_nonpos_of_vertexRange_ne_top p e hP hq, ?_⟩
  intro ht
  rw [X.isIndexStable_iff_forall_invariantVertexEmbedding p e hP hq hp h]
  intro S _ hs
  apply ht
  rwa [vertexRange_invariantVertexEmbedding]

include hP hq in
/-- At index one, positivity detects fullness exactly at the vertices
contributing to the gluing map. Other vertices may still change. -/
theorem index_gluingDifference_pos_iff_vertexRange_eq_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    (hi : (G X.obj p).index = 1) (T : Subobject X) :
    0 < (G (Underlying T) p).index ↔
      X.vertexRange w T = ⊤ ∧ ∀ i, X.vertexRange (j i) T = ⊤ := by
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have := ((finiteDiagramDefects_iff p e _).mp (hP _ (Subobject.underlying.obj T).property)).1.2
  have hinj (k : J) := (ModuleCat.mono_iff_injective (T.arrow.hom.app k)).mp inferInstance
  refine (hs.index_gluingDifference_pos_iff_bijective hi hq (hinj w) (fun i ↦ hinj (j i))
    (fun g ↦ by rw [← vertexRange_apply]; exact X.vertexRange_mem_invtSubmodule T g)
    (fun i ↦ congrArg ModuleCat.Hom.hom (T.arrow.hom.naturality (p i)))).trans ?_
  simp only [Function.Bijective, hinj, true_and, vertexRange_apply, range_eq_top]

include hP hq hp in
/-- If the gluing vertices cover the diagram, the sign test at index
one is exactly the test on every proper subobject. -/
theorem isIndexStable_iff_forall_proper_subobject_of_cover
    (h : X.HasVertexIntersections w) (hi : (G X.obj p).index = 1)
    (hcover : ∀ k, k = w ∨ ∃ i, k = j i) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ T : Subobject X, T ≠ ⊤ → (G (Underlying T) p).index ≤ 0 := by
  constructor
  · intro hs T ht
    apply le_of_not_gt
    rw [X.index_gluingDifference_pos_iff_vertexRange_eq_top p e hP hq hs hi]
    rintro ⟨hw, hj⟩
    apply ht
    rw [eq_top_iff_vertexRange_eq_top]
    intro k
    rcases hcover k with rfl | ⟨i, rfl⟩
    · exact hw
    · exact hj i
  · rw [X.isIndexStable_iff_forall_subobject_of_hasVertexIntersections p e hP hq hp h]
    exact fun ht T hw ↦ ht T fun hT ↦ hw (hT ▸ X.vertexRange_top w)

end CategoryTheory.ObjectProperty.FullSubcategory
