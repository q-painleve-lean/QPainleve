/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Subobject.VertexRange
public import QPainleve.Algebra.Category.ModuleCat.Diagram.Stability

import QPainleve.Algebra.Category.ModuleCat.Pullback

/-!
# Index inequalities on actual subobjects of diagrams

The gluing index of an intersection equals its diagonal index over any ring.
Over a division ring, a finite ambient kernel and finite tested cokernel suffice
for the comparison with arbitrary subobjects. Sign tests use only the tested
cokernels and, for the converse, the kernels of the canonical lifts.
-/

public section

open CategoryTheory CategoryTheory.Functor LinearMap Submodule

universe u

namespace CategoryTheory.ObjectProperty.FullSubcategory

local notation "Underlying" T:arg => FullSubcategory.obj (Subobject.underlying.obj T)
local notation "G" X:arg p:arg =>
  gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "Coker" X:arg p:arg => (_ ⧸ LinearMap.range (G X p))
local notation "SubCoker" T:arg p:arg => Coker (Underlying T) p

section Ring

variable {J R : Type*} [Category* J] [Ring R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))

variable (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

include hq hp in
/-- The diagonal and the gluing map of the largest lift have finite defects
simultaneously. Their indices agree over any ring, even without finiteness. -/
theorem finite_iff_and_index_invariantVertexEmbedding
    (h : X.HasVertexIntersections w) (S : X.obj.invariantSubmodules w) :
    (Module.Finite R (ker (G (Underlying (X.invariantVertexEmbedding w h S)) p)) ∧
      Module.Finite R (Coker (Underlying (X.invariantVertexEmbedding w h S)) p) ↔
      Module.Finite R (ker (LinearMap.pi fun i ↦
        (((Steps X.obj p) i).comap S.val.subtype).mkQ)) ∧
      Module.Finite R ((∀ i, S.val ⧸ ((Steps X.obj p) i).comap S.val.subtype) ⧸
        range (LinearMap.pi fun i ↦ (((Steps X.obj p) i).comap S.val.subtype).mkQ))) ∧
    (G (Underlying (X.invariantVertexEmbedding w h S)) p).index =
      diagonalIndex (Steps X.obj p) S.val := by
  let T := X.invariantVertexEmbedding w h S
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have (i : ι) : Mono (X.obj.map (p i)) := (ModuleCat.mono_iff_injective _).mpr (hq i)
  have hS := X.vertexRange_invariantVertexEmbedding w h S
  rw [vertexRange_apply] at hS
  have hs (i : ι) := X.vertexRange_invariantVertexEmbedding_eq_comap w h S (p i) (hp i)
  simp only [vertexRange_apply] at hs
  exact X.obj.finite_iff_and_index_gluingDifference_eq_diagonalIndex_of_saturated p T.arrow.hom
    (fun i ↦ (ModuleCat.mono_iff_injective _).mp
      (mono_of_mono_fac (T.arrow.hom.naturality (p i)))) hs S.val hS

end Ring

variable {J R : Type*} [Category* J] [DivisionRing R]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (X : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable (hq : ∀ i, Function.Injective (X.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, X.obj.map f = X.obj.map (p i) ≫ X.obj.map g)

include hq in
/-- Enlarging a subobject to the intersection over its common image can
only increase the gluing index. Equality detects the inverse image
condition at each of the selected vertices separately. -/
theorem index_gluingDifference_le_diagonalIndex_vertexRange
    (T : Subobject X) [hk : Module.Finite R (ker (G X.obj p))]
    [Module.Finite R (SubCoker T p)] :
    (G (Underlying T) p).index ≤ diagonalIndex (Steps X.obj p) (X.vertexRange w T) ∧
      (diagonalIndex (Steps X.obj p) (X.vertexRange w T) = (G (Underlying T) p).index ↔
        ∀ i, X.vertexRange (j i) T = (X.vertexRange w T).comap (X.obj.map (p i)).hom) := by
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have (i : ι) : Mono (X.obj.map (p i)) := (ModuleCat.mono_iff_injective _).mpr (hq i)
  have hy (i : ι) : Mono ((Underlying T).map (p i)) :=
    mono_of_mono_fac (T.arrow.hom.naturality (p i))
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

include hq in
/-- Stability bounds subobjects with deficient common image. The subobjects
need not themselves be intersections. -/
theorem index_gluingDifference_nonpos_of_vertexRange_ne_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    (T : Subobject X) (ht : X.vertexRange w T ≠ ⊤)
    [Module.Finite R (SubCoker T p)] : (G (Underlying T) p).index ≤ 0 := by
  rw [vertexRange_apply] at ht
  have : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have (l : ι) : Mono (X.obj.map (p l)) := (ModuleCat.mono_iff_injective _).mpr (hq l)
  exact X.obj.index_gluingDifference_nonpos_of_not_surjective p hs T.arrow.hom
    (fun l ↦ (ModuleCat.mono_iff_injective _).mp
      (mono_of_mono_fac (T.arrow.hom.naturality (p l))))
    (mt range_eq_top.mpr ht)

include hq hp in
/-- It suffices to test the canonical intersection subobjects over
nonzero proper invariant subspaces. -/
theorem isIndexStable_iff_forall_invariantVertexEmbedding
    (h : X.HasVertexIntersections w)
    (hf : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Module.Finite R (ker (G (Underlying (X.invariantVertexEmbedding w h S)) p)) ∧
      Module.Finite R (Coker (Underlying (X.invariantVertexEmbedding w h S)) p)) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
        (G (Underlying (X.invariantVertexEmbedding w h S)) p).index ≤ 0 := by
  constructor
  · intro hs S _ ht
    rw [(X.finite_iff_and_index_invariantVertexEmbedding p hq hp h S).2]
    exact hs.nonpos ht S.property
  · intro ht
    rw [isIndexStable_iff]
    intro S hb hs hv
    obtain ⟨hfin, hi⟩ := X.finite_iff_and_index_invariantVertexEmbedding p hq hp h ⟨S, hv⟩
    obtain ⟨hk, hc⟩ := hfin.mp (hf ⟨S, hv⟩ hb hs)
    exact ⟨hk, hc, hi.symm.trans_le (ht ⟨S, hv⟩ hb hs)⟩

include hq hp in
/-- A numerical test on all monomorphisms. The test may select any
monos with proper common image, provided it includes the intersection
over each nonzero proper invariant submodule. Only these intersections
need finite kernels, and only selected monos need finite cokernels. -/
theorem isIndexStable_iff_forall_selected_mono
    (h : X.HasVertexIntersections w)
    (Q : ∀ ⦃Y : P.FullSubcategory⦄, (Y ⟶ X) → Prop)
    (hq₁ : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → Q f →
      range (f.hom.app w).hom ≠ ⊤)
    (hq₂ : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Q (X.invariantVertexEmbedding w h S).arrow)
    (hk : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Module.Finite R (ker (G (Underlying (X.invariantVertexEmbedding w h S)) p)))
    (hc : ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f → Q f →
      Module.Finite R (Coker Y.obj p)) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ ⦃Y : P.FullSubcategory⦄ (f : Y ⟶ X), Mono f →
        Q f → (G Y.obj p).index ≤ 0 := by
  constructor
  · intro hs Y f hf hy
    have := hc f hf hy
    have : Mono f.hom := P.ι.map_mono f
    have (l : ι) : Mono (X.obj.map (p l)) := (ModuleCat.mono_iff_injective _).mpr (hq l)
    exact X.obj.index_gluingDifference_nonpos_of_not_surjective p hs f.hom
      (fun l ↦ (ModuleCat.mono_iff_injective _).mp
        (mono_of_mono_fac (f.hom.naturality (p l))))
      (mt range_eq_top.mpr (hq₁ f hf hy))
  · intro ht
    rw [X.isIndexStable_iff_forall_invariantVertexEmbedding p hq hp h
      (fun S hb hs ↦ ⟨hk S hb hs, hc _ inferInstance (hq₂ S hb hs)⟩)]
    exact fun S hb hs ↦ ht _ inferInstance (hq₂ S hb hs)

include hq hp in
/-- Testing the sign on subobjects is equivalent to stability as soon as
the full subcategory contains the intersections of this diagram. -/
theorem isIndexStable_iff_forall_subobject_of_hasVertexIntersections
    (h : X.HasVertexIntersections w)
    (hk : ∀ S : X.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      Module.Finite R (ker (G (Underlying (X.invariantVertexEmbedding w h S)) p)))
    (hc : ∀ T : Subobject X, X.vertexRange w T ≠ ⊤ →
      Module.Finite R (SubCoker T p)) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ T : Subobject X, X.vertexRange w T ≠ ⊤ → (G (Underlying T) p).index ≤ 0 := by
  constructor
  · intro hs T ht
    have := hc T ht
    exact X.index_gluingDifference_nonpos_of_vertexRange_ne_top p hq hs T ht
  · intro ht
    rw [X.isIndexStable_iff_forall_invariantVertexEmbedding p hq hp h
      (fun S hb hs ↦ ⟨hk S hb hs, hc _ (by rwa [vertexRange_invariantVertexEmbedding])⟩)]
    intro S _ hs
    apply ht
    rwa [vertexRange_invariantVertexEmbedding]

include hq in
/-- At index one, positivity detects fullness exactly at the vertices
contributing to the gluing map. Other vertices may still change. -/
theorem index_gluingDifference_pos_iff_vertexRange_eq_top
    (hs : IsIndexStable (Loops X.obj w) (Steps X.obj p))
    (hi : (G X.obj p).index = 1) (T : Subobject X)
    [Module.Finite R (SubCoker T p)] :
    0 < (G (Underlying T) p).index ↔
      X.vertexRange w T = ⊤ ∧ ∀ i, X.vertexRange (j i) T = ⊤ := by
  have hm : Mono T.arrow.hom := P.ι.map_mono T.arrow
  have hinj (k : J) := (ModuleCat.mono_iff_injective (T.arrow.hom.app k)).mp inferInstance
  refine (hs.index_gluingDifference_pos_iff_bijective hi hq (hinj w) (fun i ↦ hinj (j i))
    (fun g ↦ by rw [← vertexRange_apply]; exact X.vertexRange_mem_invtSubmodule T g)
    (fun i ↦ congrArg ModuleCat.Hom.hom (T.arrow.hom.naturality (p i)))).trans ?_
  simp only [Function.Bijective, hinj, true_and, vertexRange_apply, range_eq_top]

include hq hp in
/-- If the gluing vertices cover the diagram, the sign test at index
one is exactly the test on every proper subobject. -/
theorem isIndexStable_iff_forall_proper_subobject_of_cover
    (h : X.HasVertexIntersections w) (hi : (G X.obj p).index = 1)
    (hcover : ∀ k, k = w ∨ ∃ i, k = j i)
    (hc : ∀ T : Subobject X, T ≠ ⊤ → Module.Finite R (SubCoker T p)) :
    IsIndexStable (Loops X.obj w) (Steps X.obj p) ↔
      ∀ T : Subobject X, T ≠ ⊤ → (G (Underlying T) p).index ≤ 0 := by
  constructor
  · intro hs T ht
    have := hc T ht
    apply le_of_not_gt
    rw [X.index_gluingDifference_pos_iff_vertexRange_eq_top p hq hs hi]
    rintro ⟨hw, hj⟩
    apply ht
    rw [eq_top_iff_vertexRange_eq_top]
    intro k
    rcases hcover k with rfl | ⟨i, rfl⟩
    · exact hw
    · exact hj i
  · have hk := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos
      (show 0 < (G X.obj p).index by rw [hi]; exact zero_lt_one))
    rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hq)] at hk
    have hker (T : Subobject X) : Module.Finite R (ker (G (Underlying T) p)) := by
      have : Mono T.arrow.hom := P.ι.map_mono T.arrow
      have (i : ι) : Mono (X.obj.map (p i)) := (ModuleCat.mono_iff_injective _).mpr (hq i)
      have hy (i : ι) := (ModuleCat.mono_iff_injective _).mp
        (mono_of_mono_fac (T.arrow.hom.naturality (p i)))
      rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hy)]
      let f := (T.arrow.hom.app w).hom
      have := finiteDimensional_ker_pi_mkQ_comap (Steps X.obj p)
        ((ModuleCat.mono_iff_injective (T.arrow.hom.app w)).mp inferInstance)
      apply Submodule.finiteDimensional_of_le (S₂ :=
        ker (LinearMap.pi fun i ↦ (((Steps X.obj p) i).comap f).mkQ))
      simp only [ker_pi, ker_mkQ]
      exact iInf_mono fun i ↦ range_le_comap_range_of_comp_eq
        (congrArg ModuleCat.Hom.hom (T.arrow.hom.naturality (p i)))
    rw [X.isIndexStable_iff_forall_subobject_of_hasVertexIntersections p hq hp h
      (fun _ _ _ ↦ hker _)
      (fun T hw ↦ hc T fun hT ↦ hw (hT ▸ X.vertexRange_top w))]
    exact fun ht T hw ↦ ht T fun hT ↦ hw (hT ▸ X.vertexRange_top w)

end CategoryTheory.ObjectProperty.FullSubcategory
