/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Intersection
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Intersection
public import TauCeti.Algebra.Category.ModuleCat.Subobject

/-!
# Evaluating subobjects of module diagrams at a vertex

The range of a subobject at a vertex is invariant under every loop there.
When each invariant submodule admits a largest lift among subobjects whose
range it bounds, taking these lifts gives a right adjoint to evaluation.
-/

public noncomputable section

open CategoryTheory LinearMap

universe u

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J R : Type*} [Category* J] [Ring R]
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} (X : P.FullSubcategory)

/-- Submodules at a vertex stable under all endomorphisms of the vertex. -/
abbrev invariantSubmodules (w : J) :=
  {S : Submodule R (X.obj.obj w) // ∀ g : w ⟶ w, S ∈ Module.End.invtSubmodule (X.obj.map g).hom}

variable [P.ι.PreservesMonomorphisms]

/-- Evaluation of a diagram subobject as a submodule at the given vertex. -/
def vertexRange (w : J) : Subobject X →o Submodule R (X.obj.obj w) :=
  (ModuleCat.subobjectModule (X.obj.obj w)).toOrderHom.comp (X.vertexSubobject w)

theorem vertexRange_eq (w : J) (S : Subobject X) :
    X.vertexRange w S = ModuleCat.subobjectModule (X.obj.obj w) (X.vertexSubobject w S) :=
  (rfl)

theorem vertexRange_apply (S : Subobject X) (w : J) :
    X.vertexRange w S = range (S.arrow.hom.app w).hom := by
  rw [vertexRange_eq, vertexSubobject_apply, ModuleCat.subobjectModule_mk]
  rfl

@[simp] theorem vertexRange_mk {Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] (w : J) :
    X.vertexRange w (Subobject.mk f) = range (f.hom.app w).hom := by
  rw [vertexRange_eq, vertexSubobject_mk, ModuleCat.subobjectModule_mk]
  rfl

/-- Naturality makes the range stable under every loop. -/
theorem vertexRange_invariant (S : Subobject X) {w : J} (g : w ⟶ w) :
    X.vertexRange w S ∈ Module.End.invtSubmodule (X.obj.map g).hom := by
  rw [vertexRange_apply]
  exact (S.arrow.hom.range_app_le_iInf_comap (w := w) le_rfl w).trans (iInf_le _ g)

/-- Evaluation with codomain restricted to invariant submodules. -/
def invariantVertexRange (w : J) : Subobject X →o X.invariantSubmodules w where
  toFun S := ⟨X.vertexRange w S, X.vertexRange_invariant S⟩
  monotone' _ _ h := (X.vertexRange w).monotone h

theorem invariantVertexRange_apply (w : J) (S : Subobject X) :
    X.invariantVertexRange w S = ⟨X.vertexRange w S, X.vertexRange_invariant S⟩ :=
  (rfl)

@[simp] theorem invariantVertexRange_val (w : J) (S : Subobject X) :
    (X.invariantVertexRange w S).val = X.vertexRange w S :=
  (rfl)

theorem le_iff_vertexRange_le (S T : Subobject X) :
    S ≤ T ↔ ∀ k, X.vertexRange k S ≤ X.vertexRange k T := by
  simp only [vertexRange_eq, OrderIso.le_iff_le, le_iff_vertexSubobject_le]

@[simp] theorem vertexRange_top (w : J) : X.vertexRange w ⊤ = ⊤ := by
  rw [← Subobject.mk_eq_top_of_isIso (𝟙 X), vertexRange_mk]
  exact LinearMap.range_id

theorem eq_top_iff_vertexRange_eq_top (T : Subobject X) :
    T = ⊤ ↔ ∀ k, X.vertexRange k T = ⊤ := by
  rw [← top_le_iff, le_iff_vertexRange_le]
  simp only [vertexRange_top, top_le_iff]

variable (w : J)

/-- Every invariant submodule has a lift obtained by taking the inverse images
along *all* arrows to the chosen vertex, including its loops. -/
def HasVertexIntersections : Prop :=
  ∀ S : X.invariantSubmodules w, ∃ T : Subobject X, ∀ k,
    X.vertexRange k T = ⨅ f : k ⟶ w, S.val.comap (X.obj.map f).hom

theorem hasVertexIntersections_iff :
    X.HasVertexIntersections w ↔ ∀ S : X.invariantSubmodules w, ∃ T : Subobject X, ∀ k,
      X.vertexRange k T = ⨅ f : k ⟶ w, S.val.comap (X.obj.map f).hom := Iff.rfl

omit [P.ι.PreservesMonomorphisms] in
theorem iInf_comap_eq_of_invariant (S : X.invariantSubmodules w) :
    (⨅ g : w ⟶ w, S.val.comap (X.obj.map g).hom) = S.val :=
  le_antisymm (X.obj.iInf_comap_end_le S.val)
    (le_iInf fun g ↦ (Module.End.mem_invtSubmodule _).mp (S.property g))

theorem le_iff_vertexRange_le_of_iInf (S : X.invariantSubmodules w) (T : Subobject X)
    (hT : ∀ k, X.vertexRange k T = ⨅ f : k ⟶ w, S.val.comap (X.obj.map f).hom)
    (A : Subobject X) :
    A ≤ T ↔ X.vertexRange w A ≤ S.val := by
  refine ⟨fun h ↦ ((X.vertexRange w).monotone h).trans_eq
    ((hT w).trans (X.iInf_comap_eq_of_invariant w S)), fun h ↦ ?_⟩
  rw [le_iff_vertexRange_le]
  rw [vertexRange_apply] at h
  intro k
  rw [hT, vertexRange_apply]
  exact A.arrow.hom.range_app_le_iInf_comap h k

variable (h : X.HasVertexIntersections w)

/-- Taking the largest lift embeds the invariant submodules into diagram subobjects. -/
def invariantVertexEmbedding : X.invariantSubmodules w ↪o Subobject X :=
  OrderEmbedding.ofMapLEIff (fun S ↦ (h S).choose) fun S T ↦ by
    rw [X.le_iff_vertexRange_le_of_iInf w T _ (h T).choose_spec, (h S).choose_spec,
      X.iInf_comap_eq_of_invariant]
    rfl

theorem invariantVertexEmbedding_apply (S : X.invariantSubmodules w) :
    X.invariantVertexEmbedding w h S = ((X.hasVertexIntersections_iff w).mp h S).choose :=
  (rfl)

theorem vertexRange_invariantVertexEmbedding_eq_iInf (S : X.invariantSubmodules w) (k : J) :
    X.vertexRange k (X.invariantVertexEmbedding w h S) =
      ⨅ f : k ⟶ w, S.val.comap (X.obj.map f).hom :=
  (h S).choose_spec k

/-- Along an edge which generates all maps to the chosen vertex, the lift is cartesian. -/
theorem vertexRange_invariantVertexEmbedding_eq_comap (S : X.invariantSubmodules w)
    {k l : J} (p : k ⟶ l)
    (hp : ∀ f : k ⟶ w, ∃ g : l ⟶ w, X.obj.map f = X.obj.map p ≫ X.obj.map g) :
    X.vertexRange k (X.invariantVertexEmbedding w h S) =
      (X.vertexRange l (X.invariantVertexEmbedding w h S)).comap (X.obj.map p).hom := by
  rw [vertexRange_invariantVertexEmbedding_eq_iInf, vertexRange_invariantVertexEmbedding_eq_iInf,
    X.obj.iInf_comap_eq_comap_iInf S.val p hp]

/-- Containment in the largest lift is detected at the chosen vertex. -/
theorem le_invariantVertexEmbedding_iff (A : Subobject X) (S : X.invariantSubmodules w) :
    A ≤ X.invariantVertexEmbedding w h S ↔ X.vertexRange w A ≤ S.val :=
  X.le_iff_vertexRange_le_of_iInf w S _ (h S).choose_spec A

/-- Evaluation at the chosen vertex recovers the prescribed submodule. -/
@[simp] theorem vertexRange_invariantVertexEmbedding (S : X.invariantSubmodules w) :
    X.vertexRange w (X.invariantVertexEmbedding w h S) = S.val :=
  ((h S).choose_spec w).trans (X.iInf_comap_eq_of_invariant w S)

/-- Identify the lift with any subobject satisfying its universal property. -/
theorem invariantVertexEmbedding_eq (S : X.invariantSubmodules w) (T : Subobject X)
    (hT : ∀ A : Subobject X, A ≤ T ↔ X.vertexRange w A ≤ S.val) :
    X.invariantVertexEmbedding w h S = T :=
  eq_of_forall_le_iff fun A ↦ (X.le_invariantVertexEmbedding_iff w h A S).trans (hT A).symm

/-- Vertex evaluation and largest lift form a Galois insertion. -/
def invariantVertexInsertion :
    GaloisInsertion (X.invariantVertexRange w) (X.invariantVertexEmbedding w h) :=
  GaloisConnection.toGaloisInsertion
    (fun A S ↦ (X.le_invariantVertexEmbedding_iff w h A S).symm)
    (fun S ↦ (X.vertexRange_invariantVertexEmbedding w h S).ge)

@[simp] theorem invariantVertexRange_invariantVertexEmbedding (S : X.invariantSubmodules w) :
    X.invariantVertexRange w (X.invariantVertexEmbedding w h S) = S :=
  (X.invariantVertexInsertion w h).l_u_eq S

end CategoryTheory.ObjectProperty.FullSubcategory
