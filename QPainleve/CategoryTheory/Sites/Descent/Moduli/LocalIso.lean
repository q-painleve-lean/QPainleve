/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import TauCeti.CategoryTheory.Sites.Grothendieck
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-! # Local representatives and equality of isomorphism classes -/

public section

open CategoryTheory Opposite Bicategory

universe u v w z

/-- A finite family of sections lifts along a locally surjective presheaf map
on a single covering sieve. -/
theorem CategoryTheory.Presheaf.exists_covering_lifts {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ Type z}
    (p : P ⟶ Q) [Presheaf.IsLocallySurjective J p]
    {U : C} {ι : Type*} [Finite ι] (y : ι → Q.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : ι → P.obj (op V),
      ∀ i, p.app _ (x i) = Q.map f.op (y i) := by
  let S (i : ι) := Presheaf.imageSieve p (y i)
  refine ⟨⨅ i, S i, J.iInf_mem (fun i ↦ Presheaf.imageSieve_mem J p (y i)), ?_⟩
  intro V f hf
  have h (i : ι) : S i f := iInf_le S i _ hf
  choose c hc using fun i ↦ (Presheaf.imageSieve_apply p (y i) V f).mp (h i)
  exact ⟨c, hc⟩

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    {J : GrothendieckTopology C} {P : Cᵒᵖ ⥤ Type z}

/-- A locally injective map from the presheaf of classes to a separated
presheaf identifies exactly the objects that are locally isomorphic. -/
theorem app_moduliClass_eq_iff_locally_isomorphic (p : F.moduliFunctor ⟶ P)
    [Presheaf.IsLocallyInjective J p] (h : Presieve.IsSeparated J P)
    {U : C} (x y : F.obj (.mk (op U))) :
    p.app _ (F.moduliClass x) = p.app _ (F.moduliClass y) ↔
      ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
        Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) := by
  have e : P ≅ P ⋙ forget (Type z) :=
    P.rightUnitor.symm
  refine (Presheaf.app_eq_iff_equalizerSieve_mem J p (Presieve.isSeparated_iso J e h)
    (F.moduliClass x) (F.moduliClass y)).trans ?_
  have hi {V : C} (f : V ⟶ U) :
      Presheaf.equalizerSieve (F := F.moduliFunctor) (F.moduliClass x) (F.moduliClass y) f ↔
        Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) := by
    rw [Presheaf.equalizerSieve_apply, moduliFunctor_map_moduliClass,
      moduliFunctor_map_moduliClass, moduliClass_eq_iff]
  exact ⟨fun hR ↦ ⟨_, hR, fun _ f ↦ (hi f).mp⟩,
    fun ⟨_, hR, h'⟩ ↦ J.superset_covering (fun _ f hf ↦ (hi f).mpr (h' f hf)) hR⟩

/-- For a locally surjective map out of isomorphism classes, finitely many
sections admit simultaneous representatives on a common covering sieve. -/
theorem exists_covering_moduliClass_lifts (J : GrothendieckTopology C)
    (p : F.moduliFunctor ⟶ P) [Presheaf.IsLocallySurjective J p]
    {U : C} {ι : Type*} [Finite ι] (y : ι → P.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : ι → F.obj (.mk (op V)),
      ∀ i, p.app _ (F.moduliClass (x i)) = P.map f.op (y i) := by
  obtain ⟨R, hR, h⟩ := Presheaf.exists_covering_lifts J p y
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨c, hc⟩ := h f hf
  choose x hx using fun i ↦ F.moduliClass_surjective (op V) (c i)
  exact ⟨x, fun i ↦ (congrArg (p.app _) (hx i)).trans (hc i)⟩

end CategoryTheory.Pseudofunctor
