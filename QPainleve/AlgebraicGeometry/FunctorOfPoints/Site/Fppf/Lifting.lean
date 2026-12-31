/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import QPainleve.Algebra.Category.CommAlgCat.FiniteProducts
import QPainleve.CategoryTheory.Sites.ImageSieve
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.CategoryTheory.Sites.Grothendieck
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal

/-! # Lifting sections over a single fppf algebra

A covering sieve need not contain the map to a product of the algebras
of a covering family. For equalities and lifts the required closure under
products uses joint injectivity on projections and, for lifts, gluing in the source.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v} (p : F ⟶ G)

variable {A : CommAlgCat.{u} R}

/-- A sieve containing a single fppf extension covers. -/
theorem mem_fppfTopologyAlgebraic_of_exists {S : Sieve (op A)}
    (h : ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧ S f.op) : S ∈ fppfTopologyAlgebraic R (op A) := by
  obtain ⟨B, f, hf, hp, hx⟩ := h
  exact (fppfTopologyAlgebraic R).superset_covering
    ((Sieve.generate_le_iff _ _).mpr ((Presieve.singleton_le_iff _).mpr hx))
    (generate_singleton_op_mem_fppfTopologyAlgebraic f hf hp)

/-- When membership in a sieve can be checked on the factors of a finite
product, including the empty product, it covers precisely when it contains
one faithfully flat algebra of finite presentation. -/
theorem mem_fppfTopologyAlgebraic_iff_exists_of_pi {S : Sieve (op A)}
    (hs : ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
      (g : A ⟶ C) (π : ∀ i, C ⟶ B i), Function.Bijective (fun (x : C) i ↦ (π i).hom x) →
        (∀ i, S (g ≫ π i).op) → S g.op) :
    S ∈ fppfTopologyAlgebraic R (op A) ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧ S f.op := by
  constructor
  · intro h
    obtain ⟨n, B, f, hf, hp, hx⟩ := mem_fppfTopologyAlgebraic_iff.mp h
    let C : CommAlgCat.{u} R := .of R (∀ i, B i)
    let g : A ⟶ C := CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom)
    let π (i : Fin n) : C ⟶ B i := CommAlgCat.ofHom (Pi.evalAlgHom R (fun j ↦ B j) i)
    refine ⟨C, g, hf, ?_, hs g π Function.bijective_id hx⟩
    let (i : Fin n) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
    have (i : Fin n) : Algebra.FinitePresentation A (B i) := hp i
    exact Algebra.FinitePresentation.pi (R := A) (fun i ↦ B i)
  · exact mem_fppfTopologyAlgebraic_of_exists

/-- Finitely many covering sieves stable under finite product decompositions
contain a common faithfully flat algebra of finite presentation. -/
theorem exists_forall_of_mem_fppfTopologyAlgebraic_of_pi {ι : Type*} [_root_.Finite ι]
    {S : ι → Sieve (op A)} (h : ∀ i, S i ∈ fppfTopologyAlgebraic R (op A))
    (hs : ∀ i, ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
      (g : A ⟶ C) (π : ∀ j, C ⟶ B j), Function.Bijective (fun (x : C) j ↦ (π j).hom x) →
        (∀ j, S i (g ≫ π j).op) → S i g.op) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧ ∀ i, S i f.op := by
  have hc := (fppfTopologyAlgebraic R).iInf_mem h
  obtain ⟨B, f, hf, hp, hS⟩ := (mem_fppfTopologyAlgebraic_iff_exists_of_pi
    (S := ⨅ i, S i) (by
      intro n B C g π hπ hg
      simp only [iInf, Sieve.sInf_apply, Set.forall_mem_range] at hg ⊢
      exact fun i ↦ hs i g π hπ fun j ↦ hg j i)).mp hc
  exact ⟨B, f, hf, hp, by simpa [iInf] using hS⟩

/-- Equality can be checked locally by changing to one faithfully flat
algebra of finite presentation. -/
theorem equalizerSieve_mem_fppfTopologyAlgebraic_iff (hF : InjectivePiMap F)
    (x y : F.obj (op (op A))) :
    Presheaf.equalizerSieve (F := F) (X := op (op A)) x y ∈ fppfTopologyAlgebraic R (op A) ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧ F.map f.op.op x = F.map f.op.op y := by
  refine mem_fppfTopologyAlgebraic_iff_exists_of_pi (S :=
    Presheaf.equalizerSieve (F := F) (X := op (op A)) x y) ?_
  intro n B C g π hπ he
  apply hF π hπ
  funext i
  exact ((opOp _ ⋙ F).map_comp_apply g (π i) x).symm.trans
    ((he i).trans ((opOp _ ⋙ F).map_comp_apply g (π i) y))

variable [PreservesFiniteProducts F] (hG : InjectivePiMap G)

include hG

private theorem imageSieve_of_pi (y : G.obj (op (op A)))
    {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
    (g : A ⟶ C) (π : ∀ i, C ⟶ B i) (hπ : Function.Bijective (fun (x : C) i ↦ (π i).hom x))
    (h : ∀ i, Presheaf.imageSieve p y (g ≫ π i).op) : Presheaf.imageSieve p y g.op :=
  Presheaf.imageSieve_of_comp p y g.op (fun i ↦ (π i).op)
    ((opOp _ ⋙ F).bijective_pi_map_of_bijective
      (F := forget (CommAlgCat.{u} R)) (f := π) hπ).surjective
    (hG π hπ) h

/-- A section lifts fppf locally precisely when it lifts over one faithfully
flat algebra of finite presentation. -/
theorem imageSieve_mem_fppfTopologyAlgebraic_iff (y : G.obj (op (op A))) :
    Presheaf.imageSieve p y ∈ fppfTopologyAlgebraic R (op A) ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧
        ∃ x, p.app (op (op B)) x = G.map f.op.op y := by
  exact mem_fppfTopologyAlgebraic_iff_exists_of_pi (S := Presheaf.imageSieve p y)
    (imageSieve_of_pi p hG y)

/-- Each section in a finite family lifts fppf locally if and only if
all sections lift over one common faithfully flat algebra of finite presentation. -/
theorem forall_imageSieve_mem_fppfTopologyAlgebraic_iff
    {ι : Type*} [_root_.Finite ι] (y : ι → G.obj (op (op A))) :
    (∀ i, Presheaf.imageSieve p (y i) ∈ fppfTopologyAlgebraic R (op A)) ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧
        ∃ x : ι → F.obj (op (op B)), ∀ i, p.app _ (x i) = G.map f.op.op (y i) := by
  constructor
  · intro h
    obtain ⟨B, f, hf, hp, hx⟩ := exists_forall_of_mem_fppfTopologyAlgebraic_of_pi
      (S := fun i ↦ Presheaf.imageSieve p (y i)) h (fun i ↦ imageSieve_of_pi p hG (y i))
    simp only [Presheaf.imageSieve_apply] at hx
    exact ⟨B, f, hf, hp, Classical.axiomOfChoice hx⟩
  · rintro ⟨B, f, hf, hp, x, hx⟩ i
    exact (imageSieve_mem_fppfTopologyAlgebraic_iff p hG (y i)).mpr ⟨B, f, hf, hp, x i, hx i⟩

/-- A finite family of sections of a locally surjective map admits lifts
over one common faithfully flat algebra of finite presentation. -/
theorem exists_lifts_of_isLocallySurjective_fppfTopologyAlgebraic
    [Presheaf.IsLocallySurjective (fppfTopologyAlgebraic R) p]
    {ι : Type*} [_root_.Finite ι] (y : ι → G.obj (op (op A))) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧
      ∃ x : ι → F.obj (op (op B)), ∀ i, p.app _ (x i) = G.map f.op.op (y i) := by
  exact (forall_imageSieve_mem_fppfTopologyAlgebraic_iff p hG y).mp
    (fun i ↦ Presheaf.imageSieve_mem _ p (y i))

end TauCeti.CommAlgCat
