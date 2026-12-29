/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Basic
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Descent

/-! # Detection of stability in an ordered diagram -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*}
    {n : I → ℕ} (E : OrderedDiagram A n D)

variable [Fintype I] (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)

/-- Detect both the ordered and the stable conditions on a quasi-coherent
labelled module. The grade hypothesis need only be proved after verifying
the ordered conditions downstairs. -/
theorem stableProperty_iff_of_cover {Y : C} {J : Type*} {T : J → C}
    (f : ∀ l, T l ⟶ Y) [hflat : ∀ l, Flat (S.map (f l))]
    [hA : ∀ l, Epi (algebraAtMap A (f l)).hom]
    (hf : Sieve.ofArrows _ (fun l ↦ S.map (f l)) ∈ Scheme.fppfTopology (S.obj Y))
    (hu : ∀ l i, ∃ r, IsUnit (E.eigenvalue (T l) i r))
    (M : RayDiagram n (algebraAt A Y).X) [hq : M.W.X.IsQuasicoherent]
    (hg : ∀ h : (E.property w d).prop ⟨op Y⟩ M, ∀ i k,
      isVectorBundleOfRank (S.obj Y) (∑ r, d i r)
        (Ordered.grade (⟨M, h⟩ : (E.property w d).Obj ⟨op Y⟩) i k)) :
    (E.stableProperty w d).prop ⟨op Y⟩ M ↔
      ∀ l, (E.stableProperty w d).prop ⟨op (T l)⟩
        ((A.labelledMap (RayIndex n) Unit (f l).op.toLoc).obj M) :=
  @isStableOrdered_iff_forall_baseChange (S.obj Y) J (fun l ↦ S.obj (T l))
    (fun l ↦ S.map (f l)) hflat hf I D _ n _ (algebraAt A Y).mon
    (fun l ↦ (algebraAt A (T l)).X) (fun l ↦ (algebraAt A (T l)).mon)
    (fun l ↦ (algebraAtMap A (f l)).hom) (fun l ↦ (algebraAtMap A (f l)).isMonHom_hom)
    hA _ _ (E.j Y) (fun l ↦ E.j (T l)) (E.sectionMap Y)
    (fun l ↦ E.sectionMap (T l)) (E.eigenvalue Y) (fun l ↦ E.eigenvalue (T l))
    (fun l ↦ E.map_image (f l)) (fun l i ↦ E.map_ray_unit (f l) i (hu l i)) w d M hq hg

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
