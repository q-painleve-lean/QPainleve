/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Detection
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.EssentialImage
public import QPainleve.CategoryTheory.Sites.Descent.Precoverage

/-! # Locality of stability after reindexing an ordered diagram

A diagram may run over the total category of a stack, even though
descent is tested on just one chart. The total category need not have
pullbacks. Only the site of tests carries a precoverage.
-/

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
    [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

variable {B : Type*} [Category* B] (F : B ⥤ C)

local notation "η" => F.op.toPseudofunctor.whiskerLeft (E.stableToOrdered w d)

/-- Restricting the ordered problem along a test functor introduces no
new identifications in the stable locus. -/
theorem stableToOrdered_whisker_iff (Y : B) (M : E.Fibre w d (F.obj Y)) :
    (η).essImageObjectProperty.prop ⟨op Y⟩ M ↔
      (E.stableProperty w d).prop ⟨op (F.obj Y)⟩ M.obj := by
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop]
  have h := E.stableToOrdered_essImage_iff w d (F.obj Y) M
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop] at h
  exact h

variable [Limits.HasPullbacks B] (K : Precoverage B) [K.IsStableUnderComposition]
    [K.IsStableUnderBaseChange] [K.HasIsos]

/-- On any test site whose covers give flat fppf covering families,
stability defines a local essential image. Only the vertices of the
test diagram enter the grade and eigenvalue assumptions. -/
theorem stableToOrdered_isLocal
    (hk : K ≤ Scheme.fppfPrecoverage.comap (F ⋙ S))
    (hu : ∀ X i, ∃ r, IsUnit (E.eigenvalue (F.obj X) i r))
    (hg : ∀ Y (M : E.Fibre w d (F.obj Y)) i k,
      isVectorBundleOfRank (S.obj (F.obj Y)) (∑ r, d i r) (Ordered.grade M i k)) :
    (η).essImageObjectProperty.IsLocal K.toGrothendieck := by
  apply Pseudofunctor.ObjectProperty.IsLocal.of_precoverage
  intro Y J T f hf M hM
  have hc := hk _ hf
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hc
  have hflat (l : J) : Flat (S.map (F.map (f l))) :=
    ((Scheme.ofArrows_mem_precoverage_iff _).mp hc).2 l |>.1
  let N : E.Fibre w d (F.obj Y) := M
  have hq : N.obj.W.X.IsQuasicoherent := N.property.quasi
  apply (E.stableToOrdered_whisker_iff w d F Y M).mpr
  apply (E.stableProperty_iff_of_cover w d (fun l ↦ F.map (f l))
    (Precoverage.generate_mem_toGrothendieck hc) (fun l ↦ hu (T l)) N.obj
    (fun h ↦ hg Y ⟨N.obj, h⟩)).mpr
  intro l
  exact (E.stableToOrdered_whisker_iff w d F (T l)
    (((F.op.toPseudofunctor.comp (E.ordered w d)).map (f l).op.toLoc).toFunctor.obj M)).mp
      (hM l)

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
