/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange

/-! # Base change on the degree-zero quotient -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj
open TauCeti.SubquotientPresentation

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Ordered

universe u

variable {Y T : Scheme.{u}} {I D : Type*} {n : I → ℕ}
    {A : Y.Modules} [MonObj A] {B : T.Modules} [MonObj B]
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {L : D → Y.Modules} {K : D → T.Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : I → (𝟙_ T.Modules ⟶ B)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ i, Fin (n i) → Γ(T, ⊤)}
    {d : ∀ i, Fin (n i) → ℕ}
    (p : ∀ m, K m ⟶ (pullback f).obj (L m)) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a = p m ≫ (pullback f).map (j m))
    (hb : ∀ i, c i ≫ a = ε (pullback f) ≫ (pullback f).map (b i))
    (ht : ∀ i r, f.appTop (t i r) = s i r)

local notation "F" => baseChange (w := w) (d := d) f a p hp hb ht

variable (X : Ordered j w b t d) (i : I)

/-- Pulling back the grade agrees with forming the grade of the pulled-back
filtration. The ambient comparison is the identity. -/
def baseChangeGradeIso : (pullback f).obj (grade X i) ≅ grade ((F).obj X) i :=
  ((presentation X i).pulledPresentation f (X.property.steps.injective f i 0)).isoInduced
    (presentation ((F).obj X) i) (Iso.refl _)
    ((Subobject.map_id _).trans (((presentation X i).pulledPresentation_Z f _).trans
      (baseChange_filtration f a p hp hb ht X i 0).symm))
    ((Subobject.map_id _).trans (((presentation X i).pulledPresentation_B f _).trans
      (baseChange_filtration f a p hp hb ht X i 1).symm))

theorem mapsTo_baseChangeGradeIso :
    ((presentation X i).pulledPresentation f (X.property.steps.injective f i 0)).MapsTo
      (presentation ((F).obj X) i) (𝟙 _) (baseChangeGradeIso f a p hp hb ht X i).hom := by
  unfold baseChangeGradeIso
  let P := (presentation X i).pulledPresentation f (X.property.steps.injective f i 0)
  exact P.mapsTo_isoInduced
    (presentation ((F).obj X) i) (Iso.refl _) _ _

/-- The comparison carries the pulled-back flag to the new flag, even over
a nonflat base and with repeated scalar values. -/
@[simp] theorem baseChange_gradeFlag (r : Fin (n i + 1)) :
    (Subobject.map (baseChangeGradeIso f a p hp hb ht X i).hom).obj (pulled f (gradeFlag X i r)) =
      gradeFlag ((F).obj X) i r := by
  rw [← Subobject.mapIsoToOrderIso_apply]
  unfold baseChangeGradeIso
  let P := (presentation X i).pulledPresentation f (X.property.steps.injective f i 0)
  apply (P.mapIso_preimage_eq_iff
    (presentation ((F).obj X) i) (Iso.refl _) _ _ _ _).mp
  refine (Subobject.map_id _).trans ?_
  erw [← pulled_preimage, preimage_gradeFlag, preimage_gradeFlag, baseChange_flag]

/-- Pullback also intertwines the induced boundary operators. -/
theorem baseChange_grade_operator [NeZero (n i)] :
    (pullback f).map ((X.property.flags i).intervalOperator (presentation X i)) ≫
        (baseChangeGradeIso f a p hp hb ht X i).hom =
      (baseChangeGradeIso f a p hp hb ht X i).hom ≫
        (((F).obj X).property.flags i).intervalOperator (presentation ((F).obj X) i) := by
  have he := mapsTo_baseChangeGradeIso f a p hp hb ht X i
  have h := (((X.property.flags i).mapsTo_intervalOperator (presentation X i)).pulledPresentation
    f (X.property.steps.injective f i 0) (X.property.steps.injective f i 0)).comp he
  have hg : Action.operator ((F).obj X).obj.W (c i) =
      (pullback f).map (Action.operator X.obj.W (b i)) := by
    refine (Action.operator_restrict _ a _).trans ?_
    rw [hb]
    exact Action.operator_map f X.obj.W (b i)
  have h' := he.comp ((((F).obj X).property.flags i).mapsTo_intervalOperator
    (presentation ((F).obj X) i))
  erw [Category.comp_id, ← hg] at h
  erw [Category.id_comp] at h'
  exact h.unique h'

end AlgebraicGeometry.Scheme.Modules.Filtration.Ordered
