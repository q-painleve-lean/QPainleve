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
open CategoryTheory.Limits (imageSubobject)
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
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject ((pullback f).map (j m)))
    (hbt : ∀ i, ∃ u : Γ(T, ⊤),
      c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i) ∧
        ∀ r, s i r = f.appTop (t i r) * u)

local notation "F" => baseChange (w := w) (d := d) f a hp hbt

variable (X : Ordered j w b t d) (i : I)

/-- Pulling back the grade agrees with forming the grade of the pulled-back
filtration. The ambient comparison is the identity. -/
def baseChangeGradeIso : (pullback f).obj (grade X i) ≅ grade ((F).obj X) i :=
  ((presentation X i).pulledPresentation f (X.property.steps.injective f i 0)).isoInduced
    (presentation ((F).obj X) i) (Iso.refl _)
    ((Subobject.map_id _).trans (((presentation X i).pulledPresentation_Z f _).trans
      (baseChange_filtration f a hp hbt X i 0).symm))
    ((Subobject.map_id _).trans (((presentation X i).pulledPresentation_B f _).trans
      (baseChange_filtration f a hp hbt X i 1).symm))

theorem mapsTo_baseChangeGradeIso :
    ((presentation X i).pulledPresentation f (X.property.steps.injective f i 0)).MapsTo
      (presentation ((F).obj X) i) (𝟙 _) (baseChangeGradeIso f a hp hbt X i).hom := by
  unfold baseChangeGradeIso
  let P := (presentation X i).pulledPresentation f (X.property.steps.injective f i 0)
  exact P.mapsTo_isoInduced
    (presentation ((F).obj X) i) (Iso.refl _) _ _

/-- The comparison carries the pulled-back flag to the new flag, even over
a nonflat base and with repeated scalar values. -/
@[simp] theorem baseChange_gradeFlag (r : Fin (n i + 1)) :
    (Subobject.map (baseChangeGradeIso f a hp hbt X i).hom).obj (pulled f (gradeFlag X i r)) =
      gradeFlag ((F).obj X) i r := by
  rw [← Subobject.mapIsoToOrderIso_apply]
  unfold baseChangeGradeIso
  let P := (presentation X i).pulledPresentation f (X.property.steps.injective f i 0)
  apply (P.mapIso_preimage_eq_iff
    (presentation ((F).obj X) i) (Iso.refl _) _ _ _ _).mp
  refine (Subobject.map_id _).trans ?_
  erw [← pulled_preimage, preimage_gradeFlag, preimage_gradeFlag, baseChange_flag]

/-- If the operator on one ray is scaled by a section, the induced action
on the degree-zero quotient is scaled by the same section. -/
theorem baseChange_grade_operator (u : Γ(T, ⊤))
    (hb : c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i)) :
    globalSectionsSmul _ u ≫
        (pullback f).map ((X.property.flags i).intervalOperator (presentation X i)) ≫
        (baseChangeGradeIso f a hp hbt X i).hom =
      (baseChangeGradeIso f a hp hbt X i).hom ≫
        (((F).obj X).property.flags i).intervalOperator (presentation ((F).obj X) i) := by
  have hz := X.property.steps.injective f i 0
  rw [(X.property.flags i).map_intervalOperator (presentation X i) f hz]
  have hf := (X.property.flags i).on_pulledPresentation (presentation X i) f hz
  let P := (presentation X i).pulledPresentation f hz
  have e := mapsTo_baseChangeGradeIso f a hp hbt X i
  by_cases hn : n i = 0
  · exact (hf.isZero_interval P hn).eq_of_src _ _
  have : NeZero (n i) := ⟨hn⟩
  have h := (P.mapsTo_globalSectionsSmul u).comp ((hf.mapsTo_intervalOperator P).comp e)
  refine h.unique ?_
  have h' := e.comp ((((F).obj X).property.flags i).mapsTo_intervalOperator
    (presentation ((F).obj X) i))
  erw [Category.comp_id]
  have hop := Action.operator_restrict (((pullback f).mapMod A).obj X.obj.W) a (c i)
  rw [hb, Action.operator_smul, Action.operator_map] at hop
  erw [Category.id_comp] at h'
  erw [← hop]
  exact h'

/-- The grade comparison is natural in arrows of ordered diagrams. -/
theorem baseChangeGradeIso_naturality {Z : Ordered j w b t d} (g : X ⟶ Z) :
    (pullback f).map (gradeIso g i).hom ≫ (baseChangeGradeIso f a hp hbt Z i).hom =
      (baseChangeGradeIso f a hp hbt X i).hom ≫ (gradeIso ((F).map g) i).hom := by
  have h := ((mapsTo_gradeIso i g).pulledPresentation f
    (X.property.steps.injective f i 0) (Z.property.steps.injective f i 0)).comp
      (mapsTo_baseChangeGradeIso f a hp hbt Z i)
  have h' := (mapsTo_baseChangeGradeIso f a hp hbt X i).comp (mapsTo_gradeIso i ((F).map g))
  erw [Category.comp_id] at h
  erw [Category.id_comp] at h'
  exact h.unique h'

end AlgebraicGeometry.Scheme.Modules.Filtration.Ordered
