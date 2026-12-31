/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.ScalarOrbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Diagram
public import QPainleve.AlgebraicGeometry.LineBundle.ScalarOrbit.BaseChange

/-! # Base change for normalization on the common line -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod.Labelled.Restricted
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type v} {n : I → ℕ}
    (P : (A.labelled (RayIndex n) Unit).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ X : C, ∀ M : (labelledPropertyAt P X).FullSubcategory,
      Window 1 (fun i ↦ filtration M.obj i 0))
    {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

local notation "p" X:arg => labelledPropertyAt P X

local notation "π" X:arg => Cat.Hom.toFunctor
  (Pseudofunctor.StrongTrans.app (scalarDiagramProjection P) (O X))

private theorem ker_eq_scalarSubgroup (M : P.fullsubcategory.obj (O X)) :
    ((π X).mapAut M).ker =
      (show Γ(S.obj X, ⊤)ˣ →* Aut (𝟭 (P.fullsubcategory.obj (O X))) from
        labelledScalarAction (p X)).scalarSubgroup M := by
  erw [ker_scalarDiagramProjection_app_mapAut, MonoidHom.scalarSubgroup_def,
    evaluation_mapAut_comp_labelledScalarAction (p X) M]

/-- Lift an automorphism in the quotient diagram by fixing the common line. -/
def commonLineNormalizedLift (M : P.fullsubcategory.obj (O X)) :
    Aut ((π X).obj M) →* Aut M :=
  (hasWeightOne_commonLine.{u,v} P h X).normalizedLift M («p» := (π X).mapAut M)
    ((π X).mapAut_surjective M) (ker_eq_scalarSubgroup P (X := X) M)

@[simp] theorem mapAut_commonLineNormalizedLift (M : P.fullsubcategory.obj (O X))
    (b : Aut ((π X).obj M)) :
    (π X).mapAut M (commonLineNormalizedLift.{u,v} P h M b) = b :=
  (hasWeightOne_commonLine.{u,v} P h X).apply_normalizedLift M («p» := (π X).mapAut M)
    ((π X).mapAut_surjective M) (ker_eq_scalarSubgroup P (X := X) M) b

@[simp] theorem commonLineNormalizedLift_mapAut (M : P.fullsubcategory.obj (O X)) (b : Aut M) :
    commonLineNormalizedLift.{u,v} P h M ((π X).mapAut M b) =
      b * (show Γ(S.obj X, ⊤)ˣ →* Aut M from labelledScalars (p X) M)
        ((((commonLine.{u,v} P h).app (O X)).toFunctor.lineCharacter M b)⁻¹) := by
  have he := (hasWeightOne_commonLine.{u,v} P h X).normalizedLift_apply M
    («p» := (π X).mapAut M) ((π X).mapAut_surjective M) (ker_eq_scalarSubgroup P (X := X) M) b
  erw [evaluation_mapAut_comp_labelledScalarAction (p X) M] at he
  exact he

/-- Normalizing commutes with arbitrary base change. Transport the pulled-back
class by the canonical comparison between projection and reindexing. -/
theorem commonLineNormalizedLift_naturality (f : X ⟶ Y)
    (M : P.fullsubcategory.obj (O Y)) (b : Aut ((π Y).obj M)) :
    (windowTransition P f).mapAut M (commonLineNormalizedLift.{u,v} P h M b) =
      commonLineNormalizedLift.{u,v} P h ((windowTransition P f).obj M)
        ((Aut.autMulEquivOfIso ((scalarDiagramProjection P).naturalityObjIso f.op.toLoc M)).symm
          (((scalarDiagram P).map f.op.toLoc).toFunctor.mapAut _ b)) := by
  obtain ⟨a, rfl⟩ := (π Y).mapAut_surjective M b
  rw [(scalarDiagramProjection P).mapAut_naturality, MulEquiv.symm_apply_apply]
  erw [commonLineNormalizedLift_mapAut.{u,v} P h (X := Y) M a,
    commonLineNormalizedLift_mapAut.{u,v} P h (X := X) ((windowTransition P f).obj M)
      ((windowTransition P f).mapAut M a),
    map_mul ((P.fullsubcategory.map f.op.toLoc).toFunctor.mapAut M),
    mapAut_labelledScalars («P» := P) f M,
    (commonLine.{u,v} P h).lineCharacter_mapAut f M a, map_inv]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
