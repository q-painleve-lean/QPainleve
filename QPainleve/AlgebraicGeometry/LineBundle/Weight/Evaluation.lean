/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Transport

/-!
# Evaluation on weight lines

A unit-valued function of weight `m` on a torsor prescribes the value of every
local frame of its weight line. The transformation law is precisely what lets
these values descend to an isomorphism with the structure sheaf. The inverse
takes one to the section whose local coefficient is the reciprocal of the value.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (m : M) (P : Sheaf.Torsor G)

/-- A unit-valued function on a torsor, natural in test schemes and of weight `m`. -/
@[ext] structure EquivariantUnit where
  /-- The value at an origin over any test scheme. -/
  app : ∀ T : Over S, P.sheaf.obj.obj (op T) → Γ(T.left, ⊤)ˣ
  /-- The values restrict along every map of test schemes. -/
  naturality : ∀ {T T' : Over S} (f : T ⟶ T') p,
    app T (P.sheaf.obj.map f.op p) = Units.map f.left.appTop.hom.toMonoidHom (app T' p)
  /-- Translating the origin multiplies the value by the weight. -/
  smul : ∀ (T : Over S) (g : G.obj.obj (op T)) p,
    app T (g • p) = χ.eval T g m * app T p

section Descent

variable {χ m P} (t : χ.EquivariantUnit m P)

private def scalarFrame (T : Over S) (p : P.sheaf.obj.obj (op T)) :=
  (frameSheafObjEquiv (hJ := hJ) (𝟙_ S.Modules) T).symm
    (asIso (globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules)) ↑(t.app T p)))

private theorem scalarFrame_map {T T' : Over S} (f : T ⟶ T') (p : P.sheaf.obj.obj (op T')) :
    scalarFrame hJ t T (P.sheaf.obj.map f.op p) =
      (frameSheaf (𝟙_ S.Modules) hJ).obj.map f.op (scalarFrame hJ t T' p) := by
  apply (frameSheafObjEquiv _ T).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_map_hom, scalarFrame, scalarFrame, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, asIso_hom, asIso_hom, pullHom_globalSectionsSmul, t.naturality]
  rfl

private theorem scalarFrame_smul (T : Over S) (g : G.obj.obj (op T))
    (p : P.sheaf.obj.obj (op T)) :
    scalarFrame hJ t T (g • p) = (show (GmGrp S J hJ).obj.obj (op T) from
      ((χ.character hJ m).hom.app (op T) g).down) • scalarFrame hJ t T p := by
  apply (frameSheafObjEquiv _ T).injective
  apply Iso.ext
  rw [character_apply, frameSheafObjEquiv_GmGrpObjEquiv_smul, inv_inv,
    scalarFrame, scalarFrame, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Iso.trans_hom, asIso_hom, asIso_hom, asIso_hom, t.smul, Units.val_mul,
    mul_comm, globalSectionsSmul_mul]

private def descend : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules :=
  characterLineIsoOfFrames hZ (χ.character hJ m) P (scalarFrame hJ t)
    (fun f p ↦ scalarFrame_map hJ t f p) (scalarFrame_smul hJ t)

private theorem frame_descend (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ m P T p).hom ≫ (pullback T.hom).map (descend hJ hZ t).hom =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules)) ↑(t.app T p) := by
  have h := characterFrame_comp_isoOfFrames hZ (χ.character hJ m) P (scalarFrame hJ t)
    (fun f p ↦ scalarFrame_map hJ t f p) (scalarFrame_smul hJ t) T p
  rw [scalarFrame, Equiv.apply_symm_apply] at h
  exact congrArg Iso.hom h

end Descent

section Coordinates

variable (ev : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules)

private def value (T : Over S) (p : P.sheaf.obj.obj (op T)) : Γ(T.left, ⊤)ˣ :=
  (unitsGlobalSectionsMulEquivAut ((pullback T.hom).obj (𝟙_ S.Modules))).symm
    (.of (χ.weightFrame hJ hZ m P T p ≪≫ (pullback T.hom).mapIso ev))

private theorem value_spec (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules)) ↑(value χ hJ hZ m P ev T p) =
      (χ.weightFrame hJ hZ m P T p).hom ≫ (pullback T.hom).map ev.hom :=
  globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm _ _

private def coordinates : χ.EquivariantUnit m P where
  app := value χ hJ hZ m P ev
  naturality {T T'} f p := by
    apply Units.ext
    apply globalSectionsSmul_injective ((pullback T.hom).obj (𝟙_ S.Modules))
    rw [value_spec, weightFrame, characterFrame_map_hom]
    refine Eq.trans ?_ (pullHom_globalSectionsSmul T'.hom
      ↑(value χ hJ hZ m P ev T' p) f.left T.hom (Over.w f))
    rw [value_spec]
    exact (pullHom_comp_pullback_map (χ.weightFrame hJ hZ m P T' p).hom ev.hom f.left
      T.hom T.hom (Over.w f) (Over.w f)).symm
  smul T g p := by
    apply Units.ext
    apply globalSectionsSmul_injective ((pullback T.hom).obj (𝟙_ S.Modules))
    rw [value_spec, Units.val_mul, mul_comm, globalSectionsSmul_mul, value_spec,
      weightFrame_smul, Iso.trans_hom, asIso_hom, Category.assoc]

end Coordinates

/-- Evaluations of the weight line are equivalent to equivariant units on the torsor. -/
def evaluationEquiv : χ.EquivariantUnit m P ≃ (χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules) where
  toFun := descend hJ hZ
  invFun := coordinates χ hJ hZ m P
  left_inv t := by
    apply EquivariantUnit.ext
    funext T p
    apply Units.ext
    apply globalSectionsSmul_injective ((pullback T.hom).obj (𝟙_ S.Modules))
    exact (value_spec χ hJ hZ m P _ T p).trans (frame_descend hJ hZ t T p)
  right_inv ev := by
    apply Iso.ext
    refine characterLine_hom_ext hZ (χ.character hJ m) P _ _ fun T p ↦ ?_
    exact (frame_descend hJ hZ _ T p).trans (value_spec χ hJ hZ m P ev T p)

/-- The descended evaluation sends the frame at each origin to the prescribed unit. -/
@[reassoc (attr := simp)]
theorem frame_evaluationEquiv (t : χ.EquivariantUnit m P)
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ m P T p).hom ≫
      (pullback T.hom).map (χ.evaluationEquiv hJ hZ m P t).hom =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules)) ↑(t.app T p) :=
  frame_descend hJ hZ t T p

/-- The coordinate is the unit of the automorphism obtained by evaluating the frame. -/
theorem evaluationEquiv_symm_app (ev : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules)
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    ((χ.evaluationEquiv hJ hZ m P).symm ev).app T p =
      (unitsGlobalSectionsMulEquivAut ((pullback T.hom).obj (𝟙_ S.Modules))).symm
        (.of (χ.weightFrame hJ hZ m P T p ≪≫ (pullback T.hom).mapIso ev)) := by rfl

/-- The equivariant function associated to an evaluation reads its scalar in every frame. -/
theorem evaluationEquiv_symm_spec (ev : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules)
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules))
      ↑(((χ.evaluationEquiv hJ hZ m P).symm ev).app T p) =
      (χ.weightFrame hJ hZ m P T p).hom ≫ (pullback T.hom).map ev.hom :=
  value_spec χ hJ hZ m P ev T p

/-- The section evaluating to one has local coefficient the reciprocal of the coordinate. -/
theorem pullback_map_evaluation_inv (ev : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules)
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).map ev.inv =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules))
        ↑(((χ.evaluationEquiv hJ hZ m P).symm ev).app T p)⁻¹ ≫
      (χ.weightFrame hJ hZ m P T p).hom := by
  apply (cancel_mono ((pullback T.hom).map ev.hom)).mp
  rw [Category.assoc, ← evaluationEquiv_symm_spec, globalSectionsSmul_units_inv_comp,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

section Transport

variable {χ m P} {Q : Sheaf.Torsor G}

/-- Precomposition along a torsor map preserves the weight of an equivariant function. -/
def EquivariantUnit.comp (t : χ.EquivariantUnit m Q) (f : P ⟶ Q) : χ.EquivariantUnit m P where
  app T p := t.app T (f.hom.hom.app (op T) p)
  naturality {T T'} a p := by
    rw [NatTrans.naturality_apply f.hom.hom a.op p, t.naturality]
  smul T g p := by rw [Sheaf.Torsor.Hom.map_smul, t.smul]

/-- The value of the composite at an origin is the value at its image. -/
@[simp] theorem EquivariantUnit.comp_app (t : χ.EquivariantUnit m Q) (f : P ⟶ Q)
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (t.comp f).app T p = t.app T (f.hom.hom.app (op T) p) := by rfl

@[simp] theorem EquivariantUnit.comp_id (t : χ.EquivariantUnit m P) :
    t.comp (𝟙 P) = t := by rfl

@[simp] theorem EquivariantUnit.comp_comp {R : Sheaf.Torsor G} (t : χ.EquivariantUnit m R)
    (f : P ⟶ Q) (g : Q ⟶ R) : (t.comp g).comp f = t.comp (f ≫ g) := by rfl

/-- Evaluation after transporting a weight line agrees with precomposition on functions. -/
@[reassoc (attr := simp)]
theorem transport_evaluationEquiv (f : P ⟶ Q) (t : χ.EquivariantUnit m Q) :
    ((χ.transport hJ hZ).map f).app (.mk m) ≫ (χ.evaluationEquiv hJ hZ m Q t).hom =
      (χ.evaluationEquiv hJ hZ m P (t.comp f)).hom := by
  refine characterLine_hom_ext hZ (χ.character hJ m) P _ _ fun T p ↦ ?_
  erw [Functor.map_comp, ← Category.assoc, frame_transport_mk, frame_evaluationEquiv,
    frame_evaluationEquiv]
  rfl

variable (χ m)

/-- A torsor map preserves evaluations exactly when it preserves the values at all origins. -/
theorem transport_evaluation_iff (f : P ⟶ Q)
    (e : χ.weightLine hJ hZ m P ≅ 𝟙_ S.Modules)
    (e' : χ.weightLine hJ hZ m Q ≅ 𝟙_ S.Modules) :
    ((χ.transport hJ hZ).map f).app (.mk m) ≫ e'.hom = e.hom ↔
      ∀ (T : Over S) (p : P.sheaf.obj.obj (op T)),
        ((χ.evaluationEquiv hJ hZ m Q).symm e').app T (f.hom.hom.app (op T) p) =
          ((χ.evaluationEquiv hJ hZ m P).symm e).app T p := by
  obtain ⟨t, rfl⟩ := (χ.evaluationEquiv hJ hZ m P).surjective e
  obtain ⟨t', rfl⟩ := (χ.evaluationEquiv hJ hZ m Q).surjective e'
  rw [transport_evaluationEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  constructor
  · intro h T p
    have hc : t'.comp f = t := (χ.evaluationEquiv hJ hZ m P).injective (Iso.ext h)
    rw [← EquivariantUnit.comp_app, hc]
  · intro h
    rw [show t'.comp f = t from EquivariantUnit.ext (funext fun T ↦ funext (h T))]

end Transport

section Invariants

/-- An invariant unit on the torsor descends along the unit isomorphism of the weight functor. -/
def invariantUnit (t : χ.EquivariantUnit 1 P) : Γ(S, ⊤)ˣ :=
  (unitsGlobalSectionsMulEquivAut (𝟙_ S.Modules)).symm
    (.of (χ.unitIso hJ hZ P ≪≫ χ.evaluationEquiv hJ hZ 1 P t))

/-- The descended unit restricts to the given function at every origin. -/
theorem invariantUnit_spec (t : χ.EquivariantUnit 1 P) (T : Over S)
    (p : P.sheaf.obj.obj (op T)) :
    Units.map T.hom.appTop.hom.toMonoidHom (χ.invariantUnit hJ hZ P t) = t.app T p := by
  apply Units.ext
  apply globalSectionsSmul_injective ((pullback T.hom).obj (𝟙_ S.Modules))
  refine (pullback_map_globalSectionsSmul T.hom (𝟙_ S.Modules)
    ↑(χ.invariantUnit hJ hZ P t)).symm.trans ?_
  unfold invariantUnit
  rw [globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  change (pullback T.hom).map ((χ.unitIso hJ hZ P).hom ≫ (χ.evaluationEquiv hJ hZ 1 P t).hom) = _
  rw [Functor.map_comp, χ.frame_one hJ hZ P T p, frame_evaluationEquiv]

end Invariants

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
