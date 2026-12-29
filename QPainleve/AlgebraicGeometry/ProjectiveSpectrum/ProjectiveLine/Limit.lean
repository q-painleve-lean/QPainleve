/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
public import TauCeti.Algebra.Category.Ring.AdjoinFinset
import TauCeti.AlgebraicGeometry.Limits.BaseChange

/-! # The projective line as a limit of projective lines over finitely generated subalgebras -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type*) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

local notation "B(" s ")" => Algebra.adjoin R (s : Set A)
local notation "π(" T ")" => (projectiveLine T ↘ Spec (CommRingCat.of T))

/-- The projective line over an algebra is a cofiltered limit with affine
transition maps of projective lines over finitely generated subalgebras.
The projection to each stage is identified with coefficient extension. -/
theorem exists_isLimit_adjoinFinset :
    ∃ (I : Type u) (_ : Category.{u} I) (_ : IsCofiltered I)
      (D : I ⥤ Scheme.{u}) (p : (Functor.const I).obj (projectiveLine A) ⟶ D),
      Nonempty (IsLimit (Cone.mk _ p)) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j), IsAffineHom (D.map f)) ∧
      (∀ i, CompactSpace (D.obj i)) ∧ (∀ i, QuasiSeparatedSpace (D.obj i)) ∧
      ∀ i, ∃ (s : Finset A) (e : projectiveLine B(s) ≅ D.obj i),
        baseChangeProjection B(s) A ≫ e.hom = p.app i := by
  let D := (TauCeti.CommRingCat.adjoinFinsetDiagram R A).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (TauCeti.CommRingCat.adjoinFinsetCocone R A).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec
    (TauCeti.CommRingCat.isColimitAdjoinFinsetCocone R A).op
  let i : (Finset A)ᵒᵖ := Opposite.op ∅
  let r : projectiveLine B(i.unop) ⟶ D.obj i := π(B(i.unop))
  have h : IsPullback π(A) (baseChangeProjection B(i.unop) A) (c.π.app i) r :=
    (isPullback_baseChangeProjection B(i.unop) A).flip
  let C := (c.pullbackOver r).extend h.isoPullback.hom
  have hC : IsLimit C := (hc.pullbackOver r).ofIsoLimit
    ((c.pullbackOver r).extendIso h.isoPullback.symm)
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a) := by
    intro i j a
    dsimp [D]
    infer_instance
  have : ∀ j, CompactSpace (D.obj j) := by intro j; dsimp [D]; infer_instance
  have : ∀ j, QuasiSeparatedSpace (D.obj j) := by intro j; dsimp [D]; infer_instance
  have : QuasiCompact r := inferInstanceAs (QuasiCompact π(B(i.unop)))
  have : QuasiSeparated r := inferInstanceAs (QuasiSeparated π(B(i.unop)))
  refine ⟨Over i, inferInstance, inferInstance, D.pullbackOver r, C.π, ⟨hC⟩,
    fun _ _ _ ↦ inferInstance, inferInstance, inferInstance, fun j ↦ ?_⟩
  let s := j.left.unop
  have hs : B(i.unop) ≤ B(s) := Algebra.adjoin_mono (Finset.coe_subset.mpr j.hom.unop.le)
  let : Algebra B(i.unop) B(s) := (Subalgebra.inclusion hs).toRingHom.toAlgebra
  have : IsScalarTower B(i.unop) B(s) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h' : IsPullback π(B(s)) (baseChangeProjection B(i.unop) B(s)) (D.map j.hom) r :=
    (isPullback_baseChangeProjection B(i.unop) B(s)).flip
  refine ⟨s, h'.isoPullback, ?_⟩
  change _ = h.isoPullback.hom ≫ (c.pullbackOver r).π.app j
  apply pullback.hom_ext
  · erw [Category.assoc, h'.isoPullback_hom_fst, Category.assoc, Cone.pullbackOver_π_app_fst,
      h.isoPullback_hom_fst_assoc]
    exact (isPullback_baseChangeProjection B(s) A).w
  · erw [Category.assoc, h'.isoPullback_hom_snd, Category.assoc, Cone.pullbackOver_π_app_snd,
      h.isoPullback_hom_snd]
    exact baseChangeProjection_comp_baseChangeProjection B(i.unop) B(s) A

end TauCeti.AlgebraicGeometry.projectiveLine
