/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineSections
import QPainleve.AlgebraicGeometry.Modules.Point
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Range

/-! # Images of quasi-coherent subobjects under affine base change -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits hiding pullback

universe u

namespace CategoryTheory.Subobject

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

/-- The canonical base-change isomorphism carries the scalar extension of the
section image of a quasi-coherent subobject onto the section image of its
pullback. -/
theorem map_baseChange_range_arrow_eq_range_pulled {R : CommRingCat.{u}} {M : (Spec R).Modules}
    [M.IsQuasicoherent] (V : Subobject M) [(V : (Spec R).Modules).IsQuasicoherent]
    {A : CommRingCat.{u}} (φ : R ⟶ A) :
    let := φ.hom.toAlgebra
    ((LinearMap.range (moduleSpecΓFunctor.map V.arrow).hom).baseChange A).map
        (φ.moduleSpecΓPullbackIso M).hom.hom =
      LinearMap.range (moduleSpecΓFunctor.map (pulled (Spec.map φ) V).arrow).hom := by
  let := φ.hom.toAlgebra
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, pulled_eq_imageSubobject,
    range_moduleSpecΓFunctor_imageSubobject_arrow]
  exact φ.map_range_moduleSpecΓPullback V.arrow

end CategoryTheory.Subobject

namespace AlgebraicGeometry.Scheme.Modules

variable {I : Type*} {R : CommRingCat.{u}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    {U : I → Subobject M}

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- Compare the intersection of the images after a change of rings with
the intersection in the module of sections of the new ambient sheaf. -/
theorem iInf_baseChange_eq_bot_iff_pulled (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    {A : CommRingCat.{u}} (φ : R ⟶ A) :
    let := φ.hom.toAlgebra
    (⨅ i, (S (U i)).baseChange A) = ⊥ ↔ (⨅ i, S (pulled (Spec.map φ) (U i))) = ⊥ := by
  dsimp only
  let a : letI := φ.hom.toAlgebra; TensorProduct R A (moduleSpecΓFunctor.obj M) ≃ₗ[A]
      moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M) :=
    (φ.moduleSpecΓPullbackIso M).toLinearEquiv
  let e := Submodule.orderIsoMapComap a
  rw [← e.injective.eq_iff, e.map_bot, e.map_iInf]
  refine iff_of_eq (congrArg (fun p ↦ p = ⊥) (iInf_congr fun i ↦ ?_))
  have := hU i
  exact (U i).map_baseChange_range_arrow_eq_range_pulled φ

/-- For a fixed test ring, giving a morphism of spectra amounts to
specifying its algebra structure on the linear side. -/
theorem forall_iInf_range_pulled_eq_bot_iff
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent) (A : CommRingCat.{u}) :
    (∀ g : Spec A ⟶ Spec R, (⨅ i, S (pulled g (U i))) = ⊥) ↔
      ∀ [Algebra R A], (⨅ i, (S (U i)).baseChange A) = ⊥ := by
  constructor
  · intro h _
    let φ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
    have H := (iInf_baseChange_eq_bot_iff_pulled hU φ).mpr (h _)
    have ha : φ.hom.toAlgebra = ‹Algebra R A› := toAlgebra_algebraMap
    rwa [ha] at H
  · intro h x
    let := (Spec.preimage x).hom.toAlgebra
    rw [← Spec.map_preimage x]
    exact (iInf_baseChange_eq_bot_iff_pulled hU (Spec.preimage x)).mp h

/-- When the target spectrum has at most one point, vanishing of the pulled-back
intersection is equivalent to vanishing of the base-changed section intersection. -/
theorem iInf_pulled_eq_bot_iff_baseChange_of_subsingleton
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    {A : CommRingCat.{u}} [Subsingleton (Spec A)] (φ : R ⟶ A) :
    let := φ.hom.toAlgebra
    (⨅ i, pulled (Spec.map φ) (U i)) = ⊥ ↔ (⨅ i, (S (U i)).baseChange A) = ⊥ := by
  intro alg
  exact (iInf_eq_bot_iff_iInf_range_eq_bot _).trans
    (iInf_baseChange_eq_bot_iff_pulled hU φ).symm

/-- Over a spectrum with at most one point, vanishing of the pulled-back
intersection for all morphisms into `Spec R` is equivalent to vanishing after
all scalar extensions to `A`. -/
theorem forall_iInf_pulled_eq_bot_iff_baseChange_of_subsingleton
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    (A : CommRingCat.{u}) [Subsingleton (Spec A)] :
    (∀ x : Spec A ⟶ Spec R, (⨅ i, pulled x (U i)) = ⊥) ↔
      ∀ [Algebra R A], (⨅ i, (S (U i)).baseChange A) = ⊥ :=
  (forall_congr' fun _ ↦ iInf_eq_bot_iff_iInf_range_eq_bot _).trans
    (forall_iInf_range_pulled_eq_bot_iff hU A)

end AlgebraicGeometry.Scheme.Modules
