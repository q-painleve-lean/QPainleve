/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import QPainleve.AlgebraicGeometry.Modules.Point
import QPainleve.AlgebraicGeometry.Modules.Subobject.AffineRange

/-! # Images of quasi-coherent subobjects under affine base change -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}} {M N : (Spec R).Modules}
local notation "G" => moduleSpecΓFunctor (R := R)

/-- The range of the pulled back map is the image of the scalar extension
of the range. Quasi-coherence of the source suffices. -/
@[simp]
theorem map_range_moduleSpecΓPullback [M.IsQuasicoherent] (φ : R ⟶ S) (f : M ⟶ N) :
    (dsimp% (letI := φ.hom.toAlgebra;
      ((LinearMap.range ((G).map f).hom).baseChange S).map ((φ.moduleSpecΓPullback.app N).hom))) =
      LinearMap.range (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map f)).hom := by
  let := φ.hom.toAlgebra
  have he := φ.moduleSpecΓPullback.naturality f
  simp only [Functor.comp_map] at he
  erw [← LinearMap.range_baseChange, ← LinearMap.range_comp]
  change LinearMap.range (((ModuleCat.extendScalars φ.hom).map ((G).map f) ≫
    φ.moduleSpecΓPullback.app N).hom) = _
  rw [he, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  rw [← φ.moduleSpecΓPullbackIso_hom]
  exact ModuleCat.range_eq_top_of_epi _

/-- On sections, the range of a pulled-back subobject equals the range of the
pulled-back inclusion map. -/
@[simp]
theorem range_moduleSpecΓFunctor_pulled_arrow {Y : Scheme.{u}} {M : Y.Modules}
    (f : Spec S ⟶ Y) (U : Subobject M)
    [((pullback f).obj M).IsQuasicoherent] [((pullback f).obj (U : Y.Modules)).IsQuasicoherent] :
    LinearMap.range (moduleSpecΓFunctor.map (pulled f U).arrow).hom =
      LinearMap.range (moduleSpecΓFunctor.map ((pullback f).map U.arrow)).hom := by
  rw [pulled_eq_imageSubobject, range_moduleSpecΓFunctor_imageSubobject_arrow]

/-- After an arbitrary extension of scalars the step is recomputed as
an image. The original inclusion may lose injectivity. -/
theorem map_baseChange_eq_range_pulled [M.IsQuasicoherent] (φ : R ⟶ S)
    (U : Subobject M) [(U : (Spec R).Modules).IsQuasicoherent] :
    let := φ.hom.toAlgebra
    ((LinearMap.range ((G).map U.arrow).hom).baseChange S).map
      (φ.moduleSpecΓPullbackIso M).hom.hom =
        LinearMap.range (moduleSpecΓFunctor.map (pulled (Spec.map φ) U).arrow).hom := by
  dsimp only
  simp only [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, map_range_moduleSpecΓPullback,
    range_moduleSpecΓFunctor_pulled_arrow]

section

variable {I : Type*} [M.IsQuasicoherent] {U : I → Subobject M}

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- Compare the intersection of the images after a change of rings with
the intersection in the module of sections of the new ambient sheaf. -/
theorem iInf_baseChange_eq_bot_iff_pulled (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    {A : CommRingCat.{u}} (φ : R ⟶ A) :
    let := φ.hom.toAlgebra
    (⨅ i, (S (U i)).baseChange A) = ⊥ ↔ (⨅ i, S (pulled (Spec.map φ) (U i))) = ⊥ := by
  intro alg
  let a : TensorProduct R A (moduleSpecΓFunctor.obj M) ≃ₗ[A]
      moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M) :=
    (φ.moduleSpecΓPullbackIso M).toLinearEquiv
  let e := Submodule.orderIsoMapComap a
  rw [← e.injective.eq_iff, e.map_bot, e.map_iInf]
  refine iff_of_eq (congrArg (fun p ↦ p = ⊥) ?_)
  exact iInf_congr fun i ↦ map_baseChange_eq_range_pulled φ (U i)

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

end

end AlgebraicGeometry.Scheme.Modules
