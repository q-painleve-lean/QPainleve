/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Pullback
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp

/-! # Action of morphisms on cohomology under successive changes of base -/

public section

open CategoryTheory TensorProduct AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent

universe u

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {T : Type u} [CommRing T] [Algebra R T] {Z : Scheme.{u}} [Z.Over (Spec (.of T))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (φ : S →ₐ[R] T) (f : Z ⟶ Y)
    (W : CommSq f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    {k : Z ⟶ X} (w : f ≫ g = k)
    (K : CommSq k (Z ↘ Spec (.of T)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))))

include W in
/-- Pulling a cohomology class along a second square applies the map
of test algebras to the coefficient factor of the original comparison. -/
theorem cohomologyPullback_cohomologyBaseChange (M : X.Modules) (i : ℕ)
    (x : S ⊗[R] Cohomology M i) :
    cohomologyMapBaseLinear T Z ((pullbackComp f g).hom.app M ≫
        (pullbackCongr w).hom.app M) i
        (f.cohomologyPullback _ i (cohomologyBaseChange H M i x)) =
      cohomologyBaseChange K M i (φ.toLinearMap.rTensor _ x) := by
  subst k
  rw [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, cohomologyBaseChange_tmul,
      cohomologyBaseChange_tmul, f.cohomologyPullback_base_smul W.w, LinearMap.map_smul,
      coe_cohomologyMapBaseLinear, Scheme.Hom.cohomologyPullback_comp_apply]
    rfl

include W in
/-- A morphism carrying one class to another after base change retains
this property when restricted to a further test algebra. -/
theorem cohomologyMapBaseLinear_modulesPullHom_of_eq {M N : X.Modules}
    (a : (pullback g).obj M ⟶ (pullback g).obj N) (i : ℕ)
    (x : S ⊗[R] Cohomology M i) (y : S ⊗[R] Cohomology N i)
    (h : cohomologyMapBaseLinear S Y a i (cohomologyBaseChange H M i x) =
      cohomologyBaseChange H N i y) :
    cohomologyMapBaseLinear T Z (modulesPullHom a f k k w w) i
        (cohomologyBaseChange K M i (φ.toLinearMap.rTensor _ x)) =
      cohomologyBaseChange K N i (φ.toLinearMap.rTensor _ y) := by
  have he := (modulesPullHom_eq_iff a f k k w w _).mp rfl
  rw [← cohomologyPullback_cohomologyBaseChange H φ f W w K,
    ← cohomologyPullback_cohomologyBaseChange H φ f W w K,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, Category.assoc, ← he,
    cohomologyMapBaseLinear_comp, LinearMap.comp_apply, ← h,
    coe_cohomologyMapBaseLinear T Z ((pullback f).map a),
    coe_cohomologyMapBaseLinear S Y a, f.cohomologyPullback_cohomologyMap]

include W in
/-- Further pullback of a morphism acts on extended cohomology by changing
coefficients along the algebra homomorphism. -/
theorem pullbackCohomologyMap_modulesPullHom_rTensor {M N : X.Modules} (i : ℕ)
    (hN : Function.Bijective (cohomologyBaseChange H N i))
    (kN : Function.Bijective (cohomologyBaseChange K N i))
    (a : (pullback g).obj M ⟶ (pullback g).obj N) (x : S ⊗[R] Cohomology M i) :
    pullbackCohomologyMap K i kN (modulesPullHom a f k k w w) (φ.toLinearMap.rTensor _ x) =
      φ.toLinearMap.rTensor _ (pullbackCohomologyMap H i hN a x) := by
  rw [pullbackCohomologyMap_apply_eq_iff]
  exact cohomologyMapBaseLinear_modulesPullHom_of_eq H φ f W w K _ i x _
    ((pullbackCohomologyMap_apply_eq_iff H i hN a x _).mp rfl)

end CategoryTheory.CommSq
