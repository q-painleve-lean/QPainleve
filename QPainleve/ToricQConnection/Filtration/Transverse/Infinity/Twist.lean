/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Infinity
public import QPainleve.ToricQConnection.Filtration.Transverse.RationalShift
public import QPainleve.ToricQConnection.Filtration.Transverse.Twist

/-! # Infinity twists of transverse rational connections -/

public noncomputable section

open CategoryTheory MonoidalCategory LinearMap Module Submodule
open AlgebraicGeometry LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    [hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1))]
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  hp hx hb l
local notation "L(" l ")" => transverseLattices ha hex hD hq he hu hf
  hp hx hb l
local notation "opX" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) opX))

open FiniteLocallyFreeSheaf PolynomialLattices

variable (n : ℤ)

local notation "c'" => twistCut (fun i ↦ x (v i)) c 0 n
local notation "Jₙ" => rationalInfinityLine R q (0 + n)
local notation "e" => rationalInfinityFrame R q (0 + n)
local notation "G" => genericFiber (projectiveLine R)
local notation "f" => Iso.trans (β_ (RationalDifferenceConnection.bundle Jₙ) E(c))
  (eqToIso (congrArg (E(c) ⊗ ·) (rationalInfinityLine_bundle R q (0 + n))))
local notation "g" => transverseTwistIso ha hex hD hq he hu hf hp hx hb c 0 n

/-- Move a twist supported at infinity into the negative bounds
of the transverse bundle, using the normalized frame over the torus. -/
def transverseInfinityIso : (Jₙ).bundle ⊗ E(c) ≅ E(c') :=
  f ≪≫ ObjectProperty.isoMk _ g

local notation "τ" => transverseInfinityIso ha hex hD hq he hu hf hx hb c n

@[simp] theorem transverseInfinityIso_hom :
    (τ).hom = (f).hom ≫ ObjectProperty.homMk (g).hom := by rfl

@[simp] theorem transverseInfinityIso_inv :
    (τ).inv = ObjectProperty.homMk (g).inv ≫ (f).inv := by rfl

local notation "T" => genericFiberTensorEquiv e E(c)

/-- On Laurent sections the infinity comparison is the identity
in the fixed frame. This holds for every integral twist. -/
@[simp↓] theorem genericFiber_map_transverseInfinityIso_hom (m : M) :
    letI := act
    ((G).map (τ).hom).hom.hom ((T) ((L(c)).toGenericFiber m)) =
      (L(c')).toGenericFiber m := by
  let := act
  rw [transverseInfinityIso_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [toGenericFiber_apply, genericFiber_map_braiding_rationalInfinityLine_hom]
  have hcancel :
      ((G).map (eqToHom (congrArg (E(c) ⊗ ·)
        (rationalInfinityLine_bundle R q (0 + n))))).hom.hom
        (((G).map (eqToHom (congrArg (E(c) ⊗ ·)
          (rationalInfinityLine_bundle R q (0 + n))).symm)).hom.hom
          ((E(c) ⊗ (ObjectProperty.FullSubcategory.mk
            (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
              (0 + n)) (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) :
              FiniteLocallyFreeSheaf (projectiveLine R))).sectionsToGenericFiber
            (Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
              (coord R 0) ⊓
            Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
              (coord R 1))
            ((untwistOnTorus R E(c).obj 0 n).symm ((L(c)).gluedLaurentEquiv.symm m)))) =
        (E(c) ⊗ (ObjectProperty.FullSubcategory.mk
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
            (0 + n)) (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) :
            FiniteLocallyFreeSheaf (projectiveLine R))).sectionsToGenericFiber _
          ((untwistOnTorus R E(c).obj 0 n).symm ((L(c)).gluedLaurentEquiv.symm m)) := by
    have hcomp :
        (G).map (eqToHom (congrArg (E(c) ⊗ ·)
          (rationalInfinityLine_bundle R q (0 + n))).symm) ≫
        (G).map (eqToHom (congrArg (E(c) ⊗ ·)
          (rationalInfinityLine_bundle R q (0 + n)))) = 𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
    exact LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hcomp) _
  erw [eqToIso.hom, hcancel, ← sectionsToGenericFiber_naturality,
    ← toGenericFiber_gluedLaurentEquiv L(c'), ObjectProperty.homMk_hom,
    gluedLaurentEquiv_transverseTwistIso_hom_app,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

@[simp↓] theorem genericFiber_map_transverseInfinityIso_inv (m : M) :
    letI := act
    ((G).map (τ).inv).hom.hom ((L(c')).toGenericFiber m) =
      (T) ((L(c)).toGenericFiber m) := by
  let := act
  rw [← genericFiber_map_transverseInfinityIso_hom ha hex hD hq he hu hf hx hb c n m]
  exact ModuleCat.inv_hom_apply
    ((finiteProjectiveModules (projectiveLine R).functionField).ι.mapIso ((G).mapIso τ)) _

/-- The horizontal frame and the Laurent sections determine the entire
bundle comparison, even when the base is not a field. -/
theorem eq_transverseInfinityIso_iff (i : (Jₙ).bundle ⊗ E(c) ≅ E(c')) :
    letI := act
    i = τ ↔ ∀ m : M,
      ((G).map i.hom).hom.hom ((T) ((L(c)).toGenericFiber m)) =
        (L(c')).toGenericFiber m := by
  let := act
  constructor
  · rintro rfl
    exact genericFiber_map_transverseInfinityIso_hom ha hex hD hq he hu hf hx hb c n
  intro hi
  apply Iso.ext
  apply (G).map_injective
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  have H : ((G).map i.hom).hom.hom.comp (T).toLinearMap =
      ((G).map (τ).hom).hom.hom.comp (T).toLinearMap := by
    apply LinearMap.ext_on_range ((E(c)).span_range_sectionsToGenericFiber_eq_top _
      ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1)))
    intro z
    have hz := (hi ((L(c)).gluedLaurentEquiv z)).trans
      (genericFiber_map_transverseInfinityIso_hom ha hex hD hq he hu hf hx hb c n _).symm
    rw [toGenericFiber_gluedLaurentEquiv] at hz
    exact hz
  exact (LinearMap.cancel_right (T).surjective).mp H

variable {w : N} (hw : x w = 1)

local notation "C(" l ")" => transverseRationalConnection ha hex hD hq he hu hf hx hb l hw
local notation "F(" l ")" => transverseRationalShift ha hex hD hq he hu hf hx hb l hw
local notation "K" => Scheme.functionField (projectiveLine R)
local notation "uτ" => genericFiber_map_transverseInfinityIso_hom ha hex hD hq he hu hf hx hb c n

private theorem semiconj_infinity :
    Function.Semiconj ((G).map (τ).hom).hom (Jₙ ⊗ C(c)).toFrobeniusModule.obj.frobenius
      (C(c')).toFrobeniusModule.obj.frobenius := by
  let := act
  let j := (T).trans (((finiteProjectiveModules K).ι.mapIso ((G).mapIso τ)).toLinearEquiv)
  have hj (m : M) : j ((L(c)).toGenericFiber m) = (L(c')).toGenericFiber m := uτ m
  have H := (eq_transverseRationalShift_iff ha hex hD hq he hu hf hx hb c hw
    (j.symm.toLinearMap.comp ((F(c')).comp j.toLinearMap))).mpr (by
      intro m
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, hj, transverseRationalShift_toGenericFiber, ← hj,
        LinearEquiv.symm_apply_apply])
  intro z
  obtain ⟨y, rfl⟩ := (T).surjective z
  have hh := RationalDifferenceConnection.semiconj_frobenius_genericFiberTensorEquiv
    Jₙ C(c) e (frobenius_rationalInfinityFrame_one R q (0 + n)) y
  erw [← hh, transverseRationalConnection_frobenius, transverseRationalConnection_frobenius]
  change j (F(c) y) = F(c') (j y)
  exact (j.symm_apply_eq.mp (DFunLike.congr_fun H y)).symm

open RationalDifferenceConnection

/-- Moving all negative bounds by the signed periods realizes the infinity
twist as an isomorphism of rational connections on the whole projective line. -/
def transverseRationalInfinityIso : Jₙ ⊗ C(c) ≅ C(c') := by
  have hc := (((Jₙ ⊗ C(c)).comm_iff_semiconj_frobenius C(c') ((G).map (τ).hom)).mpr
    (semiconj_infinity ha hex hD hq he hu hf hx hb c n hw)).symm
  erw [pullbackGenericMap_map] at hc
  exact RationalDifferenceConnection.isoMk τ (ObjectProperty.hom_ext _ hc)

local notation "φ" => transverseRationalInfinityIso ha hex hD hq he hu hf hx hb c n hw

@[simp] theorem transverseRationalInfinityIso_hom_hom_hom :
    (φ).hom.hom.hom = (τ).hom := by
  unfold transverseRationalInfinityIso
  exact RationalDifferenceConnection.isoMk_hom_hom_hom _ _

@[simp] theorem transverseRationalInfinityIso_inv_hom_hom :
    (φ).inv.hom.hom = (τ).inv := by
  unfold transverseRationalInfinityIso
  exact RationalDifferenceConnection.isoMk_inv_hom_hom _ _

end QPainleve.IntegralTorus
