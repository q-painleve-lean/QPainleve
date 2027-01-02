/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.ScalarExtension
public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Functor

/-! # Naturality of transverse reconstruction under a change of coefficients -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module TauCeti TensorProduct
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    (S : Type u) [CommRing S] [Algebra R S] [Finite ι]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i)) {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))
    (hv : Function.Injective v)

local notation "hJ" => compl_support_comap_baseChangeProjection S hI

local notation "hqS" => fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S)
local notation "F" => transverseFunctor hq hu hb hy c hI hv
local notation "G" => transverseFunctor hqS hu hb hy c hJ hv
local notation "P" => qShiftPullback q S I
local notation "B" => baseChangeFunctor (o := o) (h := h) (q := q) S hu
local notation "η(" X ")" => transverseFunctor_obj hq hu hb hy c hI hv X
local notation "θ(" X ")" => transverseFunctor_obj hqS hu hb hy c hJ hv (Functor.obj B X)
local notation "e(" X ")" => IsScalarExtension.connectionIso (isScalarExtension_baseChange S hu X)
  hq hu hb hy c hI

/-- Extending scalars before reconstruction and pulling back the reconstructed
connection give naturally isomorphic functors on the affine ray category. -/
def transverseFunctorBaseChangeIso :
    (F) ⋙ (P) ≅ (B) ⋙ (G) :=
  NatIso.ofComponents (fun X ↦
    (P).mapIso (eqToIso η(X)) ≪≫ e(X) ≪≫ eqToIso (θ(X)).symm) (by
      intro X Y a
      have hn := (isScalarExtension_baseChange S hu X).connectionIso_hom_naturality
        hq hu hb hy c hI (isScalarExtension_baseChange S hu Y) hv a ((B).map a)
        (by
          intro z
          rw [baseChangeFunctor_map_linear, TensorProduct.mk_apply, TensorProduct.mk_apply,
            LinearMap.baseChange_tmul])
      simp only [Functor.comp_map, transverseFunctor_map, Functor.map_comp, Iso.trans_hom,
        Functor.mapIso_hom, eqToIso.hom, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hn]
      erw [transverseFunctor_map hqS hu hb hy c hJ hv ((B).map a)]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · rfl
      · exact (θ(X)).symm)

@[simp] theorem transverseFunctorBaseChangeIso_app (X : RayModule.{u, u} o h q v) :
    (transverseFunctorBaseChangeIso S hq hu hb hy c hI hv).app X =
      (P).mapIso (eqToIso η(X)) ≪≫ e(X) ≪≫ eqToIso (θ(X)).symm := by
  apply Iso.ext
  rfl

@[simp] theorem transverseFunctorBaseChangeIso_hom_app (X : RayModule.{u, u} o h q v) :
    (transverseFunctorBaseChangeIso S hq hu hb hy c hI hv).hom.app X =
      (P).map (eqToHom η(X)) ≫ (e(X)).hom ≫ eqToHom (θ(X)).symm := by rfl

@[simp] theorem transverseFunctorBaseChangeIso_inv_app (X : RayModule.{u, u} o h q v) :
    (transverseFunctorBaseChangeIso S hq hu hb hy c hI hv).inv.app X =
      eqToHom θ(X) ≫ (e(X)).inv ≫ (P).map (eqToHom (η(X)).symm) := by
  exact Category.assoc _ _ _

end QPainleve.IntegralTorus.RayModule
