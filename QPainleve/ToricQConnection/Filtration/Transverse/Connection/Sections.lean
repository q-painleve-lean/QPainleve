/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Presentation

/-! # The transverse connection in the original ray module -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open LaurentPolynomial Multiplicative TwistedMonoidAlgebra
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)

variable
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

open scoped TorusAtZero

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf E)
local notation "H(" E ")" => Γ(M(E), U)
local notation "C(" X ")" => connection hq hu hb hy c hI X
local notation "P(" X ")" => transversePresentation hq hu hb hy c X
local notation "B(" E ")" => torusAction R q hI E
local notation "L" => LaurentPresentation.restriction q hI
local notation "Z(" X ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (action X)))
  (Orientation.projectionX o h q x)
local notation "act(" X ")" => Module.compHom (carrier X)
  (AlgHom.toRingHom (laurentEval (R := R) Z(X)))
local notation "tower(" X ")" => AlgHom.isScalarTower_compHom
  (laurentEval (R := R) Z(X)) (M := carrier X)

variable (X : RayModule.{u, u} o h q v)

local notation "η(" X ")" => connection_eq_glue hq hu hb hy c X hI

/-- Restricting the transverse connection recovers the Laurent presentation
in the original module, with both polynomial lattices and the shift. -/
def restrictionConnectionIso : (L).obj C(X) ≅ P(X) :=
  (L).mapIso (eqToIso η(X)) ≪≫ LaurentPresentation.restrictionGlueIso q hI P(X)

local notation "ι₀(" X ")" => restrictionConnectionIso hq hu hb hy c hI X
local notation "g(" X ")" => PolynomialLattices.gluedLaurentEquiv
  (LaurentPresentation.lattices P(X))

@[simp] theorem restrictionConnectionIso_hom_linear_apply (z : H(C(X))) :
    ι₀(X).hom.linear z = g(X) ((eqToHom η(X)).hom.hom.hom.app U z) := by
  erw [restrictionConnectionIso, Iso.trans_hom, LaurentPresentation.comp_linear,
    LinearMap.comp_apply, LaurentPresentation.restrictionGlueIso_hom_linear,
    Functor.mapIso_hom, eqToIso.hom]
  erw [LaurentPresentation.restriction_map_linear_apply]
  rfl

@[simp] theorem restrictionConnectionIso_inv_linear_apply (m : X.carrier) :
    ι₀(X).inv.linear m = (eqToHom (η(X)).symm).hom.hom.hom.app U (g(X).symm m) := by
  erw [restrictionConnectionIso, Iso.trans_inv, LaurentPresentation.comp_linear,
    LinearMap.comp_apply, LaurentPresentation.restrictionGlueIso_inv_linear,
    Functor.mapIso_inv, eqToIso.inv]
  erw [LaurentPresentation.restriction_map_linear_apply]
  rfl

/-- Identify the torus sections over the base ring, without choosing a
Laurent module instance on the original carrier. -/
def connectionSectionsEquiv : H(C(X)) ≃ₗ[R] X.carrier := by
  letI := act(X)
  have := tower(X)
  have hf := congrArg LaurentPresentation.Hom.linear ι₀(X).hom_inv_id
  have hg := congrArg LaurentPresentation.Hom.linear ι₀(X).inv_hom_id
  rw [LaurentPresentation.comp_linear, LaurentPresentation.id_linear] at hf hg
  let u : H(C(X)) ≃ₗ[R[T;T⁻¹]] X.carrier :=
    LinearEquiv.ofLinearMap ι₀(X).hom.linear ι₀(X).inv.linear hg hf
  exact u.restrictScalars R

local notation "e(" X ")" => connectionSectionsEquiv hq hu hb hy c hI X

theorem connectionSectionsEquiv_apply (z : H(C(X))) :
    e(X) z = ι₀(X).hom.linear z := by rfl

theorem connectionSectionsEquiv_symm_apply (m : X.carrier) :
    e(X).symm m = ι₀(X).inv.linear m := by rfl

/-- Each chart image is the intersection of the prescribed bounds for
the rays projecting to the corresponding end. -/
@[simp] theorem connectionSectionsEquiv_image_chartRange (i : Fin 2) :
    e(X) '' chartRange R M(C(X)) i =
      if i = 0 then {s | ∀ j, 0 < x (v j) → s ∈ X.step j (c j)}
      else {s | ∀ j, x (v j) < 0 → s ∈ X.step j (c j)} := by
  have he := LaurentPresentation.image_hom_linear_chart ι₀(X) i
  rw [LaurentPresentation.coe_restriction_obj_chart, coe_transversePresentation_chart] at he
  exact he

/-- The coordinate on torus sections acts by the normalized monomial. -/
@[simp↓] theorem connectionSectionsEquiv_X (z : H(C(X))) :
    e(X) (B(C(X)).X.val z) = X.action (o.projectionX h q x) (e(X) z) := by
  rw [torusAction_X, connectionSectionsEquiv_apply, connectionSectionsEquiv_apply]
  exact (ι₀(X).hom.linear.map_smul (T 1) z).trans
    (transversePresentation_smul_T_one hq hu hb hy c X _)

/-- The semilinear shift acts by the complementary monomial. -/
@[simp↓] theorem connectionSectionsEquiv_F (z : H(C(X))) :
    e(X) (B(C(X)).F.val z) = X.action (of (ofAdd y)) (e(X) z) := by
  have he := ι₀(X).hom.intertwine z
  erw [LaurentPresentation.restriction_obj_shift_apply, transversePresentation_shift_apply] at he
  rw [torusAction_F_apply]
  exact he

local notation "ε(" X ")" => connection_sheaf hq hu hb hy c hI X
local notation "ζ(" X ")" =>
  congrArg (fun V : FiniteLocallyFreeSheaf (projectiveLine R) ↦ V.obj) ε(X)

/-- In the recovered coordinates, a horizontal morphism acts by the ray
morphism assigned to it by full faithfulness. -/
theorem connectionSectionsEquiv_app {X Y : RayModule.{u, u} o h q v} (hv : Function.Injective v)
    (f : C(X) ⟶ C(Y)) (z : H(C(X))) :
    e(Y) (f.hom.hom.hom.app U z) =
      (connectionHomEquiv hq hu hb hy c hI hv X Y f).linear (e(X) z) := by
  let F := RelativeDifferenceConnection.forget (qShift R q).hom I ⋙
    (isFiniteLocallyFree (projectiveLine R)).ι
  rw [connectionSectionsEquiv_apply, connectionSectionsEquiv_apply,
    restrictionConnectionIso_hom_linear_apply, restrictionConnectionIso_hom_linear_apply,
    connectionHomEquiv_apply]
  rw [show (eqToHom η(Y)).hom.hom.hom = eqToHom ζ(Y) from eqToHom_map F η(Y),
    show (eqToHom η(X)).hom.hom.hom = eqToHom ζ(X) from eqToHom_map F η(X)]
  erw [transverseMap_gluedLaurentEquiv]
  exact congrArg P(Y).lattices.gluedLaurentEquiv
    (eqToHom_comp_comp_eqToHom_app (ζ(X)).symm f.hom.hom.hom ζ(Y) U z).symm

end QPainleve.IntegralTorus.RayModule
