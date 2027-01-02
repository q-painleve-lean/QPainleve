/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Recognition
public import QPainleve.ToricQConnection.Filtration.Transverse.Recognition.Transport
import QPainleve.ToricQConnection.Filtration.Transverse.Recognition.Unique

/-!
# The essential image on a fixed module of torus sections

A relative connection comes from the transverse construction precisely
when its torus sections admit integral filtrations for the prescribed
directions, generators and chart images. For distinct primitive directions
there is at most one such family at a given cut. This concerns the integral
ray category before adding ordered refinements, index and stability.
-/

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
local notation "B(" E ")" => torusAction R q hI E
local notation "e(" X ")" => connectionSectionsEquiv hq hu hb hy c hI X

variable (X : RayModule.{u, u} o h q v)
    (E : RelativeDifferenceConnection (qShift R q).hom I)

local notation "chart(" E ")" => chartRange R M(E)
local notation "res(" f ")" => LinearMap.restrictScalars R (Hom.appₗ f U)

/-- Read the integral filtrations of a transverse model on the torus
sections of any isomorphic connection. -/
theorem isTransverseFiltration_of_iso (φ : C(X) ≅ E) :
    IsTransverseFiltration B(E) (x ∘ v) (y ∘ v) c chart(E)
      (fun i n ↦ (X.step i n).map
        (res(φ.hom.hom.hom.hom).comp e(X).symm.toLinearMap)) := by
  let F := RelativeDifferenceConnection.forget (qShift R q).hom I ⋙
    (isFiniteLocallyFree (projectiveLine R)).ι
  let g : H(C(X)) ≃ₗ[R] H(E) := (sectionsLinearEquiv (F.mapIso φ) U).restrictScalars R
  have hg : g.toLinearMap = res(φ.hom.hom.hom.hom) := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.restrictScalars_apply, Hom.appₗ_apply]
    exact sectionsLinearEquiv_apply (F.mapIso φ) U z
  let f := e(X).symm.trans g
  have hf : f.toLinearMap.comp e(X).toLinearMap = res(φ.hom.hom.hom.hom) :=
    (e(X).symm_comp_cancel_right g.toLinearMap).trans hg
  have ht := (torusIsoEquiv R q hI C(X) E φ).property
  rw [torusIsoEquiv_apply] at ht
  have hs := (comp_connectionSectionsEquiv_mem_intertwiners_iff hq hu hb hy c hI X E
    f.toLinearMap).mp (by rw [hf]; exact ht.1)
  rw [← hg]
  apply X.isTransverseFiltration_map hy f hs.1 hs.2
  intro i
  rw [← connectionSectionsEquiv_image_chartRange hq hu hb hy c hI X, Set.image_image]
  change (f.toLinearMap.comp e(X).toLinearMap) '' _ = _
  rw [hf]
  exact (ht.2 i).image_eq

/-- Reconstruct the given connection, with the comparison uniquely
specified by the identity on the original module of torus sections.
The projection need not distinguish the rays for this direction. -/
theorem existsUnique_iso_of_isTransverseFiltration
    {P : ι → ℤ → Submodule R H(E)}
    (H₀ : IsTransverseFiltration B(E) (x ∘ v) (y ∘ v) c chart(E) P)
    {w : N} (hw : x w = 1) (he : o.intersectionForm w = y) :
    let Y := H₀.rayModule (h := h) hw he
    ∃! φ : C(Y) ≅ E, ∀ z, φ.hom.hom.hom.hom.app U z = e(Y) z := by
  let Y := H₀.rayModule (h := h) hw he
  have hop : rayOperatorEquiv o h q hw Y.action = B(E) := by
    exact (rayOperatorEquiv o h q hw).apply_symm_apply B(E)
  apply (existsUnique_iso_connection_app_eq_iff hq hu hb hy c hI Y E LinearMap.id).mpr
  refine ⟨⟨fun z ↦ ?_, fun z ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [← hop, o.rayOperatorEquiv_X_eq_map_projectionX]
    rfl
  · rw [← hop, rayOperatorEquiv_F, he]
    rfl
  · rw [H₀.chart i]
    exact Set.bijOn_id _

variable (hv : Function.Injective v)

/-- An intrinsic test for the essential image. It quantifies only over
filtrations on the given sections, using the given coordinate and shift.
The model is unique there, even when the graded pieces have rank zero. -/
theorem essImage_transverseFunctor_iff_existsUnique :
    (transverseFunctor hq hu hb hy c hI hv).essImage E ↔
      ∃! P : ι → ℤ → Submodule R H(E),
        IsTransverseFiltration B(E) (x ∘ v) (y ∘ v) c chart(E) P := by
  constructor
  · rintro ⟨Y, ⟨φ⟩⟩
    rw [transverseFunctor_obj] at φ
    have H₀ := isTransverseFiltration_of_iso hq hu hb hy c hI Y E φ
    exact ⟨_, H₀, fun _ K ↦ K.eq hy hu hv hb H₀⟩
  · rintro ⟨P, H₀, -⟩
    obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
    obtain ⟨φ, -, -⟩ :=
      existsUnique_iso_of_isTransverseFiltration hq hu hb hy c hI E H₀ hw he
    refine ⟨H₀.rayModule (h := h) hw he, ?_⟩
    rw [transverseFunctor_obj]
    exact ⟨φ⟩

end QPainleve.IntegralTorus.RayModule
