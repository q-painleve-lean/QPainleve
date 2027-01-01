/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.SemilinearSections
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.LocalLattice.Sections
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Restriction of a rational difference operator to regular sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (A : RationalDifferenceConnection σ) {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ σ.hom ⁻¹ᵁ U)
    (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))

/-- If the connection lifts to a bundle isomorphism, Frobenius on a generic
section is pullback of that section followed by the inverse of the lift. -/
theorem frobenius_sectionsToGenericFiber_of_mapIso_eq
    (d : A.bundle ≅ (FiniteLocallyFreeSheaf.pullback σ.hom).obj A.bundle)
    (hd : (genericFiber X).mapIso d = A.connectionIso) (s : Γ(A.bundle.obj, U)) :
    A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s) =
      A.bundle.sectionsToGenericFiber V
        (d.inv.hom.app V ((eqToHom (pullback_obj_obj σ.hom A.bundle).symm).app V
          (σ.hom.pullbackSectionsLE A.bundle.obj U V h s))) := by
  erw [toFrobeniusModule_frobenius_apply_eq_connectionIso_inv_pullbackGenericSemilinear,
    ← hd, Functor.mapIso_inv, sectionsToGenericFiber_naturality,
    sectionsToGenericFiber_pullbackSectionsLE]

include hA in
/-- On the regular locus of the forward operator `A⁻¹ σ`, a section over `U`
has a unique shifted section over `V` with the prescribed generic value. -/
theorem existsUnique_frobeniusSections :
    ∃! φ : Γ(A.bundle.obj, U) →ₛₗ[(σ.hom.appLE U V h).hom] Γ(A.bundle.obj, V),
      ∀ s, A.bundle.sectionsToGenericFiber V (φ s) =
        A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s) :=
  (existsUnique_semilinear_sections_iff σ.hom A.toFrobeniusModule.obj.frobenius h).mpr
    (mapsTo_range_sectionsToGenericFiber_of_mapsTo (g := σ.hom) h hA)

/-- The semilinear action of `A⁻¹ σ` on sections. The two opens may differ.
Only the forward lattice inclusions are required. -/
def frobeniusSections :
    Γ(A.bundle.obj, U) →ₛₗ[(σ.hom.appLE U V h).hom] Γ(A.bundle.obj, V) :=
  (A.existsUnique_frobeniusSections h hA).choose

@[simp]
theorem sectionsToGenericFiber_frobeniusSections (s : Γ(A.bundle.obj, U)) :
    A.bundle.sectionsToGenericFiber V (A.frobeniusSections h hA s) =
      A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s) :=
  (A.existsUnique_frobeniusSections h hA).choose_spec.1 s

theorem frobeniusSections_injective :
    Function.Injective (A.frobeniusSections h hA) := by
  intro s t hst
  apply A.bundle.sectionsToGenericFiber_injective U
  apply A.frobenius_bijective.1
  rw [← sectionsToGenericFiber_frobeniusSections A h hA,
    ← sectionsToGenericFiber_frobeniusSections A h hA, hst]

/-- Restricting the two opens commutes with the shift. -/
theorem frobeniusSections_restrict {U' V' : X.Opens} [Nonempty U'] [Nonempty V']
    (i : U' ⟶ U) (j : V' ⟶ V) (h' : V' ≤ σ.hom ⁻¹ᵁ U') (s : Γ(A.bundle.obj, U)) :
    A.frobeniusSections h' (fun x hx ↦ hA x (leOfHom j hx)) (A.bundle.obj.presheaf.map i.op s) =
      A.bundle.obj.presheaf.map j.op (A.frobeniusSections h hA s) := by
  apply A.bundle.sectionsToGenericFiber_injective V'
  rw [sectionsToGenericFiber_frobeniusSections, sectionsToGenericFiber_restrict,
    sectionsToGenericFiber_restrict, sectionsToGenericFiber_frobeniusSections]

/-- Local surjectivity suffices to obtain surjectivity on arbitrary
nonempty opens as soon as the shifted open covers the source. -/
theorem frobeniusSections_surjective (hs : Set.SurjOn σ.hom V U)
    (hl : ∀ x ∈ V, Set.SurjOn A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x)) :
    Function.Surjective (A.frobeniusSections h hA) := by
  intro t
  have ht := surjOn_range_sectionsToGenericFiber_of_surjOn
    A.frobenius_bijective.1 hs hl
  obtain ⟨_, ⟨s, rfl⟩, he⟩ := ht (Set.mem_range_self t)
  exact ⟨s, A.bundle.sectionsToGenericFiber_injective V
    ((A.sectionsToGenericFiber_frobeniusSections h hA s).trans he)⟩

attribute [local instance] Scheme.Modules.sectionsBaseModule Scheme.algebraOfOver

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [σ.hom.IsOver (Spec (.of R))]

/-- Over the constant ring, the forward shift is linear on sections,
also when they are taken on two different opens. -/
def frobeniusSectionsₗ : Γ(A.bundle.obj, U) →ₗ[R] Γ(A.bundle.obj, V) := by
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj U
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj V
  refine (A.frobeniusSections h hA).restrictScalarsₛₗ (τ := RingHom.id R) fun r ↦ ?_
  rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.algebraMap_eq_baseRingToStructurePresheaf_app]
  exact Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R σ.hom h r

@[simp]
theorem frobeniusSectionsₗ_apply (s : Γ(A.bundle.obj, U)) :
    A.frobeniusSectionsₗ h hA R s = A.frobeniusSections h hA s := by
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj U
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj V
  unfold frobeniusSectionsₗ
  rw [LinearMap.restrictScalarsₛₗ_apply]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
