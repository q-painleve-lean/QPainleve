/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Gluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import QPainleve.Algebra.Polynomial.Laurent.Action

/-!
# Gluing polynomial lattices in Laurent coordinates

The first chart acts by evaluating polynomials at the Laurent variable, the
second by evaluation at its inverse. Transfer the two inclusions to the
structure sheaf before applying the equivalence for torus lattices.
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial Module

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "j" i:arg => Quiver.Hom.op (homOfLE (inf_basicOpen_coord_le R i))
local notation "t" i:arg => (T (ite (i = (0 : Fin 2)) 1 (-1)) : R[T;T⁻¹])
local notation "a" i:arg => AlgHom.toRingHom (Polynomial.aeval (R := R) (t i))
local notation "e" => AlgEquiv.toRingEquiv (AlgEquiv.symm (torusCoordinateAlgEquiv R 0))

attribute [local instance] Scheme.algebraOfOver laurentModule

private theorem restrict_polynomial (i : Fin 2) (p : Polynomial R) :
    (e) (((P).presheaf.map (j i)).hom (affineCoordinateAlgEquiv R i p)) = (a i) p := by
  change (torusCoordinateAlgEquiv R 0).symm
    ((P).presheaf.map _ (affineCoordinateAlgEquiv R i p)) = Polynomial.aeval _ p
  rw [restrict_affineCoordinateAlgEquiv]
  fin_cases i
  · simp
  · erw [torusCoordinateAlgEquiv_one, AlgEquiv.symm_apply_apply]
    have h : invert (Polynomial.toLaurent p) = Polynomial.aeval (T (-1) : R[T;T⁻¹]) p := by
      rw [← Polynomial.toLaurentAlg_apply, ← Polynomial.aeval_T_one,
        ← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        invert_T]
    exact h

private theorem exists_chart (i : Fin 2) (L : Set M)
    (h : letI := Module.compHom M (a i)
         ∃ A : Submodule (Polynomial R) M, (A : Set M) = L ∧
           Module.Finite (Polynomial R) A ∧ Projective (Polynomial R) A ∧
           IsLocalizedModule (Submonoid.powers Polynomial.X) A.subtype) :
    let := Module.compHom M (e).toRingHom
    ∃ C : ModuleCat.{u} Γ(P, D(i)), ∃ f : C →ₛₗ[((P).presheaf.map (j i)).hom] M,
      Function.Injective f ∧ Set.range f = L ∧ Submodule.span Γ(P, U) L = ⊤ ∧
      Module.Finite Γ(P, D(i)) C ∧ Projective Γ(P, D(i)) C := by
  let := Module.compHom M (a i)
  let := Module.compHom M (e).toRingHom
  obtain ⟨A, rfl, hf, hp, hl⟩ := h
  let b := (affineCoordinateAlgEquiv R i).symm.toRingEquiv
  let := Module.compHom A b.toRingHom
  let f : A →ₛₗ[((P).presheaf.map (j i)).hom] M :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        obtain ⟨p, rfl⟩ := (affineCoordinateAlgEquiv R i).surjective r
        change (a i) ((affineCoordinateAlgEquiv R i).symm _) • x.val =
          (e) (((P).presheaf.map (j i)).hom (affineCoordinateAlgEquiv R i p)) • x.val
        rw [AlgEquiv.symm_apply_apply, restrict_polynomial] }
  have := RingHomInvPair.of_ringEquiv b
  have := RingHomInvPair.of_ringEquiv_symm b
  let g : A ≃ₛₗ[(b : Γ(P, D(i)) →+* Polynomial R)] A :=
    { Equiv.refl _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨ModuleCat.of _ A, f, Subtype.val_injective, Subtype.range_coe, ?_,
    Module.Finite.compHom_of_surjective b.toRingHom b.surjective, Projective.of_equiv g.symm⟩
  apply top_unique
  intro x _
  obtain ⟨⟨y, p, k, rfl⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers Polynomial.X) A.subtype x
  let r := torusCoordinateAlgEquiv R 0 (t i ^ k)
  have hr : IsUnit r := ((isUnit_T _).pow k).map (torusCoordinateAlgEquiv R 0)
  rw [← Submodule.smul_mem_iff_of_isUnit _ hr]
  apply Submodule.subset_span
  change (e) (torusCoordinateAlgEquiv R 0 (t i ^ k)) • x ∈ A
  change (a i) (Polynomial.X ^ k) • x = y.val at hy
  rw [map_pow, show (a i) Polynomial.X = t i from Polynomial.aeval_X _] at hy
  rw [show (e) (torusCoordinateAlgEquiv R 0 (t i ^ k)) = _ from
    (torusCoordinateAlgEquiv R 0).symm_apply_apply _, hy]
  exact y.prop

/-- Given two finite projective polynomial lattices localizing to a common Laurent
module, there is a vector bundle with precisely these chart images under a single
Laurent-linear identification. The parameter is `T 1` at zero and `T (-1)` at infinity. -/
theorem exists_vectorBundle_of_polynomial_lattices (L : Fin 2 → Set M)
    (h : ∀ i, letI := Module.compHom M (a i)
              ∃ A : Submodule (Polynomial R) M, (A : Set M) = L i ∧
                Module.Finite (Polynomial R) A ∧ Projective (Polynomial R) A ∧
                IsLocalizedModule (Submonoid.powers Polynomial.X) A.subtype) :
    ∃ E : FiniteLocallyFreeSheaf P, ∃ f : Γ(E.obj, U) ≃ₗ[R[T;T⁻¹]] M,
      ∀ i, f '' chartRange R E.obj i = L i := by
  let := Module.compHom M (e).toRingHom
  choose C g hi hg hs hp using fun i ↦ exists_chart R i (L i) (h i)
  let B : TorusLattices R :=
    ⟨⟨ModuleCat.of _ M, C, g, hi, fun i ↦ by rw [hg]; exact hs i⟩,
      (ModuleCat.LatticeFamily.isFiniteProjective_iff _).mpr hp⟩
  let E := (torusLatticeEquivalence R).inverse.obj B
  let f := gluedTorusEquiv R B
  let l : Γ(E.obj, U) ≃ₗ[R[T;T⁻¹]] M :=
    { f.toAddEquiv with
      map_smul' := by
        intro p x
        change f (p • x) = p • (f x : M)
        rw [laurentModule_smul]
        rw [map_smul]
        change (torusCoordinateAlgEquiv R 0).symm (torusCoordinateAlgEquiv R 0 p) • (f x : M) = _
        rw [AlgEquiv.symm_apply_apply] }
  exact ⟨E, l, fun i ↦ (gluedTorusEquiv_image_chartRange R B i).trans (hg i)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
