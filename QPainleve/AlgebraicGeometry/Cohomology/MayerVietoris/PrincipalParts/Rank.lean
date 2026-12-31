/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank

/-! # The diagonal rank condition from cohomology -/

public section

open CategoryTheory Function LinearMap Module AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {ι W : Type*} [AddCommGroup W] [Module R W]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) (A : ι → Submodule R W) (p : ι → Prop)
    (hu : ∀ w, (∀ i, p i → w ∈ A i) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → w ∈ A i) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))


variable (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))
    (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

include hUV hu hv hi hδ in
/-- Surjectivity with the specified finite projective kernel is equivalent
to independent approximation on the two opens, vanishing of the first
cohomology and the corresponding rank condition on global sections. -/
theorem hasDiagonalRank_iff_cohomology (r : ℕ) :
    Submodule.HasDiagonalRank A r ↔
      Surjective (LinearMap.pi fun i : Subtype p ↦ (A i).mkQ) ∧
      Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i).mkQ) ∧
      Subsingleton (Cohomology M 1) ∧
      Module.Finite R (Cohomology M 0) ∧ Projective R (Cohomology M 0) ∧
      ∀ q : PrimeSpectrum R, rankAtStalk (Cohomology M 0) q = r := by
  let a i := (A i).mkQ
  let E := cohomologyZeroEquivKerPi hUV e a p
    (by simpa [a] using hu) (by simpa [a] using hv) hi ≪≫ₗ
    LinearEquiv.ofEq _ (⨅ i, A i) (by
      rw [ker_pi]; exact iInf_congr fun i ↦ Submodule.ker_mkQ (A i))
  have hp : Projective R (Cohomology M 0) ↔ Projective R ↥(⨅ i, A i) :=
    ⟨fun _ ↦ Projective.of_equiv E, fun _ ↦ Projective.of_equiv E.symm⟩
  rw [Submodule.hasDiagonalRank_iff, Module.Finite.equiv_iff E, hp, rankAtStalk_eq_of_equiv E,
    surjective_pi_iff_cohomologyOne hUV e a p (by simpa [a] using hu)
      (by simpa [a] using hv) hδ]
  simp only [a, and_assoc]

end TauCeti.AlgebraicGeometry
