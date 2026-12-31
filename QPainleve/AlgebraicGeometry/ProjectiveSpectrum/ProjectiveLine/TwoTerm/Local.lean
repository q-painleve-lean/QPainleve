/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Cech.Derived
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Basic
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Model.Cover
import QPainleve.AlgebraicGeometry.Scheme.AffineLift
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Local free two-term presentations over an arbitrary coefficient ring

Use a Noetherian model on a neighborhood, then shrink in the original
base so that the comparison complex becomes free in both degrees. This
chooses the complex before any further change of base.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "PB(" B "," A ")" => pullback (baseChangeProjection B A)

private noncomputable def tensorZeroIso (M : (projectiveLine R).Modules) :
    M ⊗ Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 0 ≅ M :=
  (tensorLeft M).mapIso (Proj.unitIsoTwistingSheafZero _).symm ≪≫ ρ_ M

/-- At every point of the base a bundle admits a finite free two-term
model of its ordered Čech complex on a neighborhood. This same complex
computes its derived direct image on every subsequent base change. -/
theorem exists_isAffineOpen_twoTerm_computesDerivedDirectImage
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ ∃ hU : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
      let M := (PB(R,A)).obj E.obj
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (ψ : P ⟶ standardOrderedCechComplex A M),
        P.IsStrictlyGE 0 ∧ P.IsStrictlyLE 1 ∧
        (∀ i, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) ∧ QuasiIso ψ ∧
        P.ComputesDerivedDirectImage (projectiveLine A ↘ Spec (.of A)) M := by
  obtain ⟨𝒰, hu, h⟩ := exists_finite_isAffineOpen_cover_pullback_twist_iso R E
  obtain ⟨U, hU, hs⟩ := hu s
  obtain ⟨a, B, _, p, V, _, _, e⟩ := h U hU
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  obtain ⟨r, hr, h⟩ := exists_forall_quasiIso_standardOrderedCechComplex B V.obj
    (isFlatOver_of_isFiniteLocallyFree _ V.property) (p (a.isoSpec.hom ⟨s, hs⟩))
  obtain ⟨W, hw, hW, hg⟩ := a.exists_isAffineOpen_lift_fromSpec p hs
    (V := PrimeSpectrum.basicOpen r) hr
  refine ⟨W, hw, hW, ?_⟩
  let A := Γ(Spec (.of R), W)
  obtain ⟨g, hgf, hgp⟩ := hg hW.fromSpec (by rw [hW.range_fromSpec])
  let : Algebra B A := (Spec.preimage (g ≫ p)).hom.toAlgebra
  have hr' : IsUnit (algebraMap B A r) := by
    apply (PrimeSpectrum.range_comap_subset_basicOpen_iff _ _).mp
    change Set.range (Spec.map (Spec.preimage (g ≫ p))) ⊆ _
    rw [Spec.map_preimage]
    exact hgp
  have he := e g 0
  rw [hgf] at he
  let : Algebra R A := (Spec.preimage hW.fromSpec).hom.toAlgebra
  obtain ⟨i⟩ := he
  obtain ⟨P, ψ, h₀, h₁, hP, hψ⟩ := h A hr'
    ((PB(B,A)).mapIso (tensorZeroIso B V.obj).symm ≪≫ i ≪≫
      (PB(R,A)).mapIso (tensorZeroIso R E.obj))
  have hM := isFiniteLocallyFree_pullback (baseChangeProjection R A) E.property
  refine ⟨P, ψ, h₀, h₁, hP, hψ,
    CochainComplex.ComputesDerivedDirectImage.of_quasiIso_orderedCechComplex
      (coordinateOpens A) _ (fun j ↦ isAffineOpen_basicOpen_coord A j.down)
      (iSup_coordinateOpens_eq_top A) (isFlatOver_of_isFiniteLocallyFree _ hM)
      1 (fun j ↦ ?_) ψ⟩
  have := (hP j).2
  exact Module.Flat.of_free

end TauCeti.AlgebraicGeometry.projectiveLine
