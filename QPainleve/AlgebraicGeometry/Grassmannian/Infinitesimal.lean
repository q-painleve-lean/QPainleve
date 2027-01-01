/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Thickening
public import QPainleve.AlgebraicGeometry.Grassmannian.Incidence
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.TransportIdeal

/-! # Uniform tests for subobjects supported on a closed set -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [RelativeDimensionLE 1 (X ↘ Spec (.of R))]

section

variable {ι : Type*} [Finite ι] (D : ι → X.IdealSheafData)
    (hD : ∀ i, (D i).IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (U : ι → Subobject M) (V : ι → Subobject N)
    [∀ i, (U i : X.Modules).IsQuasicoherent] [∀ i, (V i : X.Modules).IsQuasicoherent]
    [∀ i, (cokernel (U i).arrow).IsFiniteType] [∀ i, (cokernel (V i).arrow).IsFiniteType]
    (hs : ∀ i, ((cokernel (U i).arrow).annihilator (fun A ↦
      (cokernel (U i).arrow).finite_sections_of_isAffineOpen _ A.property)).support ≤ (D i).support)
    (ht : ∀ i, ((cokernel (V i).arrow).annihilator (fun A ↦
      (cokernel (V i).arrow).finite_sections_of_isAffineOpen _ A.property)).support ≤ (D i).support)

include hD hs ht

local notation "j(" i "," m ")" => subschemeι (D i ^ m)

variable (hU : ∀ i, ((pushforward (X ↘ Spec (.of R))).obj
      (cokernel (U i).arrow)).IsFinitePresentation)
    (hV : ∀ i, isFiniteLocallyFree (Spec (.of R))
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel (V i).arrow)))

local notation "π(" S ")" => Limits.pullback.fst (X ↘ Spec (CommRingCat.of R))
  (Spec.algebraMap R S)

include hU hV in
/-- The simultaneous transport locus of a given morphism has a unique defining
ideal. The source quotients need only finitely presented direct images.
All sufficiently thick restrictions give the same equations as ideals,
including over nonreduced algebras. -/
theorem existsUnique_fg_cutsOutOn_forall_pulled_factors [M.IsFiniteType] (f : M ⟶ N) :
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (R := R) (fun S _ _ ↦
      ∀ i, (pulled π(S) (V i)).Factors ((pulled π(S) (U i)).arrow ≫ (pullback π(S)).map f)) := by
  obtain ⟨n, -, hn⟩ := exists_forall_isFinite_and_isIso_unit_pow D hD
    (fun i ↦ cokernel (U i).arrow) (fun i ↦ cokernel (V i).arrow) hs ht
  have hf (i : ι) := (hn n le_rfl i).1
  have ha (i : ι) : IsAffine (D i ^ n).subscheme :=
    isAffine_of_isAffineHom ((D i ^ n).subscheme ↘ Spec (.of R))
  have hu (i : ι) := (hn n le_rfl i).2.1
  have hv (i : ι) := (hn n le_rfl i).2.2
  let J := fun i ↦ (j(i,n)).restrictionTransportIdeal R f (U i) (V i)
  have hc : (⨆ i, J i).CutsOutOn (R := R) (fun S _ _ ↦
      ∀ i, (pulled π(S) (V i)).Factors ((pulled π(S) (U i)).arrow ≫ (pullback π(S)).map f)) := by
    exact Ideal.CutsOutOn.iSup (fun i ↦
      (j(i,n)).cutsOutOn_restrictionTransportIdeal_of_isFiniteLocallyFree
        f (U i) (V i) (hV i))
  refine ⟨_, ⟨Submodule.fg_iSup J ?_, hc⟩, fun _ h ↦ h.2.unique hc⟩
  intro i
  obtain ⟨hfV, hpV⟩ := (j(i,n)).finite_projective_quotient_range_restriction
    (V i).arrow R (hV i)
  exact (j(i,n)).restrictionTransportIdeal_fg f (U i) (V i) (hU i)

end

/-- For a single pair of stages with equal quotient ranks and support on the same
relative divisor, one-sided transport by an isomorphism after base change implies
equality of the transported stages. -/
theorem mapIso_pulled_eq_iff_factors (D : X.IdealSheafData)
    (hD : D.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (U : Subobject M) (V : Subobject N)
    [(U : X.Modules).IsQuasicoherent] [(V : X.Modules).IsQuasicoherent]
    [(cokernel U.arrow).IsFiniteType] [(cokernel V.arrow).IsFiniteType]
    (hs : ((cokernel U.arrow).annihilator (fun A ↦
      (cokernel U.arrow).finite_sections_of_isAffineOpen _ A.property)).support ≤ D.support)
    (ht : ((cokernel V.arrow).annihilator (fun A ↦
      (cokernel V.arrow).finite_sections_of_isAffineOpen _ A.property)).support ≤ D.support)
    {k : ℕ} (hU : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel U.arrow)))
    (hV : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel V.arrow)))
    {S : Type u} [CommRing S] [Algebra R S] {X' : Scheme.{u}} [X'.Over (Spec (.of S))]
    {p : X' ⟶ X}
    (H : IsPullback p (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (a : (pullback p).obj M ≅ (pullback p).obj N) :
    Subobject.mapIsoToOrderIso a (pulled p U) = pulled p V ↔
      (pulled p V).Factors ((pulled p U).arrow ≫ a.hom) := by
  obtain ⟨n, -, hn⟩ := exists_forall_isFinite_and_isIso_unit_pow (fun _ : Unit ↦ D)
    (fun _ ↦ hD) (fun _ ↦ cokernel U.arrow) (fun _ ↦ cokernel V.arrow)
    (fun _ ↦ hs) (fun _ ↦ ht)
  obtain ⟨hf, hu, hv⟩ := hn n le_rfl ()
  have : IsAffine (D ^ n).subscheme :=
    isAffine_of_isAffineHom ((D ^ n).subscheme ↘ Spec (.of R))
  exact (D ^ n).subschemeι.mapIso_pulled_eq_iff_factors_of_isVectorBundleOfRank
    H U V hU hV a

end AlgebraicGeometry.Scheme.IdealSheafData
