/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Thickening
public import QPainleve.AlgebraicGeometry.Grassmannian.Incidence

/-! # Transport of subobjects with equal quotient ranks along a relative divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [RelativeDimensionLE 1 (X ↘ Spec (.of R))]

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
  obtain ⟨n, -, hn⟩ := exists_forall_isFinite_and_isIso_unit_pow_pair (fun _ : Unit ↦ D)
    (fun _ ↦ hD) (fun _ ↦ cokernel U.arrow) (fun _ ↦ cokernel V.arrow)
    (fun _ ↦ hs) (fun _ ↦ ht)
  obtain ⟨hf, hu, hv⟩ := hn n le_rfl ()
  have : IsAffine (D ^ n).subscheme :=
    isAffine_of_isAffineHom ((D ^ n).subscheme ↘ Spec (.of R))
  exact (D ^ n).subschemeι.mapIso_pulled_eq_iff_factors_of_isVectorBundleOfRank
    H U V hU hV a

end AlgebraicGeometry.Scheme.IdealSheafData
