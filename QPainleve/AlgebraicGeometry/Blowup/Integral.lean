/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Integrality of blowups

A blowup of a locally Noetherian integral scheme along a center with nonempty complement is
integral. The isomorphism off the center identifies a schematically dense open of the
blowup with an integral open of the base.
In particular, this applies to the blowup of a closed point on a smooth integral surface.
-/

public section

open CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A blowup of a locally Noetherian integral scheme along a center with nonempty complement
is integral. -/
theorem isIntegral_blowup_of_nonempty_compl_support {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hU : Nonempty I.support.compl) : IsIntegral I.blowup := by
  let U : X.Opens := I.support.compl
  let e := asIso (I.blowupToBase ∣_ U)
  let j := (I.blowupToBase ⁻¹ᵁ U).ι
  have : Nonempty U := hU
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (I.blowupToBase ⁻¹ᵁ U).toScheme := IsIntegral.of_isIso e.inv
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  have : IsSchemeTheoreticallyDominant j := by
    have hj :=
      I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    rwa [compl_support_comap] at hj
  have : IsReduced I.blowup := IsSchemeTheoreticallyDominant.isReduced j
  have := j.irreducibleSpace_of_isDominant
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {X : Scheme} {p : X}

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- The blowup of a closed point on an integral smooth surface over a field
is integral. -/
theorem isIntegral_blowup_closed_point {k : Type*} [Field k] [IsIntegral X]
    (g : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 g]
    (hp : IsClosed ({p} : Set X)) : IsIntegral (Iₚ).blowup := by
  have : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have := g.nontrivial_of_smoothOfRelativeDimension (n := 2) two_ne_zero
  have hI : (X.fromSpecResidueField p).ker = Iₚ :=
    X.ker_fromSpecResidueField_eq_vanishingIdeal p
  rw [← hI]
  exact isIntegral_blowup_of_nonempty_compl_support _
    (X.nonempty_compl_support_ker_fromSpecResidueField hp).to_subtype

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

/-- Blowing up the reduced closure of a non-generic point of a locally Noetherian integral scheme
gives an integral scheme. -/
theorem isIntegral_pointBlowup (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X]
    (p : X) (hp : p ≠ genericPoint X) : IsIntegral (X.fromSpecResidueField p).ker.blowup := by
  apply (X.fromSpecResidueField p).ker.isIntegral_blowup_of_nonempty_compl_support
  refine ⟨genericPoint X, ?_⟩
  rw [← SetLike.mem_coe, Closeds.coe_compl, Set.mem_compl_iff, Scheme.Hom.support_ker,
    range_fromSpecResidueField, ← specializes_iff_mem_closure]
  exact fun h ↦ hp (h.antisymm (genericPoint_specializes p)).eq

end AlgebraicGeometry.Scheme
