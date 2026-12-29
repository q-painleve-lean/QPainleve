/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.SingleFunctor
public import QPainleve.AlgebraicGeometry.Subobject.Opens
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Stratum
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus.OpenImmersion
import QPainleve.AlgebraicGeometry.Subobject

/-! # The schematic graph stratum controls graph neighbourhoods on every test scheme -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S) (n : ℤ)
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]
    {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

/-- On any base change the open is computed by pulling back the
*schematic* stratum first, then taking its largest open. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_eq_isoLocus
    [HasDerivedCategory.{w'} Y.Modules] (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      ((Subobject.pullback g).obj (f.graphLineStratum M hM)).arrow.isoLocus := by
  apply eq_of_forall_le_iff
  intro V
  rw [le_derivedGraphLineLocus_singleFunctor_pullback_iff,
    ← f.graphLineStratum_factors_iff M hM ((isPullback_morphismRestrict q V).flip.paste_horiz H),
    ← Subobject.factors_ι_iff_le_isoLocus, Limits.pullback_factors_iff]

variable [HasDerivedCategory.{w} X.Modules]

/-- With finite support, the maximal graph open is the scheme-theoretic
interior of the graph stratum. Flatness of the family is not assumed. -/
theorem derivedGraphLineLocus_singleFunctor_eq_isoLocus :
    f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) =
      (f.graphLineStratum M hM).arrow.isoLocus := by
  have h := f.derivedGraphLineLocus_singleFunctor_pullback_eq_isoLocus n M hM
    (IsPullback.id_horiz f)
  rw [Subobject.pullback_id] at h
  exact (f.derivedGraphLineLocus_congr n _
    ((singleFunctor _ n).mapIso ((pullbackId X).app M).symm)).trans h

/-- The stratum is open precisely when its universal family lies above
the maximal open of the given sheaf. This test sees nilpotents. -/
theorem isOpenImmersion_graphLineStratum_iff_range_subset :
    IsOpenImmersion (f.graphLineStratum M hM).arrow ↔
      Set.range (f.graphLineStratum M hM).arrow ⊆
        f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  rw [derivedGraphLineLocus_singleFunctor_eq_isoLocus f n M hM,
    isOpenImmersion_iff_range_subset_isoLocus]

/-- Checking the pointwise graph condition suffices precisely if every
residue-field graph line spreads to a graph-line neighbourhood. -/
theorem isOpenImmersion_graphLineStratum_iff_residueField :
    IsOpenImmersion (f.graphLineStratum M hM).arrow ↔
      ∀ s : S, (Limits.pullback.snd f (S.fromSpecResidueField s)).graphLineProperty
        ((pullback (Limits.pullback.fst f (S.fromSpecResidueField s))).core.obj ⟨M⟩) →
          s ∈ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  rw [isOpenImmersion_graphLineStratum_iff_range_subset f n M hM]
  simp only [Set.subset_def, Subobject.mem_range_arrow_iff_factors_fromSpecResidueField,
    f.graphLineStratum_factors_iff M hM (IsPullback.of_hasPullback f _)]
  rfl

/-- An open graph stratum gives base change for the graph locus in any
choice of derived categories on the two total spaces. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_of_isOpenImmersion_graphLineStratum
    [HasDerivedCategory.{w'} Y.Modules] [IsOpenImmersion (f.graphLineStratum M hM).arrow]
    (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  rw [derivedGraphLineLocus_singleFunctor_pullback_eq_isoLocus f n M hM H,
    derivedGraphLineLocus_singleFunctor_eq_isoLocus f n M hM]
  exact (Subobject.isPullback g _).isoLocus_eq_preimage_of_isOpenImmersion

/-- Pulling back the largest open commutes with *all* changes of base
if and only if the schematic graph stratum is already open. For necessity
it suffices to test on the stratum itself. -/
theorem isOpenImmersion_graphLineStratum_iff_forall_pullback :
    IsOpenImmersion (f.graphLineStratum M hM).arrow ↔
      ∀ {Y T : Scheme.{u}} [HasDerivedCategory.{u + 1} Y.Modules]
        {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}, IsPullback p q f g →
          q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj ⟨M⟩)) =
            g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj ⟨M⟩) := by
  constructor
  · intro h Y T _ p q g H
    exact f.derivedGraphLineLocus_singleFunctor_pullback_of_isOpenImmersion_graphLineStratum
      n M hM H
  · intro h
    let j := (f.graphLineStratum M hM).arrow
    let := HasDerivedCategory.standard (Limits.pullback f j).Modules
    rw [isOpenImmersion_graphLineStratum_iff_range_subset f n M hM,
      ← preimage_eq_top_iff_range_subset, ← h (IsPullback.of_hasPullback f j),
      derivedGraphLineLocus_eq_top_iff, ObjectProperty.singleCore_singleFunctor_obj_iff]
    exact f.graphLineProperty_graphLineStratum M hM

end AlgebraicGeometry.Scheme.Hom
