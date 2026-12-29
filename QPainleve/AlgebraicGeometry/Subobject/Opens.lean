/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.FactorThru
public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.FlatOpen
public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# The largest open contained in a scheme subobject

An open belongs to the subobject if its inclusion factors as a scheme map.
For a general subobject this gives more information than the underlying set.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.Subobject

variable {S T : Scheme.{u}} (A : Subobject S)

/-- Flat open tests factor through a subobject precisely over the
isomorphism locus of its inclusion. -/
theorem factors_iff_range_subset_isoLocus {g : T ⟶ S} [Flat g] (hg : IsOpenMap g) :
    A.Factors g ↔ Set.range g ⊆ A.arrow.isoLocus := by
  rw [(isPullback g A).factors_iff_isIso_snd, ← Scheme.Hom.isoLocus_eq_top_iff,
    (isPullback g A).isoLocus_eq_preimage hg, Scheme.Hom.preimage_eq_top_iff_range_subset]

/-- The subobject contains an open scheme-theoretically exactly when
that open lies in its isomorphism locus. -/
@[simp] theorem factors_ι_iff_le_isoLocus (U : S.Opens) :
    A.Factors U.ι ↔ U ≤ A.arrow.isoLocus := by
  rw [A.factors_iff_range_subset_isoLocus U.ι.isOpenEmbedding.isOpenMap, Scheme.Opens.range_ι]
  rfl

/-- An open inclusion lies below a subobject exactly when the open lies
in the isomorphism locus of the subobject's arrow. -/
@[simp] theorem mk_ι_le_iff_le_isoLocus (U : S.Opens) :
    Subobject.mk U.ι ≤ A ↔ U ≤ A.arrow.isoLocus := by
  rw [← Limits.imageSubobject_mono, Limits.imageSubobject_le_iff_factors,
    A.factors_ι_iff_le_isoLocus]

/-- Scheme opens embed into subobjects with right adjoint the largest
open on which the inclusion is an isomorphism. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.opensGaloisCoinsertion (S : Scheme.{u}) :
    GaloisCoinsertion (fun U : S.Opens ↦ Subobject.mk U.ι)
      (fun A : Subobject S ↦ A.arrow.isoLocus) := by
  have gc : GaloisConnection (fun U : S.Opens ↦ Subobject.mk U.ι)
      (fun A : Subobject S ↦ A.arrow.isoLocus) :=
    fun U A ↦ A.mk_ι_le_iff_le_isoLocus U
  apply gc.toGaloisCoinsertion
  intro U
  have h := ((Subobject.mk U.ι).factors_ι_iff_le_isoLocus _).mpr le_rfl
  rwa [IsOpenImmersion.mk_factors_iff, Scheme.Opens.range_ι, Scheme.Opens.range_ι] at h

/-- The largest open in the subobject of an open inclusion is the original open. -/
@[simp] theorem _root_.AlgebraicGeometry.Scheme.Opens.isoLocus_arrow_mk_ι (U : S.Opens) :
    (Subobject.mk U.ι).arrow.isoLocus = U :=
  S.opensGaloisCoinsertion.u_l_eq U

/-- If the entire image lies in this open then the subobject is
represented by the open itself. -/
theorem eq_mk_isoLocus_of_range_subset (h : Set.range A.arrow ⊆ A.arrow.isoLocus) :
    A = Subobject.mk A.arrow.isoLocus.ι := by
  refine le_antisymm (le_of_factors ?_) (S.opensGaloisCoinsertion.gc.l_u_le A)
  rwa [IsOpenImmersion.mk_factors_iff, Scheme.Opens.range_ι]

end CategoryTheory.Subobject
