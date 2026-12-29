/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Support
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Tilde

/-!
# The closed support of a perfect complex

On an affine chart with a perfect model, the union of the supports of
cohomology sheaves is the complement of the derived fibre vanishing locus.
In particular it is closed, including over a non-Noetherian base where the
individual cohomology sheaves need not be finitely presented.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

open TauCeti TauCeti.DerivedDeRham

section Affine

variable {R : CommRingCat.{u}} [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w''} (Spec R).Modules] (M : DerivedCategory (ModuleCat.{u} R))

theorem cohomologySupport_mapDerivedCategory_tilde_obj :
    cohomologySupport ((tilde.functor R).mapDerivedCategory.obj M) =
      ⋃ i : ℤ, Module.support R ((homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  rw [cohomologySupport_def]
  refine Set.iUnion_congr fun i ↦ ?_
  refine (stalkSupport_eq_of_iso
    (((tilde.functor R).mapDerivedCategoryCompHomologyFunctorIso i).app M)).trans ?_
  exact tilde.stalkSupport _

variable {M} {j : Spec R ⟶ X} [IsOpenImmersion j]
    (hM : IsPerfect R M)
    (e : (tilde.functor R).mapDerivedCategory.obj M ≅ j.derivedRestrict.obj K)

include hM e

/-- On an affine chart admitting a perfect model, its derived fibre test
computes the inverse image of the intrinsic support. -/
theorem preimage_cohomologySupport_eq_compl_vanishingLocus :
    j ⁻¹' cohomologySupport K = M.vanishingLocusᶜ := by
  rw [← cohomologySupport_derivedRestrict, ← cohomologySupport_eq_of_iso e,
    cohomologySupport_mapDerivedCategory_tilde_obj, M.compl_vanishingLocus_eq_iUnion_support hM]

theorem notMem_cohomologySupport_iff_isZero_derivedExtendScalars
    {F : Type u} [Field F] [HasDerivedCategory (ModuleCat.{u} F)] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) :
    j p ∉ cohomologySupport K ↔ IsZero ((derivedExtendScalars f).obj M) := by
  change (p : Spec R) ∉ j ⁻¹' cohomologySupport K ↔ _
  rw [preimage_cohomologySupport_eq_compl_vanishingLocus hM e]
  exact (not_not (a := p ∈ M.vanishingLocus)).trans (M.mem_vanishingLocus_iff f hp)

end Affine

/-- The support of a perfect complex is closed on an arbitrary scheme. -/
theorem isClosed_cohomologySupport (hK : isPerfect X K) : IsClosed (cohomologySupport K) := by
  let (U : X.Opens) : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hxU, P, hP, ⟨e⟩⟩ := exists_isAffineOpen_of_isPerfect hK x
  let := HasDerivedCategory.standard (Spec Γ(X, U)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨M, hM, ⟨i⟩⟩ := hU.exists_isPerfect_iso_derivedRestrict_fromSpec hP e
  have he : hU.fromSpec ⁻¹' (cohomologySupport K)ᶜ = M.vanishingLocus := by
    rw [Set.preimage_compl, preimage_cohomologySupport_eq_compl_vanishingLocus hM i]
    exact compl_compl M.vanishingLocus
  refine ⟨hU.fromSpec '' M.vanishingLocus, Set.image_subset_iff.mpr he.ge,
    hU.fromSpec.isOpenMap _ (M.isOpen_vanishingLocus hM), ?_⟩
  rw [← he, Set.image_preimage_eq_inter_range, hU.range_fromSpec]
  exact ⟨hx, hxU⟩

end AlgebraicGeometry.Scheme.Modules
