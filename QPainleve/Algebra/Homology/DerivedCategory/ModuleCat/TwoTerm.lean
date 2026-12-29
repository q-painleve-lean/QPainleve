/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.IsoLocus
public import QPainleve.RingTheory.Spectrum.Prime.AcyclicLocus

/-! # The two-term acyclic locus in the derived category -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {M N : ModuleCat.{u} R} [Module.Flat R M] [Module.Flat R N]
    (a : M ⟶ N) (j : ℤ)

/-- For maps of flat modules, derived detection specializes to the
ordinary test on the two-term complex, without any finiteness assumption. -/
theorem isoLocus_singleFunctor_map :
    isoLocus ((singleFunctor _ j).map a) = a.hom.acyclicLocus := by
  ext p
  let F := p.asIdeal.ResidueField
  let := HasDerivedCategory.standard (ModuleCat.{u} F)
  let f := algebraMap R F
  have hp : p.asIdeal = RingHom.ker f := p.asIdeal.ker_algebraMap_residueField.symm
  rw [mem_isoLocus_iff _ f hp, LinearMap.mem_acyclicLocus]
  have h := (f.derivedExtendScalarsSingleHom j).naturality a
  rw [← isIso_comp_right_iff _ ((f.derivedExtendScalarsSingleHom j).app N),
    ← CategoryTheory.Functor.comp_map, h, isIso_comp_left_iff, CategoryTheory.Functor.comp_map,
    isIso_iff_of_reflects_iso]
  have h' := ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := F) a
  rw [← isIso_comp_right_iff _ (ModuleCat.extendScalarsAlgebraMapIso (S := F) N).hom,
    h', isIso_comp_left_iff, ConcreteCategory.isIso_iff_bijective]
  rfl

end DerivedCategory
