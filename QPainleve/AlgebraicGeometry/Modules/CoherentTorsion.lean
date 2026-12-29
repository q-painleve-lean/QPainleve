/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Exact
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian

/-! # The weak Serre subcategory of coherent torsion sheaves -/

public section

universe u

open CategoryTheory Limits TopologicalSpace

open scoped ZeroObject

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) [IrreducibleSpace X]

/-- Finitely presented modules whose stalk vanishes at the generic point. On a locally
Noetherian irreducible scheme these are the coherent sheaves supported on a strict closed subset. -/
def coherentTorsion : ObjectProperty X.Modules :=
  fun M ↦ M.IsFinitePresentation ∧ genericPoint X ∉ M.stalkSupport

/-- Membership amounts to finite presentation and vanishing at the generic point. -/
theorem coherentTorsion_def (M : X.Modules) :
    coherentTorsion X M ↔ M.IsFinitePresentation ∧ genericPoint X ∉ M.stalkSupport :=
  Iff.rfl

theorem coherentTorsion_le_isFinitePresentation :
    coherentTorsion X ≤ isFinitePresentation X := fun _ h ↦ h.1

/-- On a locally Noetherian scheme one can test coherence by quasi-coherence and finite type. -/
theorem coherentTorsion_iff {X : Scheme.{u}} [IrreducibleSpace X] [IsLocallyNoetherian X]
    {M : X.Modules} :
    coherentTorsion X M ↔ M.IsQuasicoherent ∧ M.IsFiniteType ∧ genericPoint X ∉ M.stalkSupport := by
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨inferInstance, inferInstance, hx⟩
  · rintro ⟨h, h', hx⟩
    exact ⟨(isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation, hx⟩

instance : (coherentTorsion X).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(isFinitePresentation X).prop_of_iso e h.1, by
    rw [← stalkSupport_eq_of_iso e]
    exact h.2⟩

instance : (coherentTorsion X).ContainsZero := by
  refine ⟨0, isZero_zero _, (isFinitePresentation X).prop_zero, ?_⟩
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton]
  exact (isZero_iff_forall_subsingleton_stalk _).mp (isZero_zero _) _

instance [IsLocallyNoetherian X] : (coherentTorsion X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have := Fork.IsLimit.mono hk
    exact ⟨(isFinitePresentation X).prop_of_isLimit_kernelFork hk hM.1 hN.1,
      fun h ↦ hM.2 (mem_stalkSupport.mpr <|
        k.ι.setOf_nontrivial_stalk_subset_of_mono (mem_stalkSupport.mp h))⟩

instance : (coherentTorsion X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have := Cofork.IsColimit.epi hk
    exact ⟨(isFinitePresentation X).prop_of_isColimit_cokernelCofork hk hM.1 hN.1,
      fun h ↦ hN.2 (mem_stalkSupport.mpr <|
        k.π.setOf_nontrivial_stalk_subset_of_epi (mem_stalkSupport.mp h))⟩

instance : (coherentTorsion X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hs h₁ h₃ := by
    refine ⟨(isFinitePresentation X).prop_X₂_of_shortExact hs h₁.1 h₃.1, ?_⟩
    rw [stalkSupport_eq_union_of_shortExact hs]
    exact fun h ↦ h.elim h₁.2 h₃.2

end AlgebraicGeometry.Scheme.Modules
