/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import QPainleve.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Nonvanishing covers from bases of sections

A basis of global sections of a globally generated line bundle gives a nonvanishing cover.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme.Modules

/-- The nonvanishing loci of a basis of sections of a globally generated line bundle
cover the scheme. -/
theorem IsGloballyGenerated.iSup_nonvanishingLocus_basis_eq_top
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated)
    {ι : Type*} (b : Module.Basis ι k Γ(L.obj, ⊤)) :
    (⨆ i, L.obj.nonvanishingLocus (b i)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  apply Opens.mem_iSup.mpr
  by_contra! hx
  let g := X.fromSpecResidueField x
  let M := (InvertibleSheaf.pullback g).obj L
  let η := genericPoint (Spec (X.residueField x))
  let p := g.pullbackSectionsLE L.obj ⊤ ⊤ (Scheme.Hom.preimage_top g).ge
  have hmem (s : Γ(L.obj, ⊤)) : η ∈ M.obj.nonvanishingLocus (p s) ↔
      x ∈ L.obj.nonvanishingLocus s := by
    -- The pullback sheaf is the underlying sheaf of the pulled-back line bundle.
    change η ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus (p s) ↔ _
    dsimp only [p]
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, Scheme.Hom.mem_preimage,
      Scheme.fromSpecResidueField_apply]
  have hzero (i : ι) : p (b i) = 0 := by
    by_contra hi
    exact hx i ((hmem _).mp ((M.genericPoint_mem_nonvanishingLocus_iff _).mpr hi))
  obtain ⟨s, hs⟩ := isGloballyGenerated_iff.mp hL x
  have hne := (M.genericPoint_mem_nonvanishingLocus_iff _).mp ((hmem s).mpr hs)
  apply hne
  rw [← b.linearCombination_repr s, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [base_smul_globalSections, map_smulₛₗ, hzero, smul_zero]
    rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
