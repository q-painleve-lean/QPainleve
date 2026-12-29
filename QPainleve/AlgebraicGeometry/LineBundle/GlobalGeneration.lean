/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import QPainleve.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Global generation and nonvanishing sections

A basis of global sections of a globally generated line bundle gives a nonvanishing cover.
Global sections also detect maps from closed pushforwards and lift nonvanishing at image points.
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

open _root_.AlgebraicGeometry.Scheme.Modules

/-- A map out of the closed pushforward of a globally generated line bundle
vanishes if it kills all global sections. -/
theorem IsGloballyGenerated.eq_zero_of_pushforward_top {X Y : Scheme.{u}}
    {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated) (i : Y ⟶ X) [IsClosedImmersion i]
    {N : Y.Modules}
    (f : (pushforward i).obj M.obj ⟶ (pushforward i).obj N)
    (hf : ∀ s, f.app ⊤ s = 0) : f = 0 := by
  let g := (pushforward i).preimage f
  have hg : (pushforward i).map g = f := (pushforward i).map_preimage f
  rw [← hg] at hf ⊢
  have he : g = 0 := by
    apply hM.hom_ext
    intro s
    rw [Scheme.Modules.Hom.zero_app]
    simp only [pushforward_map_app, Scheme.Hom.preimage_top] at hf
    exact hf s
  rw [he, Functor.map_zero]

/-- Surjectivity onto sections of a globally generated line bundle supplies
a nonvanishing section at every point of the image. -/
theorem IsGloballyGenerated.exists_nonvanishing_of_surjective_app {X Y : Scheme.{u}}
    {N : InvertibleSheaf Y} (hN : N.IsGloballyGenerated) (i : Y ⟶ X) {M : InvertibleSheaf X}
    (φ : M.obj ⟶ (pushforward i).obj N.obj) (hφ : Function.Surjective (φ.app ⊤)) (y : Y) :
    ∃ s : Γ(M.obj, ⊤), i y ∈ M.obj.nonvanishingLocus s := by
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hN y
  obtain ⟨s, hs⟩ := hφ t
  refine ⟨s, ?_⟩
  let ψ := ((pullbackPushforwardAdjunction i).homEquiv M.obj N.obj).symm φ
  have he : ψ.app ⊤ (i.pullbackSectionsLE M.obj ⊤ ⊤ le_top s) = t := by
    have hu := pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE i φ ⊤ ⊤ le_top s
    rw [hs] at hu
    simpa [ψ] using! hu
  change y ∈ i ⁻¹ᵁ M.obj.nonvanishingLocus s
  rw [← i.nonvanishingLocus_pullbackSectionsLE_top,
    mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (show y ∈ (⊤ : Y.Opens) from True.intro)]
  rw [← he, mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _
    (show y ∈ (⊤ : Y.Opens) from True.intro), ← Scheme.Hom.pullbackSectionsLE_naturality] at ht
  exact fun hz ↦ ht (by rw [hz, map_zero])

end TauCeti.AlgebraicGeometry.InvertibleSheaf
