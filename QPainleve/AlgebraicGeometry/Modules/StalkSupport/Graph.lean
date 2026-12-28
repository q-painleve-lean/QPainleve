/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.ContinuousSection
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Singleton
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-! # Families with geometric point sheaves as fibres

If each geometric fibre is a line on a section, the proper scheme-theoretic
support is finite and a universal homeomorphism over the base. On an actual
graph, the comparison loci are the inverse images under that section.
-/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X S Y T : Scheme.{u}} {M : X.Modules} {f : X ⟶ S}

/-- On a graph the containment locus is exactly the inverse image of
the open along the section. -/
theorem supportInside_eq_of_iso_pushforward_line [IsSeparated f] (σ : SplitEpi f)
    (L : InvertibleSheaf S) (e : M ≅ (pushforward σ.section_).obj L.obj) (U : X.Opens) :
    M.supportInside f U = σ.section_ ⁻¹' (U : Set X) := by
  have := σ.section_.isClosedImmersion_of_comp_eq_id σ.id
  have hs (s : S) : f (σ.section_ s) = s := by rw [← Hom.comp_apply, σ.id]; rfl
  ext s
  rw [mem_supportInside, stalkSupport_eq_range σ.section_ L e, Set.mem_preimage]
  refine ⟨fun h ↦ h ⟨hs s, s, rfl⟩, ?_⟩
  rintro h _ ⟨ht, t, rfl⟩
  have : t = s := (hs t).symm.trans ht
  exact this.symm ▸ h

variable (M f) [M.IsQuasicoherent] [M.IsFiniteType]

/-- On any base change where the family has been identified with a graph
line, factoring the test map through the comparison locus is equivalent
to factoring the graph through the chosen open. -/
theorem range_subset_supportInside_iff_graph {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) [IsSeparated q] (σ : SplitEpi q)
    (L : InvertibleSheaf T) (e : (pullback p).obj M ≅ (pushforward σ.section_).obj L.obj)
    (U : X.Opens) :
    Set.range g ⊆ M.supportInside f U ↔ Set.range (σ.section_ ≫ p) ⊆ U := by
  have := σ.section_.isClosedImmersion_of_comp_eq_id σ.id
  rw [M.range_subset_supportInside_iff f H, stalkSupport_eq_range σ.section_ L e,
    Set.range_subset_iff, Set.range_subset_iff]
  rfl

/-- A graph presentation after base change computes the original
continuous section at every point of the test scheme. -/
theorem supportPoint_eq_of_iso_pushforward_line {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) [IsSeparated q] (σ : SplitEpi q)
    (L : InvertibleSheaf T) (e : (pullback p).obj M ≅ (pushforward σ.section_).obj L.obj)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsUniversalHomeomorphism ((M.annihilator hM).subschemeι ≫ f)] (t : T) :
    M.supportPoint f hM (g t) = p (σ.section_ t) := by
  have := σ.section_.isClosedImmersion_of_comp_eq_id σ.id
  rw [supportPoint_eq_iff, ← Hom.comp_apply, H.w, Hom.comp_apply, ← Hom.comp_apply σ.section_ q,
    σ.id]
  refine ⟨rfl, ?_⟩
  have h := stalkSupport_eq_range σ.section_ L e
  rw [stalkSupport_pullback] at h
  change σ.section_ t ∈ p ⁻¹' M.stalkSupport
  rw [h]
  exact ⟨t, rfl⟩

/-- Geometric graph lines give a finite universal homeomorphism on the
scheme-theoretic support, even over a nonreduced base. This does not
assert that the support is already isomorphic to the base. -/
theorem finite_support_of_geometric_graph_lines
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsProper ((M.annihilator hM).subschemeι ≫ f)]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ∃ (σ : SplitEpi (Limits.pullback.snd f g)) (L : InvertibleSheaf (Spec (.of K))),
        Nonempty ((pullback (Limits.pullback.fst f g)).obj M ≅
          (pushforward σ.section_).obj L.obj)) :
    IsFinite ((M.annihilator hM).subschemeι ≫ f) ∧
      IsUniversalHomeomorphism ((M.annihilator hM).subschemeι ≫ f) := by
  rw [M.isFinite_annihilator_comp_iff_geometric f hM,
    M.isUniversalHomeomorphism_iff_singleton_stalkSupport f _
      (M.range_subschemeι_annihilator hM)]
  suffices hs : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ∃ x, ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport = {x} by
    refine ⟨fun K _ _ g ↦ ?_, hs⟩
    obtain ⟨x, hx⟩ := hs K g
    rw [hx]
    exact Set.finite_singleton x
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  rw [stalkSupport_eq_range σ.section_ L e, Set.exists_eq_singleton_iff_nonempty_subsingleton]
  exact ⟨Set.range_nonempty _, Set.subsingleton_range _⟩

end AlgebraicGeometry.Scheme.Modules
