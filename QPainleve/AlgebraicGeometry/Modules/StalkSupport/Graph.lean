/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.ContinuousSection
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # Families with geometric point sheaves as fibres

On a graph the comparison loci are the inverse images under the given
section, and the support point is its value.
-/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X S Y T : Scheme.{u}} {M : X.Modules} {f : X ⟶ S}

/-- On a graph the containment locus is exactly the inverse image of
the open along the section. -/
theorem supportInside_eq_of_stalkSupport_eq_range (σ : SplitEpi f)
    (hσ : M.stalkSupport = Set.range σ.section_) (U : X.Opens) :
    M.supportInside f U = σ.section_ ⁻¹' (U : Set X) := by
  have hs (s : S) : f (σ.section_ s) = s := by rw [← Hom.comp_apply, σ.id]; rfl
  ext s
  rw [mem_supportInside, hσ, Set.mem_preimage]
  refine ⟨fun h ↦ h ⟨hs s, s, rfl⟩, ?_⟩
  rintro h _ ⟨ht, t, rfl⟩
  have : t = s := (hs t).symm.trans ht
  exact this.symm ▸ h

variable (M f) [M.IsQuasicoherent]

/-- If the pulled support is the image of a section, its comparison
locus tests whether the section lands in the prescribed open. -/
theorem range_subset_supportInside_iff_graph [M.IsFiniteType] {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (σ : SplitEpi q)
    (hσ : ((pullback p).obj M).stalkSupport = Set.range σ.section_) (U : X.Opens) :
    Set.range g ⊆ M.supportInside f U ↔ Set.range (σ.section_ ≫ p) ⊆ U := by
  rw [M.range_subset_supportInside_iff f H, hσ,
    Set.range_subset_iff, Set.range_subset_iff]
  rfl

/-- To compute the support point at a test point it suffices that the
section meet the support there. -/
theorem supportPoint_eq_of_section_mem {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (σ : SplitEpi q)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsUniversalHomeomorphism ((M.annihilator hM).subschemeι ≫ f)] (t : T)
    (ht : σ.section_ t ∈ ((pullback p).obj M).stalkSupport) :
    M.supportPoint f hM (g t) = p (σ.section_ t) := by
  have hp := M.supportPoint_eq_of_pullback_mem f hM H _ ht
  rw [← Hom.comp_apply σ.section_ q, σ.id] at hp
  exact hp

end AlgebraicGeometry.Scheme.Modules
