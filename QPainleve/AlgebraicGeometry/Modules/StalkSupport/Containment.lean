/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-! # The locus where a family is supported inside an open -/

public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S T Z : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- The locus where the entire fibre support lies in a given open. -/
def supportInside (U : X.Opens) : Set S :=
  {s | f ⁻¹' {s} ∩ M.stalkSupport ⊆ U}

@[simp] theorem mem_supportInside {U : X.Opens} {s : S} :
    s ∈ M.supportInside f U ↔ f ⁻¹' {s} ∩ M.stalkSupport ⊆ U := Iff.rfl

/-- A base set lies in the locus exactly when the support over it lies in the open. -/
theorem subset_supportInside_iff (U : X.Opens) (V : Set S) :
    V ⊆ M.supportInside f U ↔ f ⁻¹' V ∩ M.stalkSupport ⊆ U := by
  refine ⟨fun h x hx ↦ h hx.1 ⟨rfl, hx.2⟩, fun h s hs x hx ↦ h ⟨?_, hx.2⟩⟩
  change f x ∈ V
  rwa [show f x = s from hx.1]

/-- The locus consists of points whose full inverse image on the support model
lies over the prescribed open. -/
theorem supportInside_eq (i : Z ⟶ X) (U : X.Opens)
    (h : Set.range i \ U = M.stalkSupport \ U) :
    M.supportInside f U = Set.kernImage (i ≫ f) (i ⁻¹ᵁ U) := by
  ext s
  rw [mem_supportInside]
  refine ⟨fun hs z hz ↦ ?_, fun hs x hx ↦ ?_⟩
  · by_contra hn
    have hz' : i z ∈ M.stalkSupport \ U := h ▸
      (show i z ∈ Set.range i \ U from ⟨Set.mem_range_self z, hn⟩)
    exact hn (hs ⟨hz, hz'.1⟩)
  · by_contra hn
    obtain ⟨⟨z, rfl⟩, -⟩ := h.symm.subset (show x ∈ M.stalkSupport \ U from ⟨hx.2, hn⟩)
    exact hn (hs hx.1)

/-- A support model closed over the base makes the containment locus open. -/
theorem isOpen_supportInside (i : Z ⟶ X) (U : X.Opens)
    (h : Set.range i \ U = M.stalkSupport \ U) (hi : IsClosedMap (i ≫ f)) :
    IsOpen (M.supportInside f U) := by
  rw [M.supportInside_eq f i U h]
  exact isClosedMap_iff_kernImage.mp hi (i ⁻¹ᵁ U).isOpen

variable [M.IsQuasicoherent] [M.IsFiniteType]

/-- A test family lands in this locus precisely when its pulled back
support lies inside the pulled back open. -/
theorem range_subset_supportInside_iff {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (U : X.Opens) :
    Set.range g ⊆ M.supportInside f U ↔ ((pullback p).obj M).stalkSupport ⊆ p ⁻¹ᵁ U := by
  rw [subset_supportInside_iff, Hom.coe_preimage, ← Set.image_subset_iff,
    image_stalkSupport_of_isPullback M f H]

/-- The containment loci commute with arbitrary change of base. -/
theorem supportInside_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (U : X.Opens) :
    ((pullback p).obj M).supportInside q (p ⁻¹ᵁ U) = g ⁻¹' M.supportInside f U := by
  ext t
  rw [Set.mem_preimage, mem_supportInside, mem_supportInside, Hom.coe_preimage,
    ← Set.image_subset_iff, stalkSupport_pullback, Set.inter_comm,
    Set.image_preimage_inter, Scheme.image_preimage_eq_of_isPullback H.flip,
    Set.image_singleton, Set.inter_comm]

/-- The comparison locus represents factorization of the scheme-theoretic
support of the test family through the prescribed open. This also applies
when the annihilator subscheme acquires new equations. -/
theorem range_subset_supportInside_iff_lift {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (U : X.Opens) :
    let hN := fun V : Y.affineOpens ↦
      ((pullback p).obj M).finite_sections_of_isAffineOpen _ V.property
    Set.range g ⊆ M.supportInside f U ↔
      ∃! l : (((pullback p).obj M).annihilator hN).subscheme ⟶ U.toScheme,
        l ≫ U.ι = (((pullback p).obj M).annihilator hN).subschemeι ≫ p := by
  intro hN
  let i := (((pullback p).obj M).annihilator hN).subschemeι
  have hr : Set.range (i ≫ p) = p '' ((pullback p).obj M).stalkSupport := by
    rw [← range_subschemeι_annihilator _ hN, Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [range_subset_supportInside_iff M f H, Hom.coe_preimage, ← Set.image_subset_iff, ← hr,
    ← U.range_ι]
  constructor
  · intro h
    exact ⟨IsOpenImmersion.lift U.ι (i ≫ p) h, IsOpenImmersion.lift_fac _ _ h,
      IsOpenImmersion.lift_uniq _ _ h⟩
  · rintro ⟨l, hl, -⟩
    change l ≫ U.ι = i ≫ p at hl
    rw [← hl, Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _

end AlgebraicGeometry.Scheme.Modules
