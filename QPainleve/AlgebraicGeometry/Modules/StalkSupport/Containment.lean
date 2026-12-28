/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen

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

/-- Compute the locus on any universally closed model of the support. -/
theorem supportInside_eq (i : Z ⟶ X) [UniversallyClosed (i ≫ f)]
    (h : Set.range i = M.stalkSupport) (U : X.Opens) :
    M.supportInside f U = (i ≫ f).fiberSubsetOpen (i ⁻¹ᵁ U) := by
  ext s
  rw [mem_supportInside, ← h, ← Set.image_preimage_eq_inter_range, Set.image_subset_iff]
  rw [SetLike.mem_coe, Hom.mem_fiberSubsetOpen]
  exact ⟨fun h z hz ↦ h hz, fun h z hz ↦ h z hz⟩

/-- Shrinking the base to keep the support in an open only requires that
the support be universally closed over the base. -/
theorem isOpen_supportInside [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [UniversallyClosed ((M.annihilator hM).subschemeι ≫ f)] (U : X.Opens) :
    IsOpen (M.supportInside f U) := by
  rw [M.supportInside_eq f _ (M.range_subschemeι_annihilator hM)]
  exact TopologicalSpace.Opens.isOpen _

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
    {g : T ⟶ S} (H : IsPullback p q f g) (U : X.Opens)
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V.val) Γ((pullback p).obj M, V.val)) :
    Set.range g ⊆ M.supportInside f U ↔
      ∃! l : (((pullback p).obj M).annihilator hN).subscheme ⟶ U.toScheme,
        l ≫ U.ι = (((pullback p).obj M).annihilator hN).subschemeι ≫ p := by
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
