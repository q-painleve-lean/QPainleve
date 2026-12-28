/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Containment
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-! # The continuous section carried by a family with singleton fibre support

This section lives on underlying spaces. Recovering a section of schemes
also requires the module structure on the infinitesimal neighbourhood.
-/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X S Y T : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (f : X ⟶ S)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsUniversalHomeomorphism ((M.annihilator hM).subschemeι ≫ f)]

local notation "ι" => IdealSheafData.subschemeι (annihilator M hM)
local notation "e" => IsUniversalHomeomorphism.homeomorph (ι ≫ f)

/-- The continuous section defined by the scheme-theoretic support. -/
def supportPoint : C(S, X) :=
  ⟨fun s ↦ ι ((e).symm s), (ι).continuous.comp (e).symm.continuous⟩

theorem supportPoint_apply (s : S) :
    M.supportPoint f hM s = ι ((e).symm s) := by rfl

@[simp] theorem apply_supportPoint (s : S) : f (M.supportPoint f hM s) = s := by
  simpa only [supportPoint_apply, IsUniversalHomeomorphism.homeomorph_apply, Hom.comp_apply] using
    (e).apply_symm_apply s

theorem supportPoint_mem (s : S) : M.supportPoint f hM s ∈ M.stalkSupport := by
  rw [← M.range_subschemeι_annihilator hM]
  exact ⟨(e).symm s, rfl⟩

/-- The stalk at the distinguished point of a fibre is nonzero. -/
@[simp] theorem nontrivial_stalk_supportPoint (s : S) :
    Nontrivial (M.presheaf.stalk (M.supportPoint f hM s)) :=
  mem_stalkSupport.mp (M.supportPoint_mem f hM s)

/-- The support point is the unique point of the support over the given
base point. -/
theorem supportPoint_eq_iff (s : S) (x : X) :
    M.supportPoint f hM s = x ↔ f x = s ∧ x ∈ M.stalkSupport := by
  constructor
  · rintro rfl
    exact ⟨M.apply_supportPoint f hM s, M.supportPoint_mem f hM s⟩
  rintro ⟨rfl, hx⟩
  rw [← M.range_subschemeι_annihilator hM] at hx
  obtain ⟨z, rfl⟩ := hx
  simpa only [supportPoint_apply, IsUniversalHomeomorphism.homeomorph_apply, Hom.comp_apply] using
    congrArg (⇑(ι)) ((e).symm_apply_apply z)

/-- The comparison locus attached to an open is its inverse image along
the continuous section. -/
theorem supportInside_eq_preimage (U : X.Opens) :
    M.supportInside f U = M.supportPoint f hM ⁻¹' (U : Set X) := by
  ext s
  rw [mem_supportInside, Set.mem_preimage]
  exact ⟨fun h ↦ h ((M.supportPoint_eq_iff f hM s _).mp rfl),
    fun h x hx ↦ ((M.supportPoint_eq_iff f hM s x).mpr hx) ▸ h⟩

include hM in
/-- A cover of the support by opens gives a cover of the base by the
corresponding comparison loci. -/
theorem iUnion_supportInside_eq_univ {I : Type*} (U : I → X.Opens)
    (h : M.stalkSupport ⊆ ⋃ i, (U i : Set X)) :
    (⋃ i, M.supportInside f (U i)) = Set.univ := by
  simp_rw [M.supportInside_eq_preimage f hM]
  rw [← Set.preimage_iUnion]
  exact Set.eq_univ_of_forall fun s ↦ h (M.supportPoint_mem f hM s)

include hM in
/-- After shrinking to an affine neighbourhood on the base, the entire
support lies in an affine open inside the prescribed neighbourhood. -/
theorem exists_affine_supportInside {s : S} {U : X.Opens}
    (hs : s ∈ M.supportInside f U) :
    ∃ (V : X.affineOpens) (W : S.affineOpens), V.val ≤ U ∧ s ∈ W.val ∧
      (W.val : Set S) ⊆ M.supportInside f V.val := by
  rw [M.supportInside_eq_preimage f hM, Set.mem_preimage] at hs
  obtain ⟨V, hV, hsV, hVU⟩ := exists_isAffineOpen_mem_and_subset hs
  let B : S.Opens := ⟨M.supportInside f V, M.isOpen_supportInside f _
    (M.range_subschemeι_annihilator hM) V⟩
  have hsB : s ∈ B := by
    change s ∈ M.supportInside f V
    rw [M.supportInside_eq_preimage f hM]
    exact hsV
  obtain ⟨W, hW, hsW, hWB⟩ := exists_isAffineOpen_mem_and_subset hsB
  exact ⟨⟨V, hV⟩, ⟨W, hW⟩, hVU, hsW, hWB⟩

/-- Each point of the pulled support projects to the distinguished support
point over its image in the original base. -/
theorem supportPoint_eq_of_pullback_mem {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (y : Y)
    (hy : y ∈ ((pullback p).obj M).stalkSupport) :
    M.supportPoint f hM (g (q y)) = p y := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [supportPoint_eq_iff, ← Hom.comp_apply, H.w, Hom.comp_apply]
  rw [stalkSupport_pullback] at hy
  exact ⟨rfl, hy⟩

/-- The continuous section is compatible with every change of base, even
when the annihilator subscheme itself changes under pullback. -/
theorem supportPoint_of_isPullback [M.IsFiniteType] {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g)
    (hN : ∀ U : Y.affineOpens, Module.Finite Γ(Y, U.val) Γ((pullback p).obj M, U.val))
    (t : T) :
    letI := M.isUniversalHomeomorphism_support_of_isPullback f H _
      (M.range_subschemeι_annihilator hM) _ (range_subschemeι_annihilator _ hN)
    M.supportPoint f hM (g t) = p (((pullback p).obj M).supportPoint q hN t) := by
  have := M.isUniversalHomeomorphism_support_of_isPullback f H _
    (M.range_subschemeι_annihilator hM) _ (range_subschemeι_annihilator _ hN)
  simpa only [apply_supportPoint] using
    M.supportPoint_eq_of_pullback_mem f hM H _ (((pullback p).obj M).supportPoint_mem q hN t)

end AlgebraicGeometry.Scheme.Modules
