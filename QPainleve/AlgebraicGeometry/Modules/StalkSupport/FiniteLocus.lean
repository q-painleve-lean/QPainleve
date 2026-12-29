/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Finite.Locus
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Proper
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # The finite support locus of a family of modules

Finiteness on the base is detected on the underlying support. A proper
closed subscheme with this underlying set suffices, even if the ambient
scheme is not proper. Its pullback still has the right underlying set.
-/

public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S T Z : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- Points of the base with finite support in their fibre. -/
def finiteSupportLocus : Set S := {s | (f ⁻¹' {s} ∩ M.stalkSupport).Finite}

@[simp] theorem mem_finiteSupportLocus {s : S} :
    s ∈ M.finiteSupportLocus f ↔ (f ⁻¹' {s} ∩ M.stalkSupport).Finite := Iff.rfl

/-- A proper parametrization injective on points computes this locus. -/
theorem finiteSupportLocus_eq (i : Z ⟶ X) [IsProper (i ≫ f)]
    (hi : Function.Injective i) (h : Set.range i = M.stalkSupport) :
    M.finiteSupportLocus f = (i ≫ f).finiteLocus := by
  ext s
  rw [mem_finiteSupportLocus, SetLike.mem_coe, Hom.mem_finiteLocus, ← h,
    ← Set.image_preimage_eq_inter_range]
  exact Set.finite_image_iff hi.injOn

/-- The finite support locus is open whenever a proper model of the support
is injective on points. -/
theorem isOpen_finiteSupportLocus (i : Z ⟶ X) [IsProper (i ≫ f)]
    (hi : Function.Injective i) (h : Set.range i = M.stalkSupport) :
    IsOpen (M.finiteSupportLocus f) := by
  rw [M.finiteSupportLocus_eq f i hi h]
  exact TopologicalSpace.Opens.isOpen _

variable [M.IsQuasicoherent] [M.IsFiniteType]

/-- Pullback of the finite support locus. We need properness only on a
universally injective model of the underlying support. -/
theorem finiteSupportLocus_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (i : Z ⟶ X) [UniversallyInjective i]
    [IsProper (i ≫ f)] (h : Set.range i = M.stalkSupport) :
    ((pullback p).obj M).finiteSupportLocus q = g ⁻¹' M.finiteSupportLocus f := by
  let j := Limits.pullback.snd i p
  have H' := IsPullback.of_hasPullback i p
  have hsq := H'.paste_vert H
  have : IsProper (j ≫ q) := MorphismProperty.of_isPullback (P := @IsProper) hsq inferInstance
  have hj : Set.range j = ((pullback p).obj M).stalkSupport := by
    rw [stalkSupport_pullback, ← h]
    exact Scheme.Pullback.range_snd_of_isPullback H'
  have hinj : Function.Injective j := UniversallyInjective.universally_injective _ _ _ H'.flip
  rw [finiteSupportLocus_eq _ q j hinj hj,
    M.finiteSupportLocus_eq f i i.injective h,
    Hom.finiteLocus_of_isPullback _ hsq]
  rfl

variable (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))

omit [M.IsFiniteType] in
/-- Finiteness of the scheme-theoretic support, including nilpotents. -/
theorem isFinite_annihilator_comp_iff [IsProper ((M.annihilator hM).subschemeι ≫ f)] :
    IsFinite ((M.annihilator hM).subschemeι ≫ f) ↔ M.finiteSupportLocus f = Set.univ := by
  rw [M.finiteSupportLocus_eq f _ (M.annihilator hM).subschemeι.injective
    (M.range_subschemeι_annihilator hM), ← Hom.finiteLocus_eq_top_iff]
  exact SetLike.coe_injective.eq_iff.symm

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)

include H in
/-- The finite support locus represents finiteness of the recomputed
support over the test scheme. Only the original support must be proper. -/
theorem range_subset_finiteSupportLocus_iff_isFinite
    [IsProper ((M.annihilator finM).subschemeι ≫ f)] :
    Set.range g ⊆ M.finiteSupportLocus f ↔ IsFinite ((((pullback p).obj M).annihilator
      (fun V ↦ finite_sections_of_isAffineOpen _ V.val V.property)).subschemeι ≫ q) := by
  have := M.isProper_support_of_isPullback f H
  rw [isFinite_annihilator_comp_iff,
    M.finiteSupportLocus_of_isPullback f H _ (M.range_subschemeι_annihilator finM)]
  exact Set.preimage_eq_univ_iff.symm

end AlgebraicGeometry.Scheme.Modules
