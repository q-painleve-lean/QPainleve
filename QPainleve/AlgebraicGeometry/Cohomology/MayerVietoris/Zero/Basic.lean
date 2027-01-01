/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Restriction
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Pi

/-! # Global sections from principal parts on a two-open cover -/

public noncomputable section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W P Q : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V))
    {f : W →ₗ[R] P} {g : W →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

include hUV in
/-- The overlap values extending from both sides of a two-open cover are exactly
the restrictions of global sections. -/
theorem mem_range_cohomologyZeroRestriction_iff (w : W) :
    w ∈ range (cohomologyZeroRestriction e) ↔
      e w ∈ range (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))) ∧
      e w ∈ range (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))) := by
  symm
  constructor
  · rintro ⟨⟨s, hs⟩, t, ht⟩
    obtain ⟨x, hx⟩ :=
      (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV
        (s, t)).mp (by
          rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
          rw [sectionsRestrictionLinear_apply] at hs ht
          exact sub_eq_zero.mpr (hs.trans ht.symm))
    refine ⟨x, ?_⟩
    have hu : M.presheaf.map U.leTop.op (cohomologyZeroEquiv M x) = s :=
      by simpa using congrArg Prod.fst hx
    rw [cohomologyZeroRestriction_apply, LinearEquiv.symm_apply_eq, ← hs, ← hu,
      sectionsRestrictionLinear_apply, ← M.presheaf.map_comp_apply]
    rfl
  · rintro ⟨x, rfl⟩
    rw [cohomologyZeroRestriction_apply, LinearEquiv.apply_symm_apply]
    refine ⟨⟨M.presheaf.map U.leTop.op (cohomologyZeroEquiv M x), ?_⟩,
      ⟨M.presheaf.map V.leTop.op (cohomologyZeroEquiv M x), ?_⟩⟩ <;>
      rw [sectionsRestrictionLinear_apply, ← M.presheaf.map_comp_apply] <;> rfl

include hUV hf hg in
/-- Overlap values with both principal parts zero are precisely those
that extend globally. No uniqueness of extension is required. -/
theorem exact_cohomologyZeroRestriction_prod :
    Exact (cohomologyZeroRestriction e) (f.prod g) := by
  intro w
  rw [← mem_ker, ker_prod, Submodule.mem_inf, mem_ker, mem_ker, hf, hg]
  exact (mem_range_cohomologyZeroRestriction_iff hUV e w).symm

variable (hi : Function.Injective (M.presheaf.map (U ⊓ V).leTop.op))

/-- If the overlap detects global sections, the two vanishing conditions
on it recover degree-zero cohomology. The two maps need not be onto. -/
def cohomologyZeroEquivKerProd : Cohomology M 0 ≃ₗ[R] ker (f.prod g) :=
  (exact_cohomologyZeroRestriction_prod hUV e hf hg).linearEquivOfInjective
    ((cohomologyZeroRestriction_injective_iff e).mpr hi)

@[simp] theorem cohomologyZeroEquivKerProd_apply (x : Cohomology M 0) :
    (cohomologyZeroEquivKerProd hUV e hf hg hi x).val =
      e.symm (M.presheaf.map (U ⊓ V).leTop.op (cohomologyZeroEquiv M x)) := by
  rw [cohomologyZeroEquivKerProd, Function.Exact.coe_linearEquivOfInjective_apply,
    cohomologyZeroRestriction_apply]

@[simp] theorem cohomologyZeroEquivKerProd_symm_apply (w : ker (f.prod g)) :
    M.presheaf.map (U ⊓ V).leTop.op
        (cohomologyZeroEquiv M ((cohomologyZeroEquivKerProd hUV e hf hg hi).symm w)) =
      e w.val := by
  rw [← e.symm_apply_eq, ← cohomologyZeroEquivKerProd_apply hUV e hf hg hi,
    LinearEquiv.apply_symm_apply]

end

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {ι W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) (a : ∀ i, W →ₗ[R] P i) (p : ι → Prop)
    (hu : ∀ w, (∀ i, p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

local notation "D" => LinearMap.pi a
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

include hUV hu hv in
/-- Global extensions are exactly the overlap values whose principal parts
all vanish. The overlap need not detect equality of global sections. -/
theorem exact_cohomologyZeroRestriction_pi :
    Function.Exact (cohomologyZeroRestriction e) (D) := by
  classical
  have he := exact_cohomologyZeroRestriction_prod (f := F) (g := G) hUV e
    (fun w ↦ by rw [← hu]; simp [funext_iff]) (fun w ↦ by rw [← hv]; simp [funext_iff])
  intro w
  rw [← he w, ← (LinearEquiv.piEquivPiSubtypeProd R p P).map_eq_zero_iff,
    LinearEquiv.piEquivPiSubtypeProd_apply]
  rfl

variable (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))

/-- The diagonal kernel recovers degree-zero cohomology as soon as the
overlap detects global sections. -/
def cohomologyZeroEquivKerPi : Cohomology M 0 ≃ₗ[R] ker D :=
  (exact_cohomologyZeroRestriction_pi hUV e a p hu hv).linearEquivOfInjective
    ((cohomologyZeroRestriction_injective_iff e).mpr hi)

local notation "E₀" => cohomologyZeroEquivKerPi hUV e a p hu hv hi

@[simp] theorem cohomologyZeroEquivKerPi_apply (x : Cohomology M 0) :
    ((E₀) x).val = e.symm (M.presheaf.map (U ⊓ V).leTop.op (cohomologyZeroEquiv M x)) := by
  rw [cohomologyZeroEquivKerPi, Function.Exact.coe_linearEquivOfInjective_apply,
    cohomologyZeroRestriction_apply]

@[simp] theorem cohomologyZeroEquivKerPi_symm_apply (w : ker D) :
    M.presheaf.map (U ⊓ V).leTop.op (cohomologyZeroEquiv M ((E₀).symm w)) = e w.val := by
  rw [← e.symm_apply_eq, ← cohomologyZeroEquivKerPi_apply hUV e a p hu hv hi,
    LinearEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry
