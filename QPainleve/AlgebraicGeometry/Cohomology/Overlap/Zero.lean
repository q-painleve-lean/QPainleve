/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Restriction
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
import TauCeti.LinearAlgebra.Exact

/-! # Global sections from principal parts on a two-open cover -/

public noncomputable section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W P Q : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V))
    {f : W →ₗ[R] P} {g : W →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

include hUV hf hg in
/-- Overlap values with both principal parts zero are precisely those
that extend globally. No uniqueness of extension is required. -/
theorem exact_cohomologyZeroRestriction_prod :
    Exact (cohomologyZeroRestriction e) (f.prod g) := by
  intro w
  rw [← mem_ker, ker_prod, Submodule.mem_inf, mem_ker, mem_ker, hf, hg]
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

end TauCeti.AlgebraicGeometry
