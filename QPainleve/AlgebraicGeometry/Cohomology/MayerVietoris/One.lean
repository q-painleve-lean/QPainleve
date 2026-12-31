/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import QPainleve.LinearAlgebra.Quotient.Prod.Exact

/-! # First cohomology from two principal parts maps on the overlap -/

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

include hUV hf hg in
/-- In coordinates on the overlap, the boundary kills exactly the
sum of the kernels of the two principal parts maps. -/
theorem mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup (w : W) :
    mayerVietorisBoundaryLinear M U V hUV (e w) = 0 ↔ w ∈ ker f ⊔ ker g := by
  rw [← mem_ker, ker_mayerVietorisBoundaryLinear, range_mayerVietorisSectionsDifferenceLinear,
    Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    refine ⟨e.symm x, (hf _).mpr (by simpa using hx), e.symm y, (hg _).mpr (by simpa using hy), ?_⟩
    rw [← map_add, he, LinearEquiv.symm_apply_apply]
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨e x, (hf _).mp hx, e y, (hg _).mp hy, (map_add e x y).symm⟩

variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

/-- The boundary identifies the quotient by the two extension conditions
with first cohomology, even when individual principal parts do not lift. -/
def quotientSupKerEquivCohomologyOne :
    (W ⧸ (ker f ⊔ ker g)) ≃ₗ[R] Cohomology M 1 :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  haveI := isScalarTower_sections R M (U ⊓ V)
  haveI := isScalarTower_cohomology R X M 1
  let δ := (mayerVietorisBoundaryLinear M U V hUV).restrictScalars R ∘ₗ e.toLinearMap
  have h : ker δ = ker f ⊔ ker g := Submodule.ext fun w ↦
    mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup hUV e hf hg w
  (Submodule.quotEquivOfEq _ _ h.symm).trans (δ.quotKerEquivOfSurjective (hδ.comp e.surjective))

@[simp] theorem quotientSupKerEquivCohomologyOne_mk (w : W) :
    quotientSupKerEquivCohomologyOne hUV e hf hg hδ (Submodule.Quotient.mk w) =
      mayerVietorisBoundaryLinear M U V hUV (e w) := by
  rfl

@[simp] theorem quotientSupKerEquivCohomologyOne_symm_boundary (s : Γ(M, U ⊓ V)) :
    (quotientSupKerEquivCohomologyOne hUV e hf hg hδ).symm
      (mayerVietorisBoundaryLinear M U V hUV s) = Submodule.Quotient.mk (e.symm s) := by
  rw [LinearEquiv.symm_apply_eq, quotientSupKerEquivCohomologyOne_mk, LinearEquiv.apply_symm_apply]

/-- First cohomology maps to the simultaneous cokernel by taking the
principal parts on the second open of a representative on the overlap. -/
def cohomologyOneToCokernelProd :
    Cohomology M 1 →ₗ[R] ((P × Q) ⧸ range (f.prod g)) :=
  (ker (cokernelProdToProd f g)).subtype ∘ₗ
    ((quotientSupKerEquivCohomologyOne hUV e hf hg hδ).symm ≪≫ₗ
      quotientSupKerEquivKerCokernelProdToProd f g).toLinearMap

local notation "j" => cohomologyOneToCokernelProd hUV e hf hg hδ

@[simp] theorem cohomologyOneToCokernelProd_boundary (s : Γ(M, U ⊓ V)) :
    (j) (mayerVietorisBoundaryLinear M U V hUV s) = toCokernelProd f g (e.symm s) := by
  rw [cohomologyOneToCokernelProd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, quotientSupKerEquivCohomologyOne_symm_boundary]
  exact quotientSupKerEquivKerCokernelProdToProd_mk f g (e.symm s)

/-- Detect a cohomology class from its simultaneous principal parts. -/
theorem injective_cohomologyOneToCokernelProd : Injective (j) :=
  (Submodule.injective_subtype _).comp (LinearEquiv.injective _)

/-- The cokernel of the pair is an extension of the two individual
cokernels by first cohomology. The right map is always surjective. -/
theorem exact_cohomologyOneToCokernelProd_cokernelProdToProd :
    Function.Exact (j) (cokernelProdToProd f g) :=
  LinearEquiv.precomp_exact_iff_exact.mpr (exact_subtype_ker_map _)

/-- No individual lifting hypothesis is needed to test when cohomology
accounts for the entire simultaneous obstruction. -/
theorem surjective_cohomologyOneToCokernelProd_iff :
    Surjective (j) ↔ Surjective f ∧ Surjective g := by
  rw [surjective_iff_eq_zero_of_exact
    (exact_cohomologyOneToCokernelProd_cokernelProdToProd hUV e hf hg hδ),
    ← range_eq_top, ← range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    have hs := surjective_cokernelProdToProd f g
    rw [h] at hs
    have := subsingleton_of_forall_eq 0
      ((hs.forall (p := fun y ↦ y = 0)).mpr fun _ ↦ rfl)
    exact ⟨(Prod.fst_surjective (β := Q ⧸ range g)).subsingleton,
      (Prod.snd_surjective (α := P ⧸ range f)).subsingleton⟩
  · rintro ⟨_, _⟩
    exact Subsingleton.elim _ _

variable (sf : Surjective f) (sg : Surjective g)

/-- Compute first cohomology by taking both principal parts of a
single section on the overlap. Neither restriction needs to be injective. -/
def cokernelProdEquivCohomologyOne :
    ((P × Q) ⧸ range (f.prod g)) ≃ₗ[R] Cohomology M 1 :=
  (LinearEquiv.ofBijective (j)
    ⟨injective_cohomologyOneToCokernelProd hUV e hf hg hδ,
      (surjective_cohomologyOneToCokernelProd_iff hUV e hf hg hδ).mpr ⟨sf, sg⟩⟩).symm

theorem cokernelProdEquivCohomologyOne_symm_apply (x : Cohomology M 1) :
    (cokernelProdEquivCohomologyOne hUV e hf hg hδ sf sg).symm x =
      (j) x := by
  rw [cokernelProdEquivCohomologyOne, LinearEquiv.symm_symm]
  rfl

@[simp] theorem cokernelProdEquivCohomologyOne_mk (w z : W) :
    cokernelProdEquivCohomologyOne hUV e hf hg hδ sf sg (Submodule.Quotient.mk (f w, g z)) =
      mayerVietorisBoundaryLinear M U V hUV (e (z - w)) := by
  rw [← LinearEquiv.eq_symm_apply, cokernelProdEquivCohomologyOne_symm_apply,
    cohomologyOneToCokernelProd_boundary, LinearEquiv.symm_apply_apply, toCokernelProd_sub_eq_mk]

@[simp] theorem cokernelProdEquivCohomologyOne_symm_boundary (s : Γ(M, U ⊓ V)) :
    (cokernelProdEquivCohomologyOne hUV e hf hg hδ sf sg).symm
        (mayerVietorisBoundaryLinear M U V hUV s) = Submodule.Quotient.mk (0, g (e.symm s)) := by
  rw [cokernelProdEquivCohomologyOne_symm_apply, cohomologyOneToCokernelProd_boundary,
    toCokernelProd_apply]

include hUV hf hg hδ in
/-- Simultaneous lifting is equivalent to lifting for both maps separately
and vanishing of first cohomology. -/
theorem surjective_prod_iff_cohomologyOne :
    Surjective (f.prod g) ↔ Surjective f ∧ Surjective g ∧ Subsingleton (Cohomology M 1) := by
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    obtain ⟨sf, sg⟩ := (surjective_cohomologyOneToCokernelProd_iff hUV e hf hg hδ).mp
      (fun x ↦ ⟨0, Subsingleton.elim _ x⟩)
    exact ⟨sf, sg, (injective_cohomologyOneToCokernelProd hUV e hf hg hδ).subsingleton⟩
  · rintro ⟨sf, sg, _⟩
    exact (cokernelProdEquivCohomologyOne hUV e hf hg hδ sf sg).injective.subsingleton

end

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W A B : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) {a : W →ₗ[R] A} {b : W →ₗ[R] B}
    (hu : ∀ w, a w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, b w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

variable {N : X.Modules} {W' : Type*} [AddCommGroup W'] [Module R W']
    (e' : W' ≃ₗ[R] Γ(N, U ⊓ V)) (f : M ⟶ N)
    (l : W → W') (hl : ∀ w, e' (l w) = f.app (U ⊓ V) (e w))

variable {A' B' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    {a' : W' →ₗ[R] A'} {b' : W' →ₗ[R] B'} (t : A →ₗ[R] A') (r : B →ₗ[R] B')
    (ht : ∀ w, t (a w) = a' (l w)) (hr : ∀ w, r (b w) = b' (l w))
    (hu' : ∀ w, a' w = 0 ↔ e' w ∈ range
      (sectionsRestrictionLinear N (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv' : ∀ w, b' w = 0 ↔ e' w ∈ range
      (sectionsRestrictionLinear N (homOfLE (inf_le_right : U ⊓ V ≤ V))))
variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))
variable (hδ' : Surjective (mayerVietorisBoundaryLinear N U V hUV))

include hl ht hr in
/-- Compatible maps of the two targets intertwine the degree-one comparisons. -/
theorem cohomologyOneToCokernelProd_naturality (x : Cohomology M 1) :
    (range (a.prod b)).mapQ (range (a'.prod b')) (t.prodMap r)
      (by rintro _ ⟨w, rfl⟩; exact ⟨l w, Prod.ext (ht w).symm (hr w).symm⟩)
      (cohomologyOneToCokernelProd hUV e hu hv hδ x) =
    cohomologyOneToCokernelProd hUV e' hu' hv' hδ' (cohomologyMapBaseLinear R X f 1 x) := by
  obtain ⟨s, rfl⟩ := hδ x
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality, ← hl, cohomologyOneToCokernelProd_boundary,
    cohomologyOneToCokernelProd_boundary, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, toCokernelProd_apply, toCokernelProd_apply,
    Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (Prod.ext (map_zero t) (hr w))

end

end TauCeti.AlgebraicGeometry
