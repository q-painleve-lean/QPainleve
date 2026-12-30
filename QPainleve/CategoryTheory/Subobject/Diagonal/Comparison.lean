/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import QPainleve.CategoryTheory.Limits.Biproduct.Comparison
public import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
import TauCeti.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-!
# From a comparison sequence to a simultaneous quotient

The comparison sends a tuple and an ambient section to their componentwise
differences. After applying an additive functor, its kernel projects to the
intersection of the component images when the component maps become monic.
Taking componentwise quotients kills the tuple, so an epic comparison yields
an epic simultaneous quotient. The identity functor gives the abelian case.
-/

public section

open CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    {I : Type*} {M : I → C} {W : C}
    [HasBiproduct M] [HasBiproduct fun _ : I ↦ W] [HasBinaryBiproduct (⨁ M) W]
    (F : C ⥤ D)
    {ρ : ∀ i, M i ⟶ W} {Z : D} {a : Z ⟶ F.obj ((⨁ M) ⊞ W)}
    {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : I ↦ W}
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)

local notation "p" => F.map (biprod.snd : (⨁ M) ⊞ W ⟶ W)
local notation "U" => fun i ↦ imageSubobject (F.map (ρ i))

include hl hr in
/-- Surjectivity of the comparison implies surjectivity onto the product
of the individual quotients. -/
theorem epi_quotientDiagonal_of_comparison [Preadditive D] [F.Additive]
    [∀ i, HasImage (F.map (ρ i))] [∀ i, HasCokernel ((U) i).arrow]
    [HasBiproduct fun _ : I ↦ F.obj W] [HasBiproduct fun i ↦ cokernel ((U) i).arrow]
    [Epi (F.map Δ)] :
    Epi (Subobject.quotientDiagonal (U)) := by
  have : HasBiproduct (F.obj ∘ fun _ : I ↦ W) :=
    inferInstanceAs (HasBiproduct fun _ : I ↦ F.obj W)
  let e := F.biproductComparison (fun _ : I ↦ W) ≫
    (biproduct.isoProduct (fun _ : I ↦ F.obj W)).hom
  have heπ (i : I) : e ≫ Pi.π _ i = F.map (biproduct.π _ i) := by
    unfold e
    rw [Category.assoc, biproduct.isoProduct_hom, Pi.lift_comp_π]
    exact F.biproductComparison_π (fun _ : I ↦ W) i
  have hz (i : I) : F.map (ρ i) ≫ cokernel.π ((U) i).arrow = 0 := by
    rw [← imageSubobject_arrow_comp (F.map (ρ i)), Category.assoc, cokernel.condition, comp_zero]
  let f := Limits.Pi.map (f := fun _ : I ↦ F.obj W) (fun i ↦ cokernel.π ((U) i).arrow)
  have he : (-p) ≫ Subobject.quotientDiagonal (U) = F.map Δ ≫ e ≫ f := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Subobject.quotientDiagonal_π, Category.assoc, Category.assoc,
      show f ≫ Pi.π _ i = _ from Pi.map_π _ i, ← Category.assoc e, heπ,
      ← Category.assoc, F.comparison_component hl hr, sub_comp, Category.assoc,
      hz, comp_zero, zero_sub, neg_comp]
  have : Epi ((-p) ≫ Subobject.quotientDiagonal (U)) := by
    rw [he]
    unfold e f
    infer_instance
  exact epi_of_epi (-p) _

include hl hr in
/-- The projected comparison maps to zero in every component quotient. -/
theorem comp_quotientDiagonal_eq_zero [Preadditive D] [F.Additive]
    [∀ i, HasImage (F.map (ρ i))] [∀ i, HasCokernel ((U) i).arrow]
    [HasProduct fun i ↦ cokernel ((U) i).arrow] (w : a ≫ F.map Δ = 0) :
    (a ≫ p) ≫ Subobject.quotientDiagonal (U) = 0 := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Subobject.quotientDiagonal_π, zero_comp,
    ← F.comparison_component_of_comp_eq_zero hl hr w i, Category.assoc,
    ← imageSubobject_arrow_comp_assoc (F.map (ρ i)), cokernel.condition,
    comp_zero, comp_zero]

section

variable [Preadditive D] [F.Additive] [∀ i, Mono (F.map (ρ i))] {w : a ≫ F.map Δ = 0}

include hl hr in
private theorem mono_section_projection [Mono a] [PreservesLimit (Discrete.functor M) F]
    (w : a ≫ F.map Δ = 0) : Mono (a ≫ p) := by
  constructor
  intro A f b h
  apply (cancel_mono a).mp
  refine BinaryFan.IsLimit.hom_ext
    (mapIsLimitOfPreservesOfIsLimit F _ _ (BinaryBiproduct.isLimit (⨁ M) W)) ?_ ?_
  · refine Fan.IsLimit.hom_ext (isLimitFanMkObjOfIsLimit F _ _ (biproduct.isLimit M)) _ _ ?_
    intro i
    apply (cancel_mono (F.map (ρ i))).mp
    have hc := F.comparison_component_of_comp_eq_zero hl hr w i
    change (((f ≫ a) ≫ F.map biprod.fst) ≫ F.map (biproduct.π M i)) ≫ _ =
      (((b ≫ a) ≫ F.map biprod.fst) ≫ F.map (biproduct.π M i)) ≫ _
    simp only [Category.assoc] at hc ⊢
    rw [hc, h]
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

include hl hr in
/-- Projecting the comparison kernel gives the kernel of the simultaneous quotient
when the component images are normal. -/
noncomputable def isLimitKernelForkOfComparison
    [∀ i, HasImage (F.map (ρ i))] [∀ i, HasCokernel ((U) i).arrow]
    [∀ i, NormalMono ((U) i).arrow]
    [HasProduct fun i ↦ cokernel ((U) i).arrow] [PreservesLimit (Discrete.functor M) F]
    [PreservesLimit (Discrete.functor fun _ : I ↦ W) F] (hx : IsLimit (KernelFork.ofι a w)) :
    IsLimit (KernelFork.ofι _ (F.comp_quotientDiagonal_eq_zero hl hr w)) := by
  have : Mono a := mono_of_isLimit_fork hx
  have := F.mono_section_projection hl hr w
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro A k hk
  have hk' (i : I) : k ≫ cokernel.π ((U) i).arrow = 0 := by
    rw [← Subobject.quotientDiagonal_π (U) i, ← Category.assoc, hk, zero_comp]
  let lft (i : I) := KernelFork.IsLimit.lift'
    (NormalMono.isLimitKernelForkCokernelπ ((U) i).arrow) k (hk' i)
  let g (i : I) := (lft i).val ≫
    (Subobject.isoOfEqMk _ _ (imageSubobject_mono (F.map (ρ i)))).hom
  have hg (i : I) : g i ≫ F.map (ρ i) = k := by
    unfold g
    rw [Category.assoc, Subobject.isoOfEqMk_hom, Subobject.ofLEMk_comp]
    exact (lft i).property
  let t := isLimitFanMkObjOfIsLimit F _ _ (biproduct.isLimit M)
  let l := Fan.IsLimit.lift t g
  obtain ⟨a, ha₁, ha₂⟩ := BinaryFan.IsLimit.lift'
    (mapIsLimitOfPreservesOfIsLimit F _ _ (BinaryBiproduct.isLimit (⨁ M) W)) l k
  change a ≫ F.map biprod.fst = l at ha₁
  change a ≫ p = k at ha₂
  have haz : a ≫ F.map Δ = 0 := by
    rw [F.comp_comparison_eq_zero_iff hl hr]
    intro i
    have hli : l ≫ F.map (biproduct.π M i) = g i := Fan.IsLimit.fac t g i
    rw [← Category.assoc, ha₁, hli, hg, ha₂]
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hx a haz
  exact ⟨u, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hu).trans ha₂)⟩

end

variable [Abelian D] [F.Additive] [∀ i, Mono (F.map (ρ i))] {w : a ≫ F.map Δ = 0}

include hl hr in
/-- Short exactness of the comparison yields the simultaneous quotient sequence. -/
theorem shortExact_quotientDiagonal_of_comparison [Finite I]
    (hs : (ShortComplex.mk a (F.map Δ) w).ShortExact) :
    ∃ z, (ShortComplex.mk (a ≫ p)
      (Subobject.quotientDiagonal (U)) z).ShortExact := by
  have : Mono a := hs.mono_f
  have : Epi (F.map Δ) := hs.epi_g
  let _ : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  let := fun i ↦ normalMonoOfMono ((U) i).arrow
  exact ⟨F.comp_quotientDiagonal_eq_zero hl hr w, ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (F.isLimitKernelForkOfComparison hl hr hs.exact.fIsKernel))
    (F.mono_section_projection hl hr w) (F.epi_quotientDiagonal_of_comparison hl hr)⟩

end CategoryTheory.Functor
