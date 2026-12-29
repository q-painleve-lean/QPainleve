/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import QPainleve.CategoryTheory.Subobject.Diagonal.Exact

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

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]
    {I : Type*} [Finite I] {M : I → C} {W Γ : C}
    [HasBiproduct M] [HasBiproduct fun _ : I ↦ W] [HasBinaryBiproduct (⨁ M) W]
    (F : C ⥤ D) [F.Additive]
    {ρ : ∀ i, M i ⟶ W} {α : Γ ⟶ (⨁ M) ⊞ W}
    {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : I ↦ W}
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)

local notation "p" => F.map (biprod.snd : (⨁ M) ⊞ W ⟶ W)
local notation "q" i:arg => F.map (biprod.fst : (⨁ M) ⊞ W ⟶ ⨁ M) ≫ F.map (biproduct.π M i)

omit [Finite I] in
include hl hr in
private theorem comparison_component (i : I) :
    F.map Δ ≫ F.map (biproduct.π _ i) = ((q i) ≫ F.map (ρ i)) - p := by
  have he : Δ ≫ biproduct.π _ i =
      (biprod.fst ≫ biproduct.π M i ≫ ρ i) - biprod.snd := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, hl, biproduct.map_π]
      simp [comp_sub]
    · simp [hr, comp_sub]
  rw [← F.map_comp, he, F.map_sub, F.map_comp, F.map_comp, Category.assoc]

private noncomputable def mappedFan (N : I → C) [HasBiproduct N] :
    IsLimit (Fan.mk (F.obj (⨁ N)) (fun i ↦ F.map (biproduct.π N i))) :=
  isLimitFanMkObjOfIsLimit F N _ (biproduct.isLimit N)

include hl hr in
private theorem comp_comparison_eq_zero_iff {A : D} (a : A ⟶ F.obj ((⨁ M) ⊞ W)) :
    a ≫ F.map Δ = 0 ↔ ∀ i, (a ≫ (q i)) ≫ F.map (ρ i) = a ≫ p := by
  constructor
  · intro h i
    rw [← sub_eq_zero, Category.assoc, ← comp_sub, ← F.comparison_component hl hr,
      ← Category.assoc, h, zero_comp]
  · intro h
    refine Fan.IsLimit.hom_ext (F.mappedFan (fun _ : I ↦ W)) _ _ ?_
    intro i
    change (_ ≫ F.map Δ) ≫ F.map (biproduct.π _ i) = 0 ≫ _
    rw [Category.assoc, F.comparison_component hl hr, comp_sub, ← Category.assoc, h, sub_self,
      zero_comp]

local notation "U" => fun i ↦ imageSubobject (F.map (ρ i))

include hl hr in
/-- Surjectivity of the comparison implies surjectivity onto the product
of the individual quotients. -/
theorem epi_quotientDiagonal_of_comparison [Epi (F.map Δ)] :
    Epi (Subobject.quotientDiagonal (U)) := by
  let : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  let e := (F.mappedFan (fun _ : I ↦ W)).conePointUniqueUpToIso
    (productIsProduct (fun _ : I ↦ F.obj W))
  have heπ (i : I) : e.hom ≫ Pi.π _ i = F.map (biproduct.π _ i) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (F.mappedFan (fun _ : I ↦ W))
      (productIsProduct (fun _ : I ↦ F.obj W)) ⟨i⟩
  have hz (i : I) : F.map (ρ i) ≫ cokernel.π ((U) i).arrow = 0 := by
    rw [← imageSubobject_arrow_comp (F.map (ρ i)), Category.assoc, cokernel.condition, comp_zero]
  let f := Limits.Pi.map (f := fun _ : I ↦ F.obj W) (fun i ↦ cokernel.π ((U) i).arrow)
  have he : (-p) ≫ Subobject.quotientDiagonal (U) = F.map Δ ≫ e.hom ≫ f := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Subobject.quotientDiagonal_π, Category.assoc, Category.assoc,
      show f ≫ Pi.π _ i = _ from Pi.map_π _ i, ← Category.assoc e.hom, heπ,
      ← Category.assoc, F.comparison_component hl hr, sub_comp, Category.assoc,
      hz, comp_zero, zero_sub, neg_comp]
  have : Epi ((-p) ≫ Subobject.quotientDiagonal (U)) := by
    rw [he]
    unfold f
    infer_instance
  exact epi_of_epi (-p) _

variable [∀ i, Mono (F.map (ρ i))] {w : F.map α ≫ F.map Δ = 0}
    (hs : (ShortComplex.mk (F.map α) (F.map Δ) w).ShortExact)

private noncomputable def mappedPair :
    IsLimit (BinaryFan.mk (F.map (biprod.fst : (⨁ M) ⊞ W ⟶ ⨁ M)) p) :=
  mapIsLimitOfPreservesOfIsLimit F _ _ (BinaryBiproduct.isLimit _ _)

include hl hr hs in
private theorem mono_section_projection : Mono (F.map α ≫ p) := by
  have : Mono (F.map α) := hs.mono_f
  constructor
  intro A a b h
  apply (cancel_mono (F.map α)).mp
  refine BinaryFan.IsLimit.hom_ext (F.mappedPair (M := M) (W := W)) ?_ ?_
  · refine Fan.IsLimit.hom_ext (F.mappedFan M) _ _ ?_
    intro i
    apply (cancel_mono (F.map (ρ i))).mp
    have hc := (F.comp_comparison_eq_zero_iff hl hr _).mp w i
    change (((a ≫ F.map α) ≫ F.map biprod.fst) ≫ F.map (biproduct.π M i)) ≫ _ =
      (((b ≫ F.map α) ≫ F.map biprod.fst) ≫ F.map (biproduct.π M i)) ≫ _
    simp only [Category.assoc] at hc ⊢
    rw [hc, h]
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

include hl hr hs in
/-- The projection to the ambient object is the kernel of the simultaneous
quotient. The proof uses the short exact sequence after applying the functor,
without requiring the functor to be exact. -/
theorem shortExact_quotientDiagonal_of_comparison :
    ∃ z, (ShortComplex.mk (F.map (α ≫ biprod.snd))
      (Subobject.quotientDiagonal (U)) z).ShortExact := by
  rw [F.map_comp]
  have : Epi (F.map Δ) := hs.epi_g
  have : Mono (F.map α ≫ p) := F.mono_section_projection hl hr hs
  have hz : (F.map α ≫ p) ≫ Subobject.quotientDiagonal (U) = 0 := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Subobject.quotientDiagonal_π, zero_comp,
      ← (F.comp_comparison_eq_zero_iff hl hr _).mp w i, Category.assoc,
      ← imageSubobject_arrow_comp_assoc (F.map (ρ i)), cokernel.condition,
      comp_zero, comp_zero]
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ this (F.epi_quotientDiagonal_of_comparison hl hr)⟩
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' _ hz ?_
  intro A k hk
  have hk' (i : I) : k ≫ cokernel.π ((U) i).arrow = 0 := by
    rw [← Subobject.quotientDiagonal_π (U) i, ← Category.assoc, hk, zero_comp]
  let g (i : I) := Abelian.monoLift ((U) i).arrow k (hk' i) ≫
    (Subobject.isoOfEqMk _ _ (imageSubobject_mono (F.map (ρ i)))).hom
  have hg (i : I) : g i ≫ F.map (ρ i) = k := by
    unfold g
    rw [Category.assoc, Subobject.isoOfEqMk_hom, Subobject.ofLEMk_comp, Abelian.monoLift_comp]
  let l := Fan.IsLimit.lift (F.mappedFan M) g
  obtain ⟨a, ha₁, ha₂⟩ := BinaryFan.IsLimit.lift' (F.mappedPair (M := M) (W := W)) l k
  change a ≫ F.map biprod.fst = l at ha₁
  change a ≫ p = k at ha₂
  have haz : a ≫ F.map Δ = 0 := by
    rw [F.comp_comparison_eq_zero_iff hl hr]
    intro i
    have hli : l ≫ F.map (biproduct.π M i) = g i := Fan.IsLimit.fac (F.mappedFan M) g i
    rw [← Category.assoc, ha₁, hli, hg, ha₂]
  have : Mono (F.map α) := hs.mono_f
  refine ⟨hs.exact.lift a haz, ?_⟩
  rw [← Category.assoc, hs.exact.lift_f, ha₂]

end CategoryTheory.Functor

namespace CategoryTheory.Subobject

universe w

variable {D : Type*} [Category* D] [Abelian D]
    [LocallySmall.{w} D] [WellPowered.{w} D] [HasWidePullbacks.{w} D] [HasCoproducts.{w} D]
    {I : Type*} {A W : D} {S : I → Subobject W} [HasProduct fun i ↦ cokernel (S i).arrow]
    {a : A ⟶ W} [Mono a] {z : a ≫ quotientDiagonal S = 0}

/-- An exact pair ending in the simultaneous quotient presents the
intersection when its first arrow is monic. -/
theorem iInf_eq_mk_of_exact_quotientDiagonal
    (h : (ShortComplex.mk a (quotientDiagonal S) z).Exact) :
    (⨅ i, S i) = Subobject.mk a := by
  rw [ShortComplex.exact_iff_image_eq_kernel] at h
  change imageSubobject a = kernelSubobject (quotientDiagonal S) at h
  rw [imageSubobject_mono, kernelSubobject_quotientDiagonal] at h
  exact h.symm

section

variable {B : D} {b : B ⟶ W}

/-- The identification of the first term of a short exact simultaneous
quotient sequence with the intersection of the subobjects. -/
noncomputable def iInfIsoOfShortExactQuotientDiagonal (hs :
    ∃ h, (ShortComplex.mk b (quotientDiagonal S) h).ShortExact) :
    B ≅ Subobject.underlying.obj (⨅ i, S i) :=
  have : Mono b := hs.choose_spec.mono_f
  Subobject.isoOfMkEq _ _ (iInf_eq_mk_of_exact_quotientDiagonal hs.choose_spec.exact).symm

@[reassoc (attr := simp)]
theorem iInfIsoOfShortExactQuotientDiagonal_hom_arrow
    (hs : ∃ h, (ShortComplex.mk b (quotientDiagonal S) h).ShortExact) :
    (iInfIsoOfShortExactQuotientDiagonal hs).hom ≫ (⨅ i, S i).arrow = b := by
  simp [iInfIsoOfShortExactQuotientDiagonal]

end

end CategoryTheory.Subobject
