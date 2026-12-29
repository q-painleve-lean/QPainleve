/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Kernel
import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction

/-! # Flatness and pullback of diagonal intersections -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules}

variable {I : Type*}

/-- An epic interval restriction keeps the intersection inclusion monic if
the target of the restriction is flat at the image points of the base change. -/
theorem mono_pullback_ofLE_iInf_of_flat_stalk [HasProductsOfShape I Y.Modules]
    {U V : I → Subobject M} (h : U ≤ V)
    [Epi (intervalRestriction h)] (g : T ⟶ Y)
    (hf : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i))).presheaf.stalk (g x))) :
    Mono ((pullback g).map (ofLE _ _ (iInf_mono h))) := by
  have := mono_pullback_kernelSubobject_of_flat (intervalRestriction h) g hf
  rw [← intervalRestrictionKernelIso_hom_ι h, ← kernelSubobject_arrow',
    Functor.map_comp, Functor.map_comp]
  infer_instance

variable [Finite I]

/-- Flat interval quotients and an epic restriction give universal
injectivity of the inclusion of intersections. -/
theorem mono_pullback_ofLE_iInf_of_epi {U V : I → Subobject M} (h : U ≤ V)
    [Epi (intervalRestriction h)]
    (hg : ∀ i, IsFlatOver (cokernel (ofLE _ _ (h i))) (𝟙 Y)) (g : T ⟶ Y) :
    Mono ((pullback g).map (ofLE _ _ (iInf_mono h))) :=
  mono_pullback_ofLE_iInf_of_flat_stalk h g fun x ↦
    isFlatOver_id_iff.mp ((flatOver _).prop_product hg) (g x)

/-- An epic diagonal with a bundle kernel and flat principal parts makes
the ambient sheaf flat over every base over which its scheme is flat. -/
theorem HasDiagonalRank.isFlatOver {U : I → Subobject M} {r : ℕ} (h : HasDiagonalRank U r)
    (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) (π : Y ⟶ T) [Flat π] :
    M.IsFlatOver π := by
  have := h.epi
  have hk := (isVectorBundleOfRank_iff.mp h.rank).choose
  rw [← kernelSubobject_quotientDiagonal] at hk
  have hk' := IsFlatOver.of_iso (kernelSubobjectIso (quotientDiagonal U))
    (isFlatOver_of_isFiniteLocallyFree (𝟙 Y) hk)
  have hm : M.IsFlatOver (𝟙 Y) := (flatOver _).prop_X₂_of_shortExact
    (TauCeti.kernelSequence_shortExact (quotientDiagonal U)) hk' ((flatOver _).prop_product hf)
  have := isFlatOver_id_iff.mp hm
  exact IsFlatOver.of_flat π

/-- At an epic cut, flatness of the principal parts makes the intersection a
universal subobject of the ambient sheaf. -/
theorem mono_pullback_iInf_of_epi (U : I → Subobject M) [Epi (quotientDiagonal U)]
    (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) (g : T ⟶ Y) :
    Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow) := by
  rw [← kernelSubobject_quotientDiagonal]
  exact mono_pullback_kernelSubobject_of_flat _ g fun x ↦
    isFlatOver_id_iff.mp ((flatOver _).prop_product hf) (g x)

/-- The diagonal at a given cut stays epic with the same kernel rank after any
base change when its individual principal parts are flat. -/
theorem HasDiagonalRank.baseChange_of_isFlatOver {U : I → Subobject M} {r : ℕ}
    (h : HasDiagonalRank U r) (g : T ⟶ Y)
    (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) :
    HasDiagonalRank (fun i ↦ pulled g (U i)) r := by
  have := h.epi
  exact h.baseChange g (mono_pullback_iInf_of_epi U hf g)

variable (U : I → Subobject M) (g : T ⟶ Y)

local notation "Δ" => quotientDiagonal U

/-- Flatness of the obstruction just at the image points suffices
for equality as subobjects. -/
theorem pulled_iInf_of_flat_cokernel_quotientDiagonal
    (hc : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((cokernel (Δ)).presheaf.stalk (g x))) :
    pulled g (⨅ i, U i) = ⨅ i, pulled g (U i) :=
  (pulled_iInf_eq_iff_mono_pullback_image_ι U g).mpr
    (mono_pullback_image_ι_of_flat_cokernel (Δ) g hc)

omit [Finite I] in
/-- Flatness of the principal parts in addition gives injectivity
of the full pulled intersection in the ambient module. -/
theorem mono_pullback_iInf_of_flat_cokernel_quotientDiagonal
    [HasProduct fun i ↦ cokernel (U i).arrow]
    (hc : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((cokernel (Δ)).presheaf.stalk (g x)))
    (hf : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((∏ᶜ fun i ↦ cokernel (U i).arrow).presheaf.stalk (g x))) :
    Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow) := by
  rw [← kernelSubobject_quotientDiagonal]
  exact mono_pullback_kernelSubobject_of_flat_cokernel _ g hc hf

/-- Flat obstruction suffices for the images to commute with intersection.
Flatness of the principal parts is unnecessary for this assertion. -/
theorem preservesIntersection_of_flat_cokernel_quotientDiagonal
    (hc : IsFlatOver (cokernel (quotientDiagonal U)) (𝟙 Y)) :
    PreservesIntersection U := by
  refine (preservesIntersection_iff U).mpr fun {T} g ↦ ?_
  simpa only [pulled_eq_imageSubobject] using
    pulled_iInf_of_flat_cokernel_quotientDiagonal U g (fun x ↦ isFlatOver_id_iff.mp hc _)

end AlgebraicGeometry.Scheme.Modules
