/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Interval
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Intersection

/-! # Base change and fpqc detection for a simultaneous quotient of sheaves

Epimorphy is detected without individual flatness of the covering arrows.
In this range the intersection is preserved as an image on every base change.
To identify the two intersection objects one must also check injectivity.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Finite I]
    (U : I → Subobject M) (g : T ⟶ Y)

omit [Finite I] in
private theorem pulled_family_eq :
    (fun i ↦ pulled g (U i)) =
      (fun i ↦ imageSubobject ((pullback g).map (U i).arrow)) :=
  funext fun i ↦ pulled_eq_imageSubobject g (U i)

/-- Pullback carries the obstruction to simultaneous lifting to the
obstruction for the pullback images. No flatness is required. -/
def pulledDiagonalCokernelIso :
    (pullback g).obj (cokernel (quotientDiagonal U)) ≅
      cokernel (quotientDiagonal (fun i ↦ pulled g (U i))) :=
  (pullback g).mapDiagonalCokernelIso U ≪≫ eqToIso (congrArg
    (fun V : I → Subobject ((pullback g).obj M) ↦ cokernel (quotientDiagonal V))
    (pulled_family_eq U g).symm)

/-- The comparison intertwines the projections from the quotient products. -/
@[reassoc (attr := simp)] theorem map_π_pulledDiagonalCokernelIso_hom :
    (pullback g).map (cokernel.π (quotientDiagonal U)) ≫ (pulledDiagonalCokernelIso U g).hom =
      ((pullback g).mapQuotientProductIso U).hom ≫ eqToHom (congrArg
        (fun V : I → Subobject ((pullback g).obj M) ↦ ∏ᶜ fun i ↦ cokernel (V i).arrow)
        (funext fun i ↦ (pulled_eq_imageSubobject g (U i)).symm)) ≫
        cokernel.π (quotientDiagonal (fun i ↦ pulled g (U i))) := by
  rw [pulledDiagonalCokernelIso, Iso.trans_hom, Functor.map_π_mapDiagonalCokernelIso_hom_assoc]
  congr 1
  exact eqToHom_naturality
    (fun V : I → Subobject ((pullback g).obj M) ↦ cokernel.π (quotientDiagonal V))
    (pulled_family_eq U g).symm

/-- Recomputing the simultaneous quotient with pullback images
tests epimorphy of the pulled map, for arbitrary change of base. -/
theorem epi_quotientDiagonal_pulled_iff :
    Epi (quotientDiagonal (fun i ↦ pulled g (U i))) ↔
      Epi ((pullback g).map (quotientDiagonal U)) :=
  (iff_of_eq (congrArg (fun V : I → Subobject ((pullback g).obj M) ↦
    Epi (quotientDiagonal V)) (pulled_family_eq U g))).trans
      ((pullback g).epi_map_quotientDiagonal_iff U).symm

/-- An epic diagonal stays epic for all base changes, even when the pulled
subobject inclusions have to be replaced by their images. -/
theorem epi_quotientDiagonal_pulled [Epi (quotientDiagonal U)] :
    Epi (quotientDiagonal (fun i ↦ pulled g (U i))) := by
  rw [epi_quotientDiagonal_pulled_iff]
  infer_instance

/-- All base changes preserve the intersection as an image at a surjective bound. -/
theorem preservesIntersection_of_epi_quotientDiagonal [Epi (quotientDiagonal U)] :
    PreservesIntersection U := by
  rw [preservesIntersection_iff]
  exact fun _ ↦ Functor.imageSubobject_map_iInf_arrow_of_epi (pullback _) U

/-- The images commute with intersection exactly when pullback
preserves the inclusion of the image of the diagonal. -/
theorem pulled_iInf_eq_iff_mono_pullback_image_ι :
    pulled g (⨅ i, U i) = ⨅ i, pulled g (U i) ↔
      Mono ((pullback g).map (Abelian.image.ι (quotientDiagonal U))) := by
  simp only [pulled_eq_imageSubobject]
  exact (pullback g).imageSubobject_map_iInf_arrow_eq_iff U

/-- For an epic diagonal, pulling the intersection as an image commutes
with taking the intersection of the individual pulled images. -/
theorem pulled_iInf_of_epi_quotientDiagonal [Epi (quotientDiagonal U)] :
    pulled g (⨅ i, U i) = ⨅ i, pulled g (U i) := by
  simp only [pulled_eq_imageSubobject]
  exact (preservesIntersection_iff U).mp (preservesIntersection_of_epi_quotientDiagonal U) g

section Descent

variable {J : Type*} {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ Y)
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)

include hp

/-- Epimorphy is detected by recomputing the simultaneous quotient on a cover. -/
theorem epi_quotientDiagonal_iff_forall_pulled :
    Epi (quotientDiagonal U) ↔ ∀ j, Epi (quotientDiagonal (fun i ↦ pulled (p j) (U i))) := by
  rw [(jointlyFaithful_pullback_of_mem_fpqcTopology p hp).jointlyReflectEpimorphisms.epi_iff]
  exact forall_congr' fun j ↦ (epi_quotientDiagonal_pulled_iff U (p j)).symm

/-- The diagonal being epic with kernel a vector bundle of prescribed rank can
be checked on a flat fpqc family. No quasi-coherence of the individual steps
or universal monicity of the kernel is assumed. -/
theorem epi_quotientDiagonal_rank_iff [M.IsQuasicoherent] [∀ j, Flat (p j)] (n : ℕ) :
    (Epi (quotientDiagonal U) ∧ isVectorBundleOfRank Y n (⨅ i, U i : Subobject M)) ↔
      ∀ j, Epi (quotientDiagonal (fun i ↦ pulled (p j) (U i))) ∧
        isVectorBundleOfRank (S j) n (⨅ i, pulled (p j) (U i) : Subobject _) := by
  have epi := epi_quotientDiagonal_iff_forall_pulled U p hp
  have rank (j : J) : (⨅ i, pulled (p j) (U i) : Subobject _) =
      ⨅ i, imageSubobject ((pullback (p j)).map (U i).arrow) :=
    congrArg iInf (pulled_family_eq U (p j))
  simp only [rank]
  constructor
  · rintro ⟨he, h⟩ j
    have := isQuasicoherent_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp h).choose
    exact ⟨epi.mp he j, (isVectorBundleOfRank_iInf_iff U p hp n).mp h j⟩
  · intro h
    have := isQuasicoherent_of_pulled p hp (⨅ i, U i : Subobject M) fun j ↦ by
      rw [pulled_eq_imageSubobject, Functor.imageSubobject_map_iInf_arrow]
      exact isQuasicoherent_of_isFiniteLocallyFree _
        (isVectorBundleOfRank_iff.mp (h j).2).choose
    exact ⟨epi.mpr (fun j ↦ (h j).1),
      (isVectorBundleOfRank_iInf_iff U p hp n).mpr fun j ↦ (h j).2⟩

/-- A monotone system of simultaneous quotients has an epic member as soon as
there is one on each member of a finite fpqc covering family. -/
theorem exists_epi_quotientDiagonal_iff [Finite J] {L : Type*} [Preorder L]
    [Nonempty L] [IsDirectedOrder L] (W : L → I → Subobject M) (hW : Monotone W) :
    (∃ l, Epi (quotientDiagonal (W l))) ↔
      ∀ j, ∃ l, Epi (quotientDiagonal fun i ↦
        pulled (p j) (W l i)) := by
  constructor
  · rintro ⟨l, he⟩ j
    exact ⟨l, epi_quotientDiagonal_pulled (W l) (p j)⟩
  · intro h
    choose l hl using h
    obtain ⟨b, hb⟩ := Set.finite_range l |>.bddAbove
    refine ⟨b, (epi_quotientDiagonal_iff_forall_pulled (W b) p hp).mpr fun j ↦ ?_⟩
    have := hl j
    exact epi_quotientDiagonal_of_le (U := fun i ↦ pulled (p j) (W (l j) i))
      fun i ↦ pulled_mono (p j) (hW (hb (Set.mem_range_self j)) i)

end Descent

end AlgebraicGeometry.Scheme.Modules
