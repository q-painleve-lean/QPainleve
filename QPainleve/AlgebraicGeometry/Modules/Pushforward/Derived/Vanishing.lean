/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Model
import QPainleve.AlgebraicGeometry.Modules.Restriction.Homology
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Detection
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Affine direct image detects the vanishing of individual cohomology sheaves -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

variable [IsAffineHom f]

/-- On an affine source, every quasi-coherent complex admits such a model. -/
private theorem nonempty_homology_totalDirectImage_iso_of_isAffine [IsAffine X]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := DQCoh.exists_iso_Q_obj_of_isAffine hK
  exact f.nonempty_homology_totalDirectImage_iso_of_model P hP e n

/-- On an affine source one can test zero on global sections. -/
private theorem isZero_homology_totalDirectImage_iff_of_isAffine [IsAffine X]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    IsZero ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K)) ↔
      IsZero ((homologyFunctor X.Modules n).obj K) := by
  have : ((homologyFunctor X.Modules n).obj K).IsQuasicoherent := DQCoh.mem_iff.mp hK n
  obtain ⟨e⟩ := f.nonempty_homology_totalDirectImage_iso_of_isAffine hK n
  rw [← f.isZero_pushforward_iff_of_isAffine _]
  exact e.isZero_iff

/-- For an affine morphism, total direct image detects the vanishing
of each individual cohomology sheaf of an unbounded quasi-coherent complex. -/
theorem isZero_homology_totalDirectImage_iff
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    IsZero ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K)) ↔
      IsZero ((homologyFunctor X.Modules n).obj K) := by
  let V (i : Y.affineOpens) := i.val
  let U (i : Y.affineOpens) := f ⁻¹ᵁ V i
  have hU : iSup U = ⊤ := by
    rw [show U = fun i ↦ f ⁻¹ᵁ V i from rfl, ← Scheme.Hom.preimage_iSup,
      show iSup V = ⊤ from iSup_affineOpens_eq_top Y, Scheme.Hom.preimage_top]
  let := fun i ↦ HasDerivedCategory.standard (V i).toScheme.Modules
  let := fun i ↦ HasDerivedCategory.standard (U i).toScheme.Modules
  rw [Scheme.Modules.isZero_homology_iff_of_iSup_eq_top V (iSup_affineOpens_eq_top Y),
    Scheme.Modules.isZero_homology_iff_of_iSup_eq_top U hU]
  refine forall_congr' fun i ↦ ?_
  have : IsAffine (U i).toScheme := IsAffineOpen.preimage i.property f
  have hi := (f ∣_ V i).isZero_homology_totalDirectImage_iff_of_isAffine
    (DQCoh.restrict (U i).ι hK) n
  let e := (homologyFunctor (V i).toScheme.Modules n).mapIso
    ((f.restrictTotalDirectImageIso (V i)).app K)
  exact e.isZero_iff.trans hi

/-- Affine direct image preserves and reflects lower bounds. -/
theorem isGE_totalDirectImage_iff
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    (f.totalDirectImage.obj K).IsGE n ↔ K.IsGE n := by
  simp only [isGE_iff, f.isZero_homology_totalDirectImage_iff hK]

/-- Affine direct image preserves and reflects upper bounds. -/
theorem isLE_totalDirectImage_iff
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    (f.totalDirectImage.obj K).IsLE n ↔ K.IsLE n := by
  simp only [isLE_iff, f.isZero_homology_totalDirectImage_iff hK]

/-- Affine direct image detects zero objects in the quasi-coherent derived category. -/
theorem isZero_totalDirectImage_iff
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsZero (f.totalDirectImage.obj K) ↔ IsZero K := by
  simp only [isZero_iff_forall_isZero_homologyFunctor_obj,
    f.isZero_homology_totalDirectImage_iff hK]

/-- Affine direct image reflects isomorphisms between unbounded complexes
with quasi-coherent cohomology. -/
theorem isIso_totalDirectImage_map_iff {K L : DerivedCategory X.Modules}
    (hK : DQCoh X K) (hL : DQCoh X L) (g : K ⟶ L) :
    IsIso (f.totalDirectImage.map g) ↔ IsIso g := by
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle g
  have hZ := (DQCoh X).ext_of_isTriangulatedClosed₃ _ hT hK hL
  exact (Triangle.isZero₃_iff_isIso₁ _ (f.totalDirectImage.map_distinguished _ hT)).symm.trans
    ((f.isZero_totalDirectImage_iff hZ).trans (Triangle.isZero₃_iff_isIso₁ _ hT))

end AlgebraicGeometry.Scheme.Hom
