/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import QPainleve.AlgebraicGeometry.Modules.Sections.Basic

/-! # Matrices of linear forms on the projective line -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "L" => twistingLineBundleOne R
local notation "𝒪" => 𝟙_ (Scheme.Modules (projectiveLine R))

/-- The coefficients in the two homogeneous coordinates identify the
sections of the degree-one line with pairs of scalars. -/
def linearSectionEquiv : (Fin 2 → R) ≃ₗ[R] Γ((L).obj, ⊤) :=
  (twistingLineBundleOne_obj R).symm ▸
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R (Fin 2 → R)).symm ≪≫ₗ
      TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 1
        (Pi.basisFun R (Fin 2))

/-- In the twisting sheaf model the section is the degree-one homogeneous
polynomial with the given coefficients. -/
theorem linearSectionEquiv_toTwistingSheaf (v : Fin 2 → R) :
    (eqToHom (twistingLineBundleOne_obj R)).app ⊤ (linearSectionEquiv R v) =
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R (Fin 2 → R)).symm v) := by
  rw [linearSectionEquiv, eqToHom_app_apply R (X := projectiveLine R) ⊤, LinearEquiv.trans_apply,
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply]

/-- A standard basis vector gives the corresponding homogeneous coordinate. -/
@[simp] theorem linearSectionEquiv_single_one (i : Fin 2) :
    linearSectionEquiv R (Pi.single i 1) = coordinateSection R i := by
  apply (ConcreteCategory.bijective_of_isIso
    ((eqToHom (twistingLineBundleOne_obj R)).app ⊤)).injective
  rw [linearSectionEquiv_toTwistingSheaf, coordinateSection_def, ← Pi.basisFun_apply]
  congr 1
  exact Subtype.ext ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply
    R _ _).trans (coord_eq_ι_basisFun R i).symm)

/-- Recover the coefficients of a coordinate section. -/
@[simp] theorem linearSectionEquiv_symm_coordinateSection (i : Fin 2) :
    (linearSectionEquiv R).symm (coordinateSection R i) = Pi.single i 1 :=
  (linearSectionEquiv R).symm_apply_eq.mpr (linearSectionEquiv_single_one R i).symm

/-- The linear form with coefficients `v` as a section. -/
theorem linearSectionEquiv_apply (v : Fin 2 → R) :
    linearSectionEquiv R v = ∑ i, v i • coordinateSection R i := by
  calc
    _ = linearSectionEquiv R (∑ i, v i • Pi.basisFun R (Fin 2) i) :=
      congrArg _ (by simpa using ((Pi.basisFun R (Fin 2)).sum_repr v).symm)
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ((linearSectionEquiv R).map_smul _ _).trans
        (congrArg (v i • ·) (by simp))

/-- A pair of coefficients gives a linear form, viewed as a map from
the dual of the degree-one twist to the structure sheaf. -/
def linearFormEquiv : (Fin 2 → R) ≃ ((L).dual.obj ⟶ 𝒪) :=
  let d : (L).dual.obj ≅ (ihom (L).obj).obj 𝒪 := eqToIso (InvertibleSheaf.dual_obj _)
  (linearSectionEquiv R).toEquiv.trans <| (L).evaluationEquiv.trans d.symm.homFromEquiv

/-- The map of sheaves evaluates the dual on the corresponding section. -/
theorem linearFormEquiv_apply (v : Fin 2 → R) :
    linearFormEquiv R v = eqToHom (InvertibleSheaf.dual_obj (L)) ≫
      (L).evaluationEquiv (linearSectionEquiv R v) := (rfl)

/-- Recover the coefficients of a functional by dualizing it. -/
theorem linearFormEquiv_symm_apply (φ : (L).dual.obj ⟶ 𝒪) :
    (linearFormEquiv R).symm φ = (linearSectionEquiv R).symm
      ((L).evaluationEquiv.symm (eqToHom (InvertibleSheaf.dual_obj (L)).symm ≫ φ)) := (rfl)

variable (I J : Type) [Finite I] [Finite J]

/-- Matrices are indexed by target rows and source columns. -/
def linearMatrixEquiv : Matrix J I (Fin 2 → R) ≃
    ((⨁ fun _ : I ↦ (L).dual.obj) ⟶ ⨁ fun _ : J ↦ 𝒪) :=
  (linearFormEquiv R).mapMatrix.trans ((Matrix.colEquiv J I _).trans biproduct.matrixEquiv.symm)

/-- The entry at row `j`, column `i` is the composite from summand `i`
to summand `j`. -/
@[reassoc (attr := simp)]
theorem ι_linearMatrixEquiv_π (A : Matrix J I (Fin 2 → R)) (i : I) (j : J) :
    biproduct.ι _ i ≫ linearMatrixEquiv R I J A ≫ biproduct.π _ j =
      linearFormEquiv R (A j i) :=
  biproduct.matrix_components (f := fun _ : I ↦ (L).dual.obj)
    (g := fun _ : J ↦ 𝒪) (fun i j ↦ linearFormEquiv R (A j i)) i j

/-- Read off the coefficients of a single matrix entry. -/
@[simp] theorem linearMatrixEquiv_symm_apply
    (f : (⨁ fun _ : I ↦ (L).dual.obj) ⟶ ⨁ fun _ : J ↦ 𝒪) (j : J) (i : I) :
    (linearMatrixEquiv R I J).symm f j i =
      (linearFormEquiv R).symm (biproduct.components f i j) := (rfl)

variable {R I J}

/-- Writing a presentation in bases of its two terms produces a matrix of
linear forms, with one column for each relation and one row for each generator. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.exists_shortExact_linearMatrix_of_iso
    {S : ShortComplex (projectiveLine R).Modules} (hS : S.ShortExact)
    (a : S.X₁ ≅ ⨁ fun _ : I ↦ (L).dual.obj) (b : S.X₂ ≅ ⨁ fun _ : J ↦ 𝒪) :
    ∃ B : Matrix J I (Fin 2 → R), ∃ h : linearMatrixEquiv R I J B ≫ b.inv ≫ S.g = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨B, hB⟩ := (linearMatrixEquiv R I J).surjective (a.inv ≫ S.f ≫ b.hom)
  refine ⟨B, by rw [hB]; simp, ShortComplex.shortExact_of_iso ?_ hS⟩
  exact ShortComplex.isoMk a b (Iso.refl _) (by simp [hB]) (by simp)

variable (R) (B : Matrix J I (Fin 2 → R)) {M : (projectiveLine R).Modules}

/-- The matrix, with rows indexing generators and columns indexing
relations, presents the sheaf by a short exact sequence. -/
def HasLinearPresentation (M : (projectiveLine R).Modules) (B : Matrix J I (Fin 2 → R)) : Prop :=
  ∃ (g : (⨁ fun _ : J ↦ 𝒪) ⟶ M) (w : linearMatrixEquiv R I J B ≫ g = 0),
    (ShortComplex.mk _ _ w).ShortExact

/-- Unpack a linear presentation into its quotient map and exactness. -/
theorem hasLinearPresentation_iff :
    HasLinearPresentation R M B ↔
      ∃ (g : (⨁ fun _ : J ↦ 𝒪) ⟶ M) (w : linearMatrixEquiv R I J B ≫ g = 0),
        (ShortComplex.mk _ _ w).ShortExact := Iff.rfl

variable {R B}

/-- Change the target of an exact presentation by an isomorphism. -/
theorem HasLinearPresentation.of_iso (h : HasLinearPresentation R M B)
    {N : (projectiveLine R).Modules}
    (i : M ≅ N) : HasLinearPresentation R N B := by
  obtain ⟨g, w, hs⟩ := h
  refine ⟨g ≫ i.hom, by rw [← Category.assoc, w, Limits.zero_comp],
    ShortComplex.shortExact_of_iso ?_ hs⟩
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) i (by simp) (by simp)

/-- The presented sheaf is determined up to isomorphism by the matrix.
The monomorphism condition records exactness at the relations. -/
theorem hasLinearPresentation_iff_mono_and_nonempty_iso_cokernel :
    HasLinearPresentation R M B ↔ Mono (linearMatrixEquiv R I J B) ∧
      Nonempty (M ≅ Limits.cokernel (linearMatrixEquiv R I J B)) := by
  constructor
  · rintro ⟨g, w, hs⟩
    exact ⟨hs.mono_f, ⟨hs.gIsCokernel.coconePointUniqueUpToIso
      (Limits.colimit.isColimit _)⟩⟩
  rintro ⟨hm, ⟨i⟩⟩
  refine HasLinearPresentation.of_iso ?_ i.symm
  exact ⟨Limits.cokernel.π _, Limits.cokernel.condition _,
    TauCeti.cokernelSequence_shortExact (linearMatrixEquiv R I J B)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
