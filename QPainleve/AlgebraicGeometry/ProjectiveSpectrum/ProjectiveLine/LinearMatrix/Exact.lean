/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import QPainleve.AlgebraicGeometry.VectorBundle.Product
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! # Exact presentations under a change of coefficients -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

open CategoryTheory.Limits (biproduct)

local notation "D(" T ")" => (twistingLineBundleOne T)
local notation "𝒪(" T ")" => 𝟙_ (Scheme.Modules (projectiveLine T))
local notation "π" => baseChangeProjection R A

variable {I J : Type} [Finite I] [Finite J] (B : Matrix J I (Fin 2 → R))
    {M : (projectiveLine R).Modules} (g : (⨁ fun _ : J ↦ 𝒪(R)) ⟶ M)
    (w : linearMatrixEquiv R I J B ≫ g = 0)

/-- Scalar extension in the given bases. The map to the last term is
transported along the specified identification, and the entire short
complex is isomorphic to the pullback. -/
theorem exists_iso_map_linearMatrixEquiv
    {N : (projectiveLine A).Modules} (e : (pullback π).obj M ≅ N) :
    ∃ (g' : (⨁ fun _ : J ↦ 𝒪(A)) ⟶ N)
      (w' : linearMatrixEquiv A I J (B.map fun v i ↦ algebraMap R A (v i)) ≫ g' = 0),
      Nonempty (((ShortComplex.mk _ _ w).map (pullback π)) ≅ ShortComplex.mk _ _ w') ∧
        ((pullback π).mapBiproduct (fun _ : J ↦ 𝒪(R)) ≪≫
          biproduct.mapIso fun _ ↦ pullbackObjUnitIso π).hom ≫ g' =
            (pullback π).map g ≫ e.hom := by
  let a := (pullback π).mapBiproduct (fun _ : I ↦ D(R).dual.obj) ≪≫
    biproduct.mapIso fun _ ↦ Scheme.Hom.pullbackDualIsoOfIso π D(R) D(A)
      (pullbackTwistingLineBundleOneIso R A)
  let b := (pullback π).mapBiproduct (fun _ : J ↦ 𝒪(R)) ≪≫
    biproduct.mapIso fun _ ↦ pullbackObjUnitIso π
  let g' := b.inv ≫ (pullback π).map g ≫ e.hom
  have he : b.hom ≫ g' = (pullback π).map g ≫ e.hom := b.hom_inv_id_assoc _
  have h := pullback_map_linearMatrixEquiv_comp R A I J B
  have w' : linearMatrixEquiv A I J (B.map fun v i ↦ algebraMap R A (v i)) ≫ g' = 0 := by
    rw [← cancel_epi a.hom, ← Category.assoc, ← h, Category.assoc, he,
      ← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero]
  exact ⟨g', w', ⟨ShortComplex.isoMk a b e h.symm he⟩, he⟩

/-- The matrix, with rows indexing generators and columns indexing
relations, presents the sheaf by a short exact sequence. -/
def HasLinearPresentation (M : (projectiveLine R).Modules) (B : Matrix J I (Fin 2 → R)) : Prop :=
  ∃ (g : (⨁ fun _ : J ↦ 𝒪(R)) ⟶ M) (w : linearMatrixEquiv R I J B ≫ g = 0),
    (ShortComplex.mk _ _ w).ShortExact

/-- Unpack a linear presentation into its quotient map and exactness. -/
theorem hasLinearPresentation_iff :
    HasLinearPresentation R M B ↔
      ∃ (g : (⨁ fun _ : J ↦ 𝒪(R)) ⟶ M) (w : linearMatrixEquiv R I J B ≫ g = 0),
        (ShortComplex.mk _ _ w).ShortExact := Iff.rfl

variable {R A B}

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
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (linearMatrixEquiv R I J B))
      hm (inferInstanceAs (Epi (Limits.cokernel.π (linearMatrixEquiv R I J B))))⟩

/-- A sheaf with a linear presentation is finitely presented, even
without any Noetherian hypothesis on the base. -/
theorem HasLinearPresentation.isFinitePresentation (h : HasLinearPresentation R M B) :
    M.IsFinitePresentation := by
  obtain ⟨-, ⟨e⟩⟩ := hasLinearPresentation_iff_mono_and_nonempty_iso_cokernel.mp h
  obtain ⟨ha, -⟩ := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_biproduct_invertible I (twistingLineBundleOne R).dual)
  obtain ⟨hb, -⟩ := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_biproduct_invertible J (𝟙_ (InvertibleSheaf (projectiveLine R))))
  have := ha.2
  have := hb.2
  exact (Scheme.Modules.isFinitePresentation _).prop_of_iso e.symm
    (isFinitePresentation_cokernel (linearMatrixEquiv R I J B))

/-- Flatness of the cokernel over the base suffices for arbitrary
coefficient extension of a short exact linear presentation. -/
theorem HasLinearPresentation.baseChange (h : HasLinearPresentation R M B)
    (A : Type u) [CommRing A] [Algebra R A]
    (hM : M.IsFlatOver (projectiveLine R ↘ Spec (.of R))) :
    HasLinearPresentation A ((pullback (baseChangeProjection R A)).obj M)
      (B.map fun v i ↦ algebraMap R A (v i)) := by
  have := h.isFinitePresentation
  obtain ⟨g, w, hs⟩ := h
  obtain ⟨g', w', ⟨i⟩, -⟩ := exists_iso_map_linearMatrixEquiv R A B g w (Iso.refl _)
  exact ⟨g', w', ShortComplex.shortExact_of_iso i
    (shortExact_map_pullback_of_isPullback_of_isFlatOver_X₃
      (isPullback_baseChangeProjection R A) hs hM)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
