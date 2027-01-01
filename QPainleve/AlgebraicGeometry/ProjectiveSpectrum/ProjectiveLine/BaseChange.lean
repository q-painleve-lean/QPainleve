/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic

/-!
# Base change and fibers of projective lines

The native coefficient extensions of the projective line compose along a tower
of algebras. This identifies successive chart restrictions with a single
restriction on the coefficients and compares twists along the tower.
The fiber over a point of an affine base is the
projective line over its residue field.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [hRA : Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- Extension along the identity fixes the projective line. -/
@[simp] theorem baseChangeProjection_self : baseChangeProjection R R = 𝟙 _ := by
  rw [baseChangeProjection_eq_map, ← Proj.map_id]
  congr 1
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext r
    simp [GradedRingHom.coe_toRingHom]
  · intro m
    simp [GradedRingHom.coe_toRingHom]

/-- Successive coefficient extensions induce the projection for the composite extension. -/
@[reassoc (attr := simp)]
theorem baseChangeProjection_comp_baseChangeProjection :
    baseChangeProjection A B ≫ baseChangeProjection R A = baseChangeProjection R B := by
  rw [baseChangeProjection_eq_map A B, baseChangeProjection_eq_map R A,
    baseChangeProjection_eq_map R B, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext r
    simp [GradedRingHom.coe_toRingHom, ← IsScalarTower.algebraMap_apply R A B]
  · intro m
    simp [GradedRingHom.coe_toRingHom, ← IsScalarTower.algebraMap_apply R A B]

/-- Endomorphisms over two stages of an algebra tower commute with projection
if both lie over the same endomorphism of the original projective line. -/
theorem commSq_baseChangeProjection {σ : projectiveLine R ⟶ projectiveLine R}
    {τA : projectiveLine A ⟶ projectiveLine A} {τB : projectiveLine B ⟶ projectiveLine B}
    [τA.IsOver (Spec (.of A))] [τB.IsOver (Spec (.of B))]
    (eA : baseChangeProjection R A ≫ σ = τA ≫ baseChangeProjection R A)
    (eB : baseChangeProjection R B ≫ σ = τB ≫ baseChangeProjection R B) :
    CommSq τB (baseChangeProjection A B) (baseChangeProjection A B) τA := by
  constructor
  apply (isPullback_baseChangeProjection R A).hom_ext
  · rw [Category.assoc, Category.assoc, ← eA, ← Category.assoc (baseChangeProjection A B),
      baseChangeProjection_comp_baseChangeProjection, eB]
  · rw [Category.assoc, Category.assoc, HomIsOver.comp_over (f := τA),
      (isPullback_baseChangeProjection A B).w, ← Category.assoc, HomIsOver.comp_over (f := τB)]

section

open CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.Scheme.Modules

local notation "𝒪(" T "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)) n
local notation "PB(" R "," A ")" => pullback (baseChangeProjection R A)

variable (C : Type u) [CommRing C]

/-- Pulling a twisted module through a coefficient extension commutes with
twisting the pullback. -/
@[simps! hom inv]
noncomputable def pullbackTensorTwistingSheafIso (M : (projectiveLine R).Modules) (n : ℤ) :
    (PB(R,A)).obj (M ⊗ 𝒪(R,n)) ≅ (PB(R,A)).obj M ⊗ 𝒪(A,n) :=
  (Functor.Monoidal.μIso (PB(R,A)) M 𝒪(R,n)).symm ≪≫
    tensorIso (Iso.refl _) (pullbackBaseChangeProjectionTwistingSheafIso R A n)

/-- A comparison over an intermediate ring induces a comparison at
every twist after any further coefficient extension. -/
@[simps! hom inv]
noncomputable def pullbackTwistIsoOfTower [Algebra A C] [Algebra R C] [IsScalarTower R A C]
    {M : (projectiveLine R).Modules} {N : (projectiveLine A).Modules}
    (e : (PB(R,A)).obj M ≅ N) (n : ℤ) :
    (PB(R,C)).obj (M ⊗ 𝒪(R,n)) ≅ (PB(A,C)).obj (N ⊗ 𝒪(A,n)) :=
  (pullbackCongr (baseChangeProjection_comp_baseChangeProjection R A C)).symm.app _ ≪≫
    (pullbackComp _ _).symm.app _ ≪≫
    (PB(A,C)).mapIso (pullbackTensorTwistingSheafIso R A M n ≪≫
      (tensorRight 𝒪(A,n)).mapIso e)

/-- Over an affine test scheme the composite uses the algebra supplied
by the actual composite map of spectra. -/
theorem nonempty_pullback_twist_iso_of_spec
    (p : Spec (.of A) ⟶ Spec (.of R))
    (hp : Spec.map (CommRingCat.ofHom (algebraMap R A)) = p)
    (q : Spec (.of C) ⟶ Spec (.of A))
    {M : (projectiveLine R).Modules} {N : (projectiveLine A).Modules}
    (e : (PB(R,A)).obj M ≅ N) (n : ℤ) :
    let : Algebra A C := (Spec.preimage q).hom.toAlgebra
    let : Algebra R C := (Spec.preimage (q ≫ p)).hom.toAlgebra
    Nonempty ((PB(R,C)).obj (M ⊗ 𝒪(R,n)) ≅ (PB(A,C)).obj (N ⊗ 𝒪(A,n))) := by
  intro _ _
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (Spec.preimage (q ≫ p)).hom r = (Spec.preimage q).hom (algebraMap R A r)
    rw [Spec.preimage_comp, ← hp, Spec.preimage_map]
    rfl
  exact ⟨pullbackTwistIsoOfTower R A C e n⟩

end

local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))

/-- The projective line over the residue field represents the scheme fiber.
Both projections are specified, to transport coefficient sheaves and the
residue-field action on sections. -/
theorem exists_fiber_iso (s : Spec (.of R)) :
    let := (Spec (.of R)).fromSpecResidueField s
    let A := (Spec (.of R)).residueField s
    let : Algebra R A := (Spec.preimage this).hom.toAlgebra
    ∃ e : projectiveLine A ≅ (π).fiber s,
      e.hom ≫ (π).fiberι s = baseChangeProjection R A ∧
      e.hom ≫ (π).fiberToSpecResidueField s = (projectiveLine A ↘ Spec (.of A)) := by
  intro t A _
  let H := (isPullback_baseChangeProjection_of_spec R t).flip
  let W := IsPullback.of_hasPullback π t
  exact ⟨H.isoIsPullback _ _ W, H.isoIsPullback_hom_fst _ _ W, H.isoIsPullback_hom_snd _ _ W⟩

end TauCeti.AlgebraicGeometry.projectiveLine

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- An abstract projective-line description on each residue fiber implies
relative dimension at most one. -/
theorem relativeDimensionLE_one_of_projectiveLine_fibers {X S : Scheme.{u}} (f : X ⟶ S)
    (hP : ∀ s : S, Nonempty (projectiveLine (S.residueField s) ≅ f.fiber s)) :
    RelativeDimensionLE 1 f := by
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨e⟩ := hP s
  rw [← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (projectiveLine.isCurveOver (S.residueField s)).topologicalKrullDim_eq_one.le

end AlgebraicGeometry.Scheme.Hom
