/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # Base change of twists along a tower of coefficient extensions -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

local notation "𝒪(" T "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)) n
local notation "PB(" R "," A ")" => pullback (baseChangeProjection R A)

section

variable (R A C : Type u) [CommRing R] [CommRing A] [CommRing C] [hRA : Algebra R A]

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

variable (A : Type u) [CommRing A]

local notation "P" => projectiveLine A

/-- A model of a twist gives a model of the original sheaf by tensoring
with the opposite twist before extending coefficients. -/
theorem nonempty_pullback_tensor_neg_iso_of_iso
    {B : Type u} [CommRing B] [Algebra B A] {M : (P).Modules}
    {N : (projectiveLine B).Modules} (n : ℤ)
    (e : (pullback (baseChangeProjection B A)).obj N ≅ M ⊗ 𝒪(A,n)) :
    Nonempty ((pullback (baseChangeProjection B A)).obj (N ⊗ 𝒪(B,-n)) ≅ M) := by
  let a : 𝒪(A,n) ⊗ 𝒪(A,-n) ≅ 𝟙_ (P).Modules :=
    Proj.twistingSheaf.tensorObjIso (coord A) (coord_mem A)
      (iSup_basicOpen_coord_eq_top A) n (-n) ≪≫
      eqToIso (congrArg (fun m ↦ 𝒪(A,m)) (add_neg_cancel n)) ≪≫
      (Proj.unitIsoTwistingSheafZero _).symm
  exact ⟨pullbackTensorTwistingSheafIso B A N (-n) ≪≫
    (tensorRight 𝒪(A,-n)).mapIso e ≪≫ α_ M _ _ ≪≫ (tensorLeft M).mapIso a ≪≫ ρ_ M⟩

/-- Untwist a fixed-rank model without changing its rank. -/
theorem exists_pullback_iso_of_twist
    {B : Type u} [CommRing B] [Algebra B A] {M : (P).Modules}
    {r : ℕ} (W : FiniteLocallyFreeSheaf (projectiveLine B)) (hW : ∀ x, W.rank x = r)
    (n : ℤ) (e : (pullback (baseChangeProjection B A)).obj W.obj ≅ M ⊗ 𝒪(A,n)) :
    ∃ V : FiniteLocallyFreeSheaf (projectiveLine B), (∀ x, V.rank x = r) ∧
      Nonempty ((pullback (baseChangeProjection B A)).obj V.obj ≅ M) := by
  let G : FiniteLocallyFreeSheaf.FixedRank (projectiveLine B) r :=
    ⟨W, (FiniteLocallyFreeSheaf.isConstantRank_iff W r).mpr hW⟩
  let K : InvertibleSheaf (projectiveLine B) := ⟨𝒪(B,-n), inferInstance⟩
  refine ⟨(G.twist K).obj, (G.twist K).rank_apply, ?_⟩
  rw [FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj]
  exact nonempty_pullback_tensor_neg_iso_of_iso A n e

end TauCeti.AlgebraicGeometry.projectiveLine
