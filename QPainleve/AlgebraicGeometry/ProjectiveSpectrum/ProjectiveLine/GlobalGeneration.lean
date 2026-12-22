/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Global generation on the projective line

Serre global generation gives a nonzero morphism from a twisting sheaf to any nonzero
quasi-coherent sheaf of finite type.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

open CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [CommRing k]

local notation "P" => projectiveLine k
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- A nonzero quasi-coherent sheaf of finite type on the projective line admits a nonzero
morphism from a twist of the structure sheaf. -/
theorem exists_nonzero_twisting_hom (M : (P).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (hM : ¬ IsZero M) :
    ∃ (a : ℤ) (f : 𝒪(a) ⟶ M), f ≠ 0 := by
  obtain ⟨n, σ, -⟩ := (Proj.eventually_exists_generatingSections_tensor_twistingSheaf
    (coord k) (coord_mem k) (iSup_basicOpen_coord_eq_top k) M).exists
  let L : InvertibleSheaf P := ⟨𝒪(n), inferInstance⟩
  let F := tensorRight L.obj
  have : F.IsEquivalence := by
    change (tensorRight L.obj).IsEquivalence
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  let : MonoidalPreadditive (P).Modules := TauCeti.SheafOfModules.monoidalPreadditive (P).sheaf
  let e : (𝒪(-(n : ℤ)) ⊗ 𝒪(n)) ≅ 𝟙_ (P).Modules :=
    Proj.twistingSheaf.tensorObjIso (coord k) (coord_mem k) (iSup_basicOpen_coord_eq_top k)
      (-(n : ℤ)) n ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫
      (Proj.unitIsoTwistingSheafZero 𝒜).symm
  by_contra! hn
  have h (g : 𝟙_ (P).Modules ⟶ M ⊗ 𝒪(n)) : g = 0 := by
    obtain ⟨f, hf⟩ := F.map_surjective (e.hom ≫ g)
    have hz : e.hom ≫ g = 0 := by rw [← hf, hn _ f, F.map_zero]
    exact (comp_eq_zero_iff_of_epi _).mp hz
  have hπ : σ.π = 0 := by
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan σ.I)
    intro j
    exact (h _).trans (comp_zero (f := _)).symm
  have hm : IsZero (F.obj M) :=
    @IsZero.of_epi_eq_zero (P).Modules _ _ _ (F.obj M) σ.π σ.epi hπ
  exact hM (Functor.isZero_of_isZero_obj F hm)

end TauCeti.AlgebraicGeometry.projectiveLine
