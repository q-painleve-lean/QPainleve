/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.RelativeUnit
public import QPainleve.ToricQConnection.Configuration.Period
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits
import QPainleve.Geometry.Toric.CharacterTorus.Period.Map

/-! # Comparing centers on a common ray

On the torsor the centers are equivariant units. Those on the same ray
evaluate a single line, so their relative units live on the base.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology

open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

local notation "χ" => WeightEvaluation.overScheme (diagonalizableWeightEvaluation fppfTopology k
  (configurationCharacters N)) U
local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology

/-- All labels in the fibre over `w` evaluate the same boundary line. -/
def rayEvaluation (w : N) (i : I) (h : v i = w) :
    (χ).weightLine hJ hZ (ofAdd (o.intersectionForm w)) P ≅ 𝟙_ U.left.Modules := by
  subst w
  exact boundaryEvaluation k o v d roots A i

local notation "E" => rayEvaluation k o v d roots
local notation "t" => centerTuple k o v d roots A

@[simp] theorem rayEvaluation_rfl (i : I) :
    E A (v i) i rfl = boundaryEvaluation k o v d roots A i := by rfl

variable {w : N} {i j : I} (hi : v i = w) (hj : v j = w)

/-- The common boundary frame reads the original coordinate for each label. -/
@[reassoc (attr := simp)]
theorem frame_rayEvaluation (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    ((χ).weightFrame hJ hZ (ofAdd (o.intersectionForm w)) P T p).hom ≫
      (pullback T.hom).map (E A w i hi).hom =
      globalSectionsSmul _ ↑((t T p).val i) := by
  subst w
  rw [rayEvaluation_rfl]
  exact frame_boundaryEvaluation k o v d roots A i T p

/-- Pulling a relative unit back to any local origin gives the ordinary
ratio of the two center coordinates there. -/
theorem rayEvaluation_ratio_spec (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    Units.map T.hom.appTop.hom.toMonoidHom (relativeUnit (E A w i hi) (E A w j hj)) =
      (t T p).val j / (t T p).val i := by
  rw [← relativeUnit_pullback]
  exact relativeUnit_eq_div _ _ ((χ).weightFrame hJ hZ (ofAdd (o.intersectionForm w)) P T p)
    _ _ (frame_rayEvaluation k o v d roots A hi T p)
    (frame_rayEvaluation k o v d roots A hj T p)

/-- The signed period character computes the relative units globally. This
includes equal labels, and needs no exclusion of any root. -/
theorem rayEvaluation_ratio_eq_period [DecidableEq I] :
    relativeUnit (E A w i hi) (E A w j hj) =
      periods k o v d roots A (ofAdd ⟨Pi.single i 1 - Pi.single j 1, by
        simp [LinearMap.mem_ker, hi, hj]⟩) := by
  refine units_ext_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  erw [rayEvaluation_ratio_spec k o v d roots A hi hj T p,
    ← MonoidHom.comp_apply, periods_spec k o v d roots A T p, SplitTorus.periodMap_sub_single]

variable {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

/-- Relative coefficients commute with arbitrary scheme maps and changes of torsor. -/
@[simp] theorem rayEvaluation_ratio_map :
    Units.map (f.base.left.appTop.hom : _ →* _)
      (relativeUnit (E Y.fiber w i hi) (E Y.fiber w j hj)) =
      relativeUnit (E X.fiber w i hi) (E X.fiber w j hj) := by
  classical
  erw [rayEvaluation_ratio_eq_period k o v d roots Y.fiber hi hj,
    rayEvaluation_ratio_eq_period k o v d roots X.fiber hi hj, periods_map k o v d roots f]
  rfl

end QPainleve.ToricQConnection.configurationStack
