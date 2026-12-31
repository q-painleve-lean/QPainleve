/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Evaluation
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits
import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Center.Period

/-!
# The period character of an unpointed toric configuration

Signed inverse monomials along relations have neutral weight, so they descend
to global units. The resulting character satisfies the same exclusions as in
the original chart and commutes with arbitrary base change.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology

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
section Coordinates

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots

local notation "t" => sectionCoordinates k o v d roots

/-- The signed inverse period character is invariant under the configuration torus. -/
@[simp] theorem periodMap_sectionCoordinates_smul (U : (Over B)ᵒᵖ)
    (g : (configurationGroupSheaf k N).obj.obj U)
    (x : (Ω).sheaf.obj.obj U) :
    SplitTorus.periodMap v (t U (g • x)).val = SplitTorus.periodMap v (t U x).val := by
  symm
  refine CharacterTorus.periodMap_eq_of_translate v _ _
    (((diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)).eval
      U.unop g).comp o.intersectionForm.toAddMonoidHom.toMultiplicative) ?_
  intro i
  exact (mul_comm _ _).trans (sectionCoordinates_smul k o v d roots U g x i).symm

end Coordinates

local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology
local notation "t" => centerTuple k o v d roots A

local notation "K" => Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))

-- Signed inverse periods have neutral weight, since each relation
-- cancels the boundary characters.
private def periodUnit (r : K) : (χ).EquivariantUnit 1 P where
  app T p := SplitTorus.periodMap v (t T p).val r
  naturality {T T'} f p := by
    have e : (t T ((P).sheaf.obj.map f.op p)).val =
        fun i ↦ Units.map f.left.appTop.hom.toMonoidHom ((t T' p).val i) :=
      funext fun i ↦ by
        have h := (centerUnit k o v d roots A i).naturality f p
        rw [centerUnit_app, centerUnit_app] at h
        exact h
    rw [e]
    exact DFunLike.congr_fun (SplitTorus.periodMap_map v (t T' p).val f.left.appTop.hom) r
  smul T g p := by
    rw [map_one, one_mul]
    erw [centerTuple_def, centerTuple_def, A.hom.map_smul (op (U.iteratedSliceBackward.obj T)) g p,
      periodMap_sectionCoordinates_smul]

private def periodValue (r : K) : Γ(U.left, ⊤)ˣ :=
  (χ).invariantUnit hJ hZ P (periodUnit k o v d roots A r)

private theorem periodValue_spec (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) (r : K) :
    Units.map T.hom.appTop.hom.toMonoidHom (periodValue k o v d roots A r) =
      SplitTorus.periodMap v (t T p).val r :=
  (χ).invariantUnit_spec hJ hZ P (periodUnit k o v d roots A r) T p

/-- The period character on the base, obtained without choosing an origin. -/
def periods : K →* Γ(U.left, ⊤)ˣ where
  toFun := periodValue k o v d roots A
  map_one' := units_ext_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ by
    rw [periodValue_spec k o v d roots A T p, map_one, map_one]
  map_mul' r s := units_ext_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ by
    rw [periodValue_spec k o v d roots A T p, map_mul, map_mul,
      periodValue_spec k o v d roots A T p, periodValue_spec k o v d roots A T p]

/-- At each origin the periods are the signed inverse periods of the center tuple. -/
theorem periods_spec (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (Units.map T.hom.appTop.hom.toMonoidHom).comp (periods k o v d roots A) =
      SplitTorus.periodMap v (t T p).val :=
  MonoidHom.ext (periodValue_spec k o v d roots A T p)

/-- Conditions on any set of roots descend from center tuples at all local origins. -/
theorem periods_admissible_of_centerTuple {s : Set (Fintype.linearCombination ℤ v).ker}
    (h : ∀ (T : Over U.left) (p : (P).sheaf.obj.obj (op T)),
      Admissible d s (SplitTorus.periodMap v (t T p).val)) :
    Admissible d s (periods k o v d roots A) := by
  rw [admissible_def]
  intro r hr
  refine isUnit_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  have hu := (admissible_def _ _ _).mp (h T p) r hr
  erw [← periods_spec k o v d roots A T p, binomial_map _ T.hom.appTop.hom] at hu
  exact hu

/-- The descended period character satisfies all period exclusions over the base ring. -/
theorem periods_admissible : Admissible d roots (periods k o v d roots A) :=
  periods_admissible_of_centerTuple k o v d roots A fun T p ↦ (t T p).property

/-- Two equivariant maps on the same torsor with equal local centers descend to
the same character, even if they impose different exclusions. -/
theorem periods_eq_of_centerTuple_eq (s : Set (Fintype.linearCombination ℤ v).ker)
    (g : (Sheaf.Torsor.toMulActionSheaf ((configurationGroupSheaf k N).over U)).obj A.left ⟶
      (configurationAction k o v d s).over U)
    (h : ∀ (T : Over U.left) (p : (P).sheaf.obj.obj (op T)),
      (centerTuple k o v d s (CostructuredArrow.mk (Y := A.left) g) T p).val = (t T p).val) :
    periods k o v d s (CostructuredArrow.mk (Y := A.left) g) = periods k o v d roots A := by
  refine MonoidHom.ext fun x ↦ ?_
  refine units_ext_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  refine (DFunLike.congr_fun (periods_spec k o v d s _ T p) x).trans ?_
  rw [h T p]
  exact DFunLike.congr_fun (periods_spec k o v d roots A T p).symm x

/-- The normal period of the configuration. -/
abbrev normalPeriod : Γ(U.left, ⊤)ˣ := periods k o v d roots A (ofAdd d)

/-- In a local frame the normal period is the product of the negative reciprocal
coordinates raised to the multiplicities of the normal class. -/
theorem normalPeriod_spec (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    Units.map T.hom.appTop.hom.toMonoidHom (normalPeriod k o v d roots A) =
      ∏ i, (-((t T p).val i)⁻¹) ^ d.val i := by
  refine (DFunLike.congr_fun (periods_spec k o v d roots A T p) (ofAdd d)).trans ?_
  rw [SplitTorus.periodMap_apply, torusCharacter_def]
  rfl

section Transport

variable {A} {B : TorsorWithMap (configurationAction k o v d roots) U} (f : A ⟶ B)
local notation "φ" => Sheaf.Torsor.restrictMap
  (fppfTopology.over U.left) U.iteratedSliceBackward f.left

include f in
/-- Every arrow preserves the descended period character, even without global origins. -/
theorem periods_eq_of_hom : periods k o v d roots A = periods k o v d roots B := by
  apply MonoidHom.ext
  intro r
  refine units_ext_of_coversTop hJ (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  have h := periods_spec k o v d roots B T ((φ).hom.hom.app (op T) p)
  rw [centerTuple_map] at h
  exact DFunLike.congr_fun ((periods_spec k o v d roots A T p).trans h.symm) r

end Transport

section BaseChange

variable {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ U)
local notation "A'" => Functor.obj (TorsorWithMap.overMapPullback a) A
local notation "P'" => Sheaf.Torsor.restrict (fppfTopology.over V.left)
  V.iteratedSliceBackward (CostructuredArrow.left A')

/-- Every base change pulls the entire period character back by the map on global units. -/
theorem periods_overMapPullback :
    periods k o v d roots A' =
      (Units.map a.left.appTop.hom.toMonoidHom).comp (periods k o v d roots A) := by
  apply MonoidHom.ext
  intro r
  refine units_ext_of_coversTop hJ (P').coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  have h := periods_spec k o v d roots A' T p
  rw [centerTuple_overMapPullback] at h
  exact DFunLike.congr_fun (h.trans (periods_spec k o v d roots A ((Over.map a.left).obj T)
    (Sheaf.Torsor.mapOrigin a A.left T p)).symm) r

end BaseChange

open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

variable {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

include f in
/-- Period characters are compatible with the map on global units. -/
theorem periods_map :
    periods k o v d roots X.fiber =
      (Units.map f.base.left.appTop.hom.toMonoidHom).comp (periods k o v d roots Y.fiber) :=
  (periods_eq_of_hom k o v d roots f.fiber).trans
    (periods_overMapPullback k o v d roots Y.fiber f.base)

local notation "q" => normalPeriod k o v d roots

/-- Pullback carries the normal period to the normal period. -/
@[simp] theorem normalPeriod_map :
    f.base.left.appTop ↑(q Y.fiber) = ↑(q X.fiber) := by
  unfold normalPeriod
  rw [periods_map k o v d roots f]
  rfl

/-- On the chart the global character is the signed inverse period map. -/
@[simp] theorem periods_chart (x : U ⟶ centerScheme k v d roots) :
    periods k o v d roots (chart k o v d roots x) =
      SplitTorus.periodMap v (coordinatesEquiv k v d roots U x).val := by
  let T := Over.mk (𝟙 U.left)
  let p := chartSectionEquiv k o v d roots x (op (U.iteratedSliceBackward.obj T)) 1
  have he := periods_spec k o v d roots (chart k o v d roots x) T p
  erw [centerTuple_chart] at he
  apply MonoidHom.ext
  intro r
  simpa [T] using DFunLike.congr_fun he r

end QPainleve.ToricQConnection.configurationStack
