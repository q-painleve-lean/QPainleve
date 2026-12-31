/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Evaluation
public import QPainleve.ToricQConnection.Configuration.Ray.Order
public import QPainleve.ToricQConnection.Configuration.Total.Algebra
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Basic
import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Action

/-! # The ordered diagram over the configuration stack -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "E" => rayEvaluation k o v d roots
local notation "𝒞" => boundarySection k o v d roots
local notation "𝓑" => integralAlgebraObject k o v d roots
local notation "j" => inclusion k o v d roots

local notation "A" => integralAlgebra k o v d roots
local notation "L" => weight k o v d roots

variable (s : FiberOrder v)
    (a : (∫ᶜ (configurationStack k o v d roots)) → ∀ ρ : Set.range v, {i // v i = ρ.val})

local notation "t" => rayScalar k o v d roots s

/-- The ordered data with an arbitrary reference at each vertex.
References need not be compatible with pullback. -/
def rayDiagram : OrderedDiagram A (fun ρ : Set.range v ↦ occCount v ρ.val) (Module.Dual ℤ N) where
  «L» X m := ((L ⟨ofAdd m⟩).obj X).fiber
  «j» := j
  sectionMap X ρ := 𝒞 X (a X ρ).val
  eigenvalue X := t X (a X)
  map_image {X Y} f m := by
    have : Epi (C := X.base.left.Modules) (((L ⟨ofAdd m⟩).map f).fiber) :=
      (isIso_weight_map_fiber k o v d roots f m).epi_of_iso
    erw [inclusion_map k o v d roots f m]
    exact imageSubobject_comp_eq_of_epi (C := X.base.left.Modules) (((L ⟨ofAdd m⟩).map f).fiber)
      ((pullback f.base.left).map (j Y m))
  map_ray {X Y} f ρ := by
    let u := relativeUnit (E X.fiber ρ.val (a X ρ).val (a X ρ).property)
      (E X.fiber ρ.val (a Y ρ).val (a Y ρ).property)
    refine ⟨u.val, ?_, ?_⟩
    · erw [boundarySection_eq_ratio k o v d roots X (a X ρ).property (a Y ρ).property,
        Category.assoc, boundarySection_map]
      rfl
    · intro l
      erw [rayScalar_map k o v d roots s (a Y) f ρ l]
      exact rayScalar_change k o v d roots s X (a Y) (a X) ρ l

local notation "D" => rayDiagram k o v d roots s

variable (X : ∫ᶜ (configurationStack k o v d roots))

@[simp] theorem rayDiagram_L (m : Module.Dual ℤ N) :
    (D a).L X m = ((L ⟨ofAdd m⟩).obj X).fiber := by rfl

@[simp] theorem rayDiagram_j (m : Module.Dual ℤ N) :
    (D a).j X m = eqToHom (rayDiagram_L k o v d roots s a X m) ≫ j X m := by
  simp [rayDiagram]
  rfl

section

open TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf.MulActionSheaf QPainleve.IntegralTorus

local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "bN" => Nonempty.some (inferInstance : Nonempty (Module.Basis (Fin 2) ℤ N))

/-- Every weight acts invertibly on each module over the configuration algebra. -/
theorem rayDiagram_isIso_weightAction (Z : ∫ᶜ (configurationStack k o v d roots))
    (W : CategoryTheory.Mod Z.base.left.Modules (integralAlgebraObject k o v d roots Z))
    (m : Module.Dual ℤ N) : IsIso (Mod.weightAction W ((D a).j Z m)) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let P := Sheaf.Torsor.restrict (fppfTopology.over Z.base.left)
    (Over.iteratedSliceBackward Z.base) Z.fiber.left
  exact isIso_weightAction o (Module.Basis.finrank_eq_of_fin bN) ((χ).overScheme Z.base)
      fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology
      (normalPeriod k o v d roots Z.fiber) P W m

/-- Each weight of the configuration diagram is a line bundle. -/
theorem rayDiagram_invertible (Z : ∫ᶜ (configurationStack k o v d roots)) (m : Module.Dual ℤ N) :
    SheafOfModules.isInvertible Z.base.left ((D a).L Z m) := by
  let P := Sheaf.Torsor.restrict (fppfTopology.over Z.base.left)
    (Over.iteratedSliceBackward Z.base) Z.fiber.left
  rw [rayDiagram_L]
  change SheafOfModules.isInvertible _ (((χ).overScheme Z.base).weightLine
    fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology (ofAdd m) P)
  infer_instance

end

@[simp] theorem rayDiagram_sectionMap (ρ : Set.range v) :
    (D a).sectionMap X ρ = 𝒞 X (a X ρ).val := by rfl

@[simp] theorem rayDiagram_eigenvalue (ρ : Set.range v) (l : Fin (occCount v ρ.val)) :
    (D a).eigenvalue X ρ l = t X (a X) ρ l := by rfl

/-- The eigenvalue at every occurrence is a unit, whether or not its
label is chosen as reference on the ray. -/
@[simp↓] theorem rayDiagram_eigenvalue_isUnit (ρ : Set.range v)
    (l : Fin (occCount v ρ.val)) : IsUnit ((D a).eigenvalue X ρ l) := by
  rw [rayDiagram_eigenvalue, rayScalar_eq_relativeUnit]
  exact Units.isUnit _

/-- Each marked ray has at least one occurrence, with invertible eigenvalue in any normalization. -/
theorem rayDiagram_exists_isUnit_eigenvalue (ρ : Set.range v) :
    ∃ l, IsUnit ((D a).eigenvalue X ρ l) :=
  ⟨⟨0, (Function.occCount_pos v ρ.val).mpr ρ.property⟩,
    rayDiagram_eigenvalue_isUnit k o v d roots s a X ρ _⟩

/-- The subobject of each weight is independent of every reference. -/
theorem rayDiagram_image (b : (∫ᶜ (configurationStack k o v d roots)) →
    ∀ ρ : Set.range v, {i // v i = ρ.val}) (m : Module.Dual ℤ N) :
    Limits.imageSubobject ((D a).j X m) = Limits.imageSubobject ((D b).j X m) := by rfl

/-- With any references, membership is equivalent to the equations
of the full boundary lines, independent of all normalizations. -/
theorem isOrdered_iff_evaluationFlag (r : I → ℕ)
    (Z : RayDiagram (fun ρ : Set.range v ↦ occCount v ρ.val) (𝓑 X)) :
    IsOrdered («A» := 𝓑 X) ((D a).j X) (fun m (ρ : Set.range v) ↦ m ρ.val)
      ((D a).sectionMap X) ((D a).eigenvalue X) (fun ρ l ↦ r (s ρ l).val) Z ↔
    Z.W.X.IsQuasicoherent ∧ ExhaustiveSteps (filtration Z) ∧
      JointlySeparated (filtration Z) ∧
      (∀ m : Module.Dual ℤ N, ∀ ρ n,
        Action.actionImage Z.W (j X m) (filtration Z ρ n) =
          filtration Z ρ (n + m ρ.val)) ∧
      ∀ ρ, IsEvaluationFlag («A» := 𝓑 X) Z.W (j X (o.intersectionForm ρ.val))
        (fun l ↦ r (s ρ l).val) (filtration Z ρ 1) (filtration Z ρ 0) (flag Z ρ)
        (fun l ↦ (E X.fiber ρ.val (s ρ l).val (s ρ l).property).hom) := by
  change IsOrdered («A» := 𝓑 X) (j X) (fun m (ρ : Set.range v) ↦ m ρ.val)
    (fun ρ ↦ 𝒞 X (a X ρ).val) (t X (a X)) (fun ρ l ↦ r (s ρ l).val) Z ↔ _
  erw [isOrdered_iff («A» := 𝓑 X)]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  refine forall_congr' fun ρ ↦ ?_
  rw [funext (rayScalar_eq_relativeUnit k o v d roots s X (a X) ρ)]
  erw [← rayEvaluation_inv_inclusion k o v d roots X (a X ρ).property]
  exact isScalarFlag_relativeUnit_iff_evaluationFlag Z.W _ _
    (fun l ↦ E X.fiber ρ.val (s ρ l).val (s ρ l).property) _ _ _ _

end QPainleve.ToricQConnection.configurationStack
