/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Diagram
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Normalization
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Torus
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor

/-! # Grades at arbitrary configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationStack k o v d roots
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)
    (a : (∫ᶜ (configurationStack k o v d roots)) → ∀ ρ : Set.range v, {i // v i = ρ.val})

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open CategoryTheory.Sheaf.MulActionSheaf QPainleve.IntegralTorus

local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "bN" => Nonempty.some (inferInstance : Nonempty (Module.Basis (Fin 2) ℤ N))

/-- The eigenvalue at every occurrence is a unit, whether or not its
label is chosen as reference on the ray. -/
theorem rayDiagram_eigenvalue_isUnit (X : ∫ᶜ Ω) (ρ : Set.range v)
    (l : Fin (occCount v ρ.val)) : IsUnit ((D a).eigenvalue X ρ l) := by
  rw [rayDiagram_eigenvalue, rayScalar_eq_relativeUnit]
  exact Units.isUnit _

/-- All integral grades at a primitive ray have rank equal to the sum
of the ordered multiplicities, even on a nontrivial configuration torsor. -/
theorem rayDiagram_grade_rank (X : ∫ᶜ Ω) (M : (D a).Fibre (wt) (rk) X)
    (ρ : Set.range v) (hv : IsPrimitive ρ.val) (m : ℤ) :
    isVectorBundleOfRank X.base.left (∑ l, r (s ρ l).val) (Ordered.grade M ρ m) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let P := Sheaf.Torsor.restrict (fppfTopology.over X.base.left)
    (Over.iteratedSliceBackward X.base) X.fiber.left
  have ho : IsOrdered (A := integralAlgebraObject k o v d roots X)
      (inclusion k o v d roots X) (wt) ((D a).sectionMap X) ((D a).eigenvalue X) (rk) M.obj := by
    refine (isOrdered_congr_image (k := (D a).j X) ?_).mp M.property
    intro z
    rw [rayDiagram_j]
    have h {U V W : X.base.left.Modules} (e : U ≅ V) (i : V ⟶ W) :
        Limits.imageSubobject (e.hom ≫ i) = Limits.imageSubobject i :=
      Limits.imageSubobject_iso_comp e.hom i
    exact h (eqToIso (rayDiagram_L k o v d roots s a X z)) _
  exact ordered_grade_rank o (Module.Basis.finrank_eq_of_fin bN) ((χ).overScheme X.base)
    fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology
    (normalPeriod k o v d roots X.fiber) P (v := fun ρ : Set.range v ↦ ρ.val)
    (d := rk) ⟨M.obj, ho⟩ ρ hv m

end QPainleve.ToricQConnection.configurationStack
