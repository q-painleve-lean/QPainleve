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

/-- All integral grades at a primitive ray have rank equal to the sum
of the ordered multiplicities, even on a nontrivial configuration torsor. -/
theorem rayDiagram_grade_rank (X : ∫ᶜ Ω) (M : (D a).Fibre (wt) (rk) X)
    (ρ : Set.range v) (hv : IsPrimitive ρ.val) (m : ℤ) :
    isVectorBundleOfRank X.base.left (∑ l, r (s ρ l).val) (Ordered.grade M ρ m) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let P := Sheaf.Torsor.restrict (fppfTopology.over X.base.left)
    (Over.iteratedSliceBackward X.base) X.fiber.left
  refine ordered_grade_rank o (Module.Basis.finrank_eq_of_fin bN) ((χ).overScheme X.base)
    fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology
    (normalPeriod k o v d roots X.fiber) P (v := fun ρ : Set.range v ↦ ρ.val)
    (b := (D a).sectionMap X) (t := (D a).eigenvalue X) (d := rk) ⟨M.obj, ?_⟩ ρ hv m
  refine (isOrdered_congr_image (k := (D a).j X) ?_).mp M.property
  intro z
  rw [rayDiagram_j]
  let e := eqToIso (rayDiagram_L k o v d roots s a X z)
  exact @Limits.imageSubobject_iso_comp X.base.left.Modules _ _ _ _ _ e.hom e.isIso_hom
    (inclusion k o v d roots X z) (Limits.HasImages.has_image _)

end QPainleve.ToricQConnection.configurationStack
