/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagonal
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Action
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor

/-! # Diagonal defects at field-valued configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti TauCeti.AlgebraicGeometry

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

private theorem rayDiagram_isIso_weightAction (Z : ∫ᶜ Ω)
    (W : CategoryTheory.Mod Z.base.left.Modules (integralAlgebraObject k o v d roots Z))
    (m : Module.Dual ℤ N) : IsIso (Action.weightAction W ((D a).j Z m)) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let P := Sheaf.Torsor.restrict (fppfTopology.over Z.base.left)
    (Over.iteratedSliceBackward Z.base) Z.fiber.left
  have hi : IsIso (Action.weightAction W (inclusion k o v d roots Z m)) :=
    isIso_weightAction o (Module.Basis.finrank_eq_of_fin bN) ((χ).overScheme Z.base)
      fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology
      (normalPeriod k o v d roots Z.fiber) P W m
  rw [rayDiagram_j]
  exact Action.isIso_weightAction_precomp W (inclusion k o v d roots Z m)
    (eqToIso (rayDiagram_L k o v d roots s a Z m))

private theorem rayDiagram_invertible (Z : ∫ᶜ Ω) (m : Module.Dual ℤ N) :
    SheafOfModules.isInvertible Z.base.left ((D a).L Z m) := by
  let P := Sheaf.Torsor.restrict (fppfTopology.over Z.base.left)
    (Over.iteratedSliceBackward Z.base) Z.fiber.left
  rw [rayDiagram_L]
  change SheafOfModules.isInvertible _ (((χ).overScheme Z.base).weightLine
    fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology (ofAdd m) P)
  infer_instance

variable [Fintype (Set.range v)] {K : Type} [Field K]
    (f : Spec (.of K) ⟶ Spec (.of k))
    (x : TorsorWithMap (configurationAction k o v d roots) (Over.mk f))

local notation "X" => (CategoryTheory.Pseudofunctor.CoGrothendieck.mk
  (F := configurationStack k o v d roots) (Over.mk f) x)
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "F" M:arg => fun i n ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G
    (Subobject.arrow (filtration (ObjectProperty.FullSubcategory.obj M) i n))))

open Submodule

/-- For a configuration over a field the ambient index condition guarantees
finite defects on every torus submodule. Repeated labels contribute just
one principal part for their common ray, independently of the flag order. -/
theorem rayDiagram_finite_defects_comap (M : (D a).Fibre (wt) (rk) X)
    (hv : ∀ i, IsPrimitive (v i))
    {R : Set.range v → ℕ} {e : ℤ} (h : HasLocalDiagonalIndex (filtration M.obj) R e)
    {S : Submodule K ((G).obj M.obj.W.X)}
    (hs : ∀ z, S ∈ Module.End.invtSubmodule ((G).map (Action.operator M.obj.W z)).hom)
    (c : Set.range v → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i n ↦ ((F M) i n).comap S.subtype) c)) ∧
    Module.Finite K ((∀ i, S ⧸ ((F M) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ ((F M) i n).comap S.subtype) c)) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let : MonObj (integralAlgebraObject k o v d roots X) := integralAlgebraMonObj k o v d roots X
  have := rayDiagram_invertible k o v d roots s a X
  have := rayDiagram_isIso_weightAction k o v d roots s a X (CategoryTheory.Mod.regular _)
  have hp (ρ : Set.range v) : IsPrimitive ρ.val := by
    obtain ⟨i, hi⟩ := ρ.property
    rw [← hi]
    exact hv i
  have h₀ := (hasDiagonalIndex_pulled_id).mp ((hasLocalDiagonalIndex_iff.mp h) (𝟙 (Spec (.of K))))
  exact Ordered.finite_defects_comap (K := K) (v := fun ρ : Set.range v ↦ ρ.val) M
    Subtype.val_injective hp hs h₀ c

end QPainleve.ToricQConnection.configurationStack
