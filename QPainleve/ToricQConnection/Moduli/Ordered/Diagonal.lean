/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagonal
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor

/-! # Diagonal defects at field-valued configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf.MulActionSheaf

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)
    (a : (∫ᶜ (configurationStack k o v d roots)) → ∀ ρ : Set.range v, {i // v i = ρ.val})

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

local notation "bN" => Nonempty.some (inferInstance : Nonempty (Module.Basis (Fin 2) ℤ N))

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
    {R : Set.range v → ℕ} {e : ℤ} (h : HasDiagonalIndex (filtration M.obj) R e)
    {S : Submodule K ((G).obj M.obj.W.X)}
    (hs : ∀ z, S ∈ Module.End.invtSubmodule ((G).map (Mod.operator M.obj.W z)).hom)
    (c : Set.range v → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i n ↦ ((F M) i n).comap S.subtype) c)) ∧
    Module.Finite K ((∀ i, S ⧸ ((F M) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ ((F M) i n).comap S.subtype) c)) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let : MonObj (integralAlgebraObject k o v d roots X) := integralAlgebraMonObj k o v d roots X
  have := rayDiagram_invertible k o v d roots s a X
  have := rayDiagram_isIso_weightAction k o v d roots s a X (CategoryTheory.Mod.regular _)
  have hp : ∀ ρ : Set.range v, IsPrimitive ρ.val := Set.forall_subtype_range_iff.mpr hv
  exact Ordered.finite_defects_comap (K := K) (v := fun ρ : Set.range v ↦ ρ.val) M
    Subtype.val_injective hp hs h c

/-- At a field-valued configuration the kernel on the subspace at one cut
suffices to compute the index change at every other cut. -/
theorem rayDiagram_diagonalIndex_comap (M : (D a).Fibre (wt) (rk) X)
    (hv : ∀ i, IsPrimitive (v i))
    {S : Submodule K ((G).obj M.obj.W.X)}
    (hs : ∀ z, S ∈ Module.End.invtSubmodule ((G).map (Mod.operator M.obj.W z)).hom)
    {l : Set.range v → ℤ}
    (h : Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i n ↦ ((F M) i n).comap S.subtype) l)))
    (c : Set.range v → ℤ) :
    diagonalIndex (fun i ↦ (F M) i (c i)) S = diagonalIndex (fun i ↦ (F M) i (l i)) S -
      ∑ i, (c i - l i) *
        (Module.finrank K ((((F M) i 0).comap S.subtype).Subquotient
          (((F M) i 1).comap S.subtype)) : ℤ) := by
  let : Module.Free ℤ N := Module.Free.of_basis bN
  let : MonObj (integralAlgebraObject k o v d roots X) := integralAlgebraMonObj k o v d roots X
  have := rayDiagram_invertible k o v d roots s a X
  have := rayDiagram_isIso_weightAction k o v d roots s a X (CategoryTheory.Mod.regular _)
  have hp : ∀ ρ : Set.range v, IsPrimitive ρ.val := Set.forall_subtype_range_iff.mpr hv
  exact Ordered.diagonalIndex_comap_of_finite_ker (K := K) (v := fun ρ : Set.range v ↦ ρ.val) M
    Subtype.val_injective hp hs h c

end QPainleve.ToricQConnection.configurationStack
