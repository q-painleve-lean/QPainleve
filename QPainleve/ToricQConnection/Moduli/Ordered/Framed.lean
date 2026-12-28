/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Chart
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable

/-! # The stable moduli problem on the full framed parameter scheme

The empty set of excluded roots keeps all walls. The normal period still
has infinite order on geometric fibres. We take the ranks from the
nonnegative relation itself, with one ordered list per marked ray.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period Bicategory

local notation "B" => centerScheme k v d ∅
local notation "F" => chartFunctor k o v d ∅
local notation "D" => rayDiagram k o v d ∅ s (fun _ ↦ Function.FiberOrder.first s)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "r" => fun i ↦ Int.toNat (d.val i)
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

/-- The stable groupoids on the framed base with no root exclusion.
For the positive radical relation the rank at label i is exactly dᵢ. -/
abbrev framedStable : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  (F).op.toPseudofunctor.comp (stableOver k o v d ∅ s (r))

local notation "P" => framedStable k o v d s

instance framedStable_isGroupoid (U : LocallyDiscrete (Over B)ᵒᵖ) : IsGroupoid ((P).obj U) :=
  inferInstanceAs (IsGroupoid ((stableOver k o v d ∅ s (r)).obj ⟨op ((F).obj U.as.unop)⟩))

/-- Evaluation on the framed chart, also computed by the general
`OrderedDiagram.stable_obj` simplifier rule for diagrams. -/
theorem framedStable_obj (U : Over B) :
    (P).obj ⟨op U⟩ = Cat.of ((D).StableFibre (wt) (rk) ((F).obj U)) := by rfl

/-- All labels at once, including the inverse images of the ordered
flags, pull back by taking the images of their pullbacks. -/
@[simp↓] theorem framedStable_map_step {U V : Over B} (f : U ⟶ V) (M : (P).obj ⟨op V⟩)
    (i : RayIndex (fun ρ : Set.range v ↦ occCount v ρ.val)) :
    (((P).map f.op.toLoc).toFunctor.obj M).obj.step i () =
      pulled f.left.left (M.obj.step i ()) :=
  (pulled_eq_imageSubobject f.left.left (M.obj.step i ())).symm

/-- The arrow on the underlying module is the ordinary pullback. -/
@[simp] theorem framedStable_map_hom {U V : Over B} (f : U ⟶ V)
    {M N : (P).obj ⟨op V⟩} (a : M ⟶ N) :
    (((P).map f.op.toLoc).toFunctor.map a).hom.iso.hom.hom =
      (pullback f.left.left).map a.hom.iso.hom.hom := by rfl

/-- An independent choice of references even outside the image of
the framed chart leaves the framed problem unchanged. -/
theorem framedStable_eq (a : (∫ᶜ (configurationStack k o v d ∅)) →
    ∀ ρ : Set.range v, {i // v i = ρ.val}) :
    (P) = (F).op.toPseudofunctor.comp
      ((rayDiagram k o v d ∅ s a).stable (wt) (rk)) := by
  rw [stable_eq_stableOver k o v d ∅ s (r) a]

end QPainleve.ToricQConnection.configurationStack
