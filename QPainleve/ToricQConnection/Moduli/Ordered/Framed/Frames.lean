/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.LineFrame
public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.CommonLine

/-!
# Framing the common zero line in families

On the locus where the zero diagonal is epic, trivializations of the common line
form a family on the framed parameter scheme. Its fibre is the category used
in the splitting by tensoring with a line. No trivialization of the ray quotients
is part of this construction.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry
open QPainleve.CharacterTorus.Period

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : Function.FiberOrder v) [Fintype (Set.range v)]
    (hv : ∀ ρ : Set.range v, TauCeti.IsPrimitive ρ.val)

local notation "O" U:arg => LocallyDiscrete.mk (op U)
local notation "L" => framedStableCommonLine k o v d s hv
local notation "Z" => framedStableEpiAtZeroFamily k o v d s
local notation "lin" => framedStableEpiAtZero_isInvertible k o v d s hv

/-- Stable objects on the surjective locus together with a trivialization of the
intersection of their zero steps, with its pullbacks over the framed base. -/
abbrev commonLineFrames := lineFrames (L)

local notation "E" => commonLineFrames k o v d s hv

variable (U : Over (centerScheme k v d ∅))

/-- A relative frame on the test scheme is an ordinary frame on the zero line. -/
abbrev commonLineFramesFiberEquivalence :
    (E).obj (O U) ≌ StableOrdered.WithFrame (lin U) :=
  lineFrames.fiberEquivalence (L) (O U)
    (eqToIso (framedStableCommonLine_app_toFunctor k o v d s hv U).symm)

local notation "e" => commonLineFramesFiberEquivalence k o v d s hv U
local notation "A" => framedStableEpiAtZeroFrameEquivalence k o v d s hv U

/-- Tensoring the underlying diagram of a relative frame with a line recovers
every stable diagram with epic zero diagonal, on each test scheme. -/
def commonLineFramesSplitting :
    (E).obj (O U) × Core (InvertibleSheaf U.left.left) ≌ (Z).obj (O U) :=
  ((e).prod CategoryTheory.Equivalence.refl).trans (A)

local notation "σ" => commonLineFramesSplitting k o v d s hv U

/-- The forward functor first reads the trivialization, then tensors by the line. -/
@[simp] theorem commonLineFramesSplitting_functor :
    (σ).functor = (e).functor.prod (𝟭 _) ⋙ (A).functor := by rfl

/-- The inverse equips the normalized diagram with its relative frame. -/
@[simp] theorem commonLineFramesSplitting_inverse :
    (σ).inverse = (A).inverse ⋙ (e).inverse.prod (𝟭 _) := by rfl

@[simp↓] theorem commonLineFramesSplitting_inverse_comp_fst :
    (σ).inverse ⋙ CategoryTheory.Prod.fst _ _ =
      (A).inverse ⋙ CategoryTheory.Prod.fst _ _ ⋙ (e).inverse := by rfl

/-- The second projection is unchanged, so the common-line comparison
for the original splitting applies to the relative frames as well. -/
@[simp↓] theorem commonLineFramesSplitting_inverse_comp_snd :
    (σ).inverse ⋙ CategoryTheory.Prod.snd _ _ =
      (A).inverse ⋙ CategoryTheory.Prod.snd _ _ := by rfl

local notation "ε" => CategoryTheory.Equivalence.prod (e) CategoryTheory.Equivalence.refl

/-- The unit of the splitting is the unit of the composite of the fibre identification
and the tensor equivalence, transported along the functor formulas. -/
@[simp] theorem commonLineFramesSplitting_unitIso :
    (σ).unitIso = ((ε).trans (A)).unitIso ≪≫
      eqToIso (congrArg₂ (· ⋙ ·) (commonLineFramesSplitting_functor k o v d s hv U)
        (commonLineFramesSplitting_inverse k o v d s hv U)).symm := by
  exact (Iso.trans_refl (((ε).trans (A)).unitIso)).symm

/-- The counit is the counit of the same composite. -/
@[simp] theorem commonLineFramesSplitting_counitIso :
    (σ).counitIso =
      eqToIso (congrArg₂ (· ⋙ ·) (commonLineFramesSplitting_inverse k o v d s hv U)
        (commonLineFramesSplitting_functor k o v d s hv U)) ≪≫
          ((ε).trans (A)).counitIso := by
  exact (Iso.refl_trans (((ε).trans (A)).counitIso)).symm

end QPainleve.ToricQConnection.configurationStack
