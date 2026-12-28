/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Shift

/-!
# The groupoid of filtered actions on a torsor

The action uses the direct sum of weight lines with its integral twist. Its
distinguished sections are obtained by applying the inverse boundary evaluations
to one. The fibre at a fixed configuration uses Euler constant one.
Changing the indexing and the Euler constant simultaneously makes sense with
q held fixed, even when the new evaluations need not have normal period q.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Multiplicative Module
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe u

variable {Y : Scheme.{u}} {I : Type*}
variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    (P : Sheaf.Torsor G) (v : I → N)
    (ev : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq
local notation "F" => Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "a" => orientedFactor o hN q
local notation "Jm" => ιTwistedTotal F a
local notation "C" => normalized o hN χ hJ hZ q P
local notation "β" => fun i ↦ o.intersectionForm (v i)

/-- Modules for the twisted sheaf of algebras with boundary filtrations.
A morphism is a module isomorphism taking each step onto the corresponding step. -/
abbrev FilteredFibre [Fintype I] (d : I → ℤ) (e : ℤ := 1) :=
  Filtration.Filtered Jm (fun m i ↦ m (v i)) q (fun i ↦ C ((β) i) (ev i)) d e

namespace FilteredFibre

variable {o hN χ hJ hZ q P v ev} {h : I → ℤ}
    {ev' : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules}
    (he : ∀ i, (ev' i).hom = (ev i).hom ≫ globalSectionsSmul _ ↑(q ^ h i))

omit [Module.Free ℤ N] in
include he in
private theorem shift_inv (i : I) :
    (ev' i).inv = globalSectionsSmul _ ↑(q ^ (-h i)) ≫ (ev i).inv := by
  apply (cancel_mono (ev' i).hom).mp
  rw [Iso.inv_hom_id, he, Category.assoc, Iso.inv_hom_id_assoc, zpow_neg,
    globalSectionsSmul_units_inv_comp]

include he in
/-- Increasing the evaluation exponent lowers the exponent of the normalized section. -/
theorem shift_normalized (i : I) :
    C (o.intersectionForm (v i)) (ev' i) =
      globalSectionsSmul _ ↑(q ^ (-h i)) ≫ C (o.intersectionForm (v i)) (ev i) := by
  erw [normalized_def, normalized_def, shift_inv he, Category.assoc]

variable [Fintype I] {d : I → ℤ}

local notation "Src" => FilteredFibre o hN χ hJ hZ q P v ev d
local notation "Dst" => FilteredFibre o hN χ hJ hZ q P v ev' d

/-- The orthogonal shifts preserve the original Euler constant. -/
abbrev shiftEquivalence (hh : h ⬝ᵥ d = 0) : Src ≌ Dst :=
  Filtration.Filtered.shiftEquivalence (shift_normalized he) (by rw [hh, sub_zero])

/-- At every multi-index the shifted intersection is the original one
at the translated index. This includes the case of zero Euler characteristic. -/
theorem shift_window (hh : h ⬝ᵥ d = 0) (X : Src) (t : I → ℤ) :
    Filtration.Filtered.window ((shiftEquivalence he hh).functor.obj X) t =
      Filtration.Filtered.window X (t + h) :=
  Filtration.Filtered.shift_window (shift_normalized he) (by rw [hh, sub_zero]) X t

end FilteredFibre

end QPainleve.ToricQConnection
