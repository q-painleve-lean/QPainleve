/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Basic
public import QPainleve.ToricQConnection.Filtration.Sheaf.Shift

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

include he in
/-- Increasing the evaluation exponent lowers the exponent of the normalized section. -/
theorem shift_normalized (i : I) :
    C (o.intersectionForm (v i)) (ev' i) =
      globalSectionsSmul _ ↑(q ^ (-h i)) ≫ C (o.intersectionForm (v i)) (ev i) := by
  have hi := inv_eq_of_hom_eq_comp_globalSectionsSmul (ev i) (ev' i) (q ^ h i) (he i)
  erw [normalized_def, normalized_def, hi, Category.assoc, zpow_neg]

variable [Fintype I] {d : I → ℤ}

local notation "Src" => FilteredFibre o hN χ hJ hZ q P v ev d
local notation "Dst" => FilteredFibre o hN χ hJ hZ q P v ev' d

/-- A translation changes the Euler constant by the pairing with the degree vector. -/
abbrev shiftEquivalence {e e' : ℤ} (hh : e' = e - h ⬝ᵥ d) :
    FilteredFibre o hN χ hJ hZ q P v ev d e ≌ FilteredFibre o hN χ hJ hZ q P v ev' d e' :=
  Filtration.Filtered.shiftEquivalence (shift_normalized he) hh

/-- A shift orthogonal to the degree vector preserves the Euler-one fibre. -/
abbrev orthogonalShiftEquivalence (hh : h ⬝ᵥ d = 0) : Src ≌ Dst :=
  shiftEquivalence he (by rw [hh, sub_zero])

/-- A zero change of evaluation acts by the identity on the fibre. -/
def shiftZeroIso {e : ℤ} :
    (shiftEquivalence (hN := hN) (ev := ev) (ev' := ev) (h := 0) (d := d) (q := q)
      (by intro i; simp) (show e = e - (0 : I → ℤ) ⬝ᵥ d by simp)).functor ≅
      𝟭 (FilteredFibre o hN χ hJ hZ q P v ev d e) :=
  Filtration.Filtered.shiftZeroIso

variable {k : I → ℤ}
    {ev'' : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules}
    (hk : ∀ i, (ev'' i).hom = (ev' i).hom ≫ globalSectionsSmul _ ↑(q ^ k i))
    {e e' e'' : ℤ} (hh : e' = e - h ⬝ᵥ d) (hkd : e'' = e' - k ⬝ᵥ d)

/-- Two translations compare naturally with translation by their sum. -/
def shiftCompIso :
    (shiftEquivalence (hN := hN) he hh).functor ⋙
      (shiftEquivalence (hN := hN) hk hkd).functor ≅
      (shiftEquivalence (hN := hN) (ev := ev) (ev' := ev'') (q := q)
        (h := k + h) (by
          intro i
          rw [hk, he, Category.assoc, ← globalSectionsSmul_mul, ← Units.val_mul,
            ← zpow_add, Pi.add_apply, add_comm])
        (show e'' = e - (k + h) ⬝ᵥ d by
          rw [hkd, hh, add_dotProduct, sub_sub, add_comm (k ⬝ᵥ d)])).functor :=
  Filtration.Filtered.shiftCompIso (shift_normalized he) hh (shift_normalized hk) hkd

@[simp] theorem shiftZeroIso_hom_app_hom
    (X : FilteredFibre o hN χ hJ hZ q P v ev d e) :
    ((shiftZeroIso (hN := hN) (ev := ev) (q := q)).hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Filtration.Filtered.shiftZeroIso_hom_app_hom X

@[simp] theorem shiftZeroIso_inv_app_hom
    (X : FilteredFibre o hN χ hJ hZ q P v ev d e) :
    ((shiftZeroIso (hN := hN) (ev := ev) (q := q)).inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Filtration.Filtered.shiftZeroIso_inv_app_hom X

@[simp] theorem shiftCompIso_hom_app_hom
    (X : FilteredFibre o hN χ hJ hZ q P v ev d e) :
    ((shiftCompIso (hN := hN) he hk hh hkd).hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Filtration.Filtered.shiftCompIso_hom_app_hom (shift_normalized he) hh (shift_normalized hk) hkd X

@[simp] theorem shiftCompIso_inv_app_hom
    (X : FilteredFibre o hN χ hJ hZ q P v ev d e) :
    ((shiftCompIso (hN := hN) he hk hh hkd).inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Filtration.Filtered.shiftCompIso_inv_app_hom (shift_normalized he) hh (shift_normalized hk) hkd X

end FilteredFibre

end QPainleve.ToricQConnection
