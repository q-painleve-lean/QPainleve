/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Ray.Evaluation
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Evaluation
public import QPainleve.ToricQConnection.Configuration.Total.Algebra

/-! # Flags on a single ray of an unpointed configuration

Every label supplies a normalized boundary section. When several labels
share the ray, use any of them to write the ordered flag equations.
The scalar of a successive factor is the ratio of its own evaluation to
that of the reference label.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (X : ∫ᶜ (configurationStack k o v d roots))

local notation "E" => rayEvaluation k o v d roots
local notation "C" => boundarySection k o v d roots
local notation "j" => inclusion k o v d roots

variable {w : N} {i a : I} (hi : v i = w) (ha : v a = w)

/-- Write a labeled section using the common weight line of its ray. -/
theorem rayEvaluation_inv_inclusion :
    (E X.fiber w i hi).inv ≫ j X (o.intersectionForm w) = C X i := by
  subst w
  erw [rayEvaluation_rfl]
  exact (boundarySection_eq k o v d roots X i).symm

/-- Each reference section is the section of a second label multiplied
by the ratio of the second center to the first. -/
theorem boundarySection_eq_ratio :
    C X i =
      globalSectionsSmul _ ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w a ha)) ≫ C X a := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi,
    ← rayEvaluation_inv_inclusion k o v d roots X ha,
    globalSectionsSmul_relativeUnit_comp_inv_assoc]

/-- Proportionality of normalized sections detects the relative unit, including
over nonreduced bases. Taking the unit equal to one tests coincidence of centers. -/
theorem boundarySection_eq_smul_iff (u : Γ(X.base.left, ⊤)ˣ) :
    C X i = globalSectionsSmul _ ↑u ≫ C X a ↔
      relativeUnit (E X.fiber w i hi) (E X.fiber w a ha) = u := by
  have H (Z : X.base.left.Modules) (s : 𝟙_ X.base.left.Modules ⟶ Z)
      (hs : IsSplitMono s) : Mono s := by infer_instance
  have hm : Mono (C X a) := H _ _ (boundarySection_isSplitMono k o v d roots X a)
  erw [boundarySection_eq_ratio k o v d roots X hi ha, cancel_mono (C X a)]
  exact ⟨fun h ↦ Units.ext (globalSectionsSmul_injective _ h),
    fun h ↦ congrArg (fun z : Γ(X.base.left, ⊤)ˣ ↦
      globalSectionsSmul (𝟙_ X.base.left.Modules) ↑z) h⟩

variable (W : CategoryTheory.Mod X.base.left.Modules (integralAlgebraAt k o v d roots X).X)
    (U V : Subobject W.X)

/-- The scalar relation for one label in a chosen normalization is precisely
the lowering equation on the entire weight line. -/
theorem boundarySection_factors_iff :
    V.Factors (U.arrow ≫ (Action.operator W (C X i) -
      W.X.globalSectionsSmul ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w a ha)))) ↔
    V.Factors (Action.evaluationDifference W (j X (o.intersectionForm w)) U
      (E X.fiber w a ha).hom) := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi]
  exact Action.factors_relativeUnit_iff W _ _ U V _

/-- Any two reference labels select exactly the same flags on the given
ordered list of labels, including on the collision locus. -/
theorem isScalarFlag_boundarySection_iff {n : ℕ} (b : Fin n → I)
    (hb : ∀ l, v (b l) = w) (r : Fin n → ℕ) (P : Fin (n + 1) → Subobject W.X) :
    IsScalarFlag (Action.operator W (C X i))
      (fun l ↦ ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w (b l) (hb l)))) r U V P ↔
    IsScalarFlag (Action.operator W (C X a))
      (fun l ↦ ↑(relativeUnit (E X.fiber w a ha) (E X.fiber w (b l) (hb l)))) r U V P := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi,
    ← rayEvaluation_inv_inclusion k o v d roots X ha]
  exact isScalarFlag_relativeUnit_iff W _ _ (fun l ↦ E X.fiber w (b l) (hb l)) r U V P _

end QPainleve.ToricQConnection.configurationStack
