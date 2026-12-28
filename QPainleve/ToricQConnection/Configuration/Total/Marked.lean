/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Algebra

/-!
# Recovering configuration arrows from normalized boundary sections

On a proposed torsor arrow matching the normal periods, preservation of
the marked sections of the integral algebras detects the equation on
the equivariant center maps. The periods need not be distinct.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

open QPainleve.IntegralTorus Module

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology

variable {U V : Over (Spec (CommRingCat.of k))}
    (B : TorsorWithMap (configurationAction k o v d roots) V)
    (A : TorsorWithMap (configurationAction k o v d roots) U)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq

local notation "q" => normalPeriod k o v d roots
local notation "ev" => boundaryEvaluation k o v d roots

local notation "bN" => Nonempty.some (inferInstance : Nonempty (Module.Basis (Fin 2) ℤ N))
local instance : Module.Free ℤ N := Module.Free.of_basis bN
local notation "hRank" => Module.Basis.finrank_eq_of_fin bN

variable (a : V ⟶ U)

local notation "C" => boundarySection k o v d roots
local notation "F" => pullback a.left

/-- Among torsor arrows matching the normal periods, the configuration arrows
are exactly those whose algebra comparison preserves the marked sections. -/
theorem boundarySection_comparison_iff
    (t : B.left ⟶ (Sheaf.Torsor.overMapPullback a).obj A.left)
    (hq : a.left.appTop ↑(q A) = ↑(q B)) :
    (∀ i, C ⟨V, B⟩ i ≫ (comparison o hRank χ hJ hZ a t hq).hom =
        Functor.LaxMonoidal.ε F ≫ (F).map (C ⟨U, A⟩ i)) ↔
      t.hom ≫ ((TorsorWithMap.overMapPullback a).obj A).hom.hom = B.hom.hom := by
  refine Iff.trans ?_ (pullback_boundaryEvaluation_iff k o v d roots A a B t)
  refine forall_congr' fun i ↦ ?_
  have h := normalized_comparison_iff o hRank χ hJ hZ a t hq
    (o.intersectionForm (v i)) (ev A i) (ev B i)
  erw [normalized_def, normalized_def, WeightEvaluation.weightsMap_hom_app, Category.assoc] at h
  erw [boundarySection_eq, boundarySection_eq]
  exact h

/-- The arrows over a fixed map of schemes, given solely by a torsor
arrow, equality of normal periods and the normalized section equations. -/
def markedHomEquiv :
    (B ⟶ (TorsorWithMap.overMapPullback a).obj A) ≃
      { g : B.left ⟶ (Sheaf.Torsor.overMapPullback a).obj A.left //
        ∃ h : a.left.appTop ↑(q A) = ↑(q B),
          ∀ i, C ⟨V, B⟩ i ≫ (comparison o hRank χ hJ hZ a g h).hom =
            Functor.LaxMonoidal.ε F ≫ (F).map (C ⟨U, A⟩ i) } where
  toFun g := by
    let h := normalPeriod_map k o v d roots (X := ⟨V, B⟩) (Y := ⟨U, A⟩) ⟨a, g⟩
    exact ⟨g.left, h, (boundarySection_comparison_iff k o v d roots
      B A a g.left h).mpr (TorsorWithMap.left_hom_comp_hom_hom g)⟩
  invFun g := CostructuredArrow.homMk g.val (by
    obtain ⟨h, hg⟩ := g.property
    exact hom_ext ((boundarySection_comparison_iff k o v d roots
      B A a g.val h).mp hg))
  left_inv _ := CostructuredArrow.hom_ext _ _ rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem markedHomEquiv_apply_coe
    (g : B ⟶ (TorsorWithMap.overMapPullback a).obj A) :
    (markedHomEquiv k o v d roots B A a g).val = g.left := by
  rw [markedHomEquiv]
  rfl

@[simp] theorem markedHomEquiv_symm_apply_left (g) :
    ((markedHomEquiv k o v d roots B A a).symm g).left = g.val := by
  rw [markedHomEquiv]
  rfl

end QPainleve.ToricQConnection.configurationStack
