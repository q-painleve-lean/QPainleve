/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Inertia.Basic
public import QPainleve.LinearAlgebra.Orientation.Quotient
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic

/-! # Cyclic inertia in determinant coordinates -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open TauCeti DiagonalizableGroup
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.MonObj

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U V : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)
    (i : I) {w : N} (hw : o.intersectionForm (v i) w = 1)

local notation "n" => Int.natAbs (Finset.univ.gcd (Orientation.intersectionForm o (v i) ∘ v))
local notation "Q" => N ⧸ LinearMap.range (Fintype.linearCombination ℤ v)

local instance finiteCyclicLattice : Module.Finite ℤ N :=
  Module.Finite.of_basis (Classical.choice ‹Nonempty (Module.Basis (Fin 2) ℤ N)›)

/-- An oriented complement of a labelled vector gives a generator of the
charge quotient, hence a coordinate on inertia with values in roots of unity.
The formula also covers modulus zero and multiple roots. -/
def inertiaRootEquiv : Aut A ≃* rootsOfUnity n Γ(U.left, ⊤) :=
  (((inertiaEquiv k o v d roots A).symm.trans
    (schemePointsAlgΓMulEquiv (inertiaCharacters v) U)).trans
    (o.quotientEquivZMod v i hw).toAddEquiv.toMultiplicative.monoidHomCongrLeft).trans
    (RootsOfUnityGroup.characterMulEquivRootsOfUnity _)

/-- The root coordinate evaluates the character at the class of the complement. -/
theorem inertiaRootEquiv_apply (a : Aut A) :
    (inertiaRootEquiv k o v d roots A i hw a : Γ(U.left, ⊤)ˣ) =
      schemePointsAlgΓMulEquiv (inertiaCharacters v) U
        ((inertiaEquiv k o v d roots A).symm a)
        (ofAdd (Submodule.Quotient.mk w : Q)) := by
  have he : (o.quotientEquivZMod v i hw).symm 1 = (Submodule.Quotient.mk w : Q) := by
    simpa only [Int.cast_one, one_smul] using o.quotientEquivZMod_symm_intCast v i hw 1
  apply Units.ext
  rw [inertiaRootEquiv, MulEquiv.trans_apply, RootsOfUnityGroup.characterMulEquivRootsOfUnity_apply,
    ← he]
  rfl

/-- Evaluation on a lattice vector raises the root coordinate to its determinant degree. -/
theorem inertiaRootEquiv_eval (a : Aut A) (x : N) :
    schemePointsAlgΓMulEquiv (inertiaCharacters v) U
      ((inertiaEquiv k o v d roots A).symm a) (ofAdd (Submodule.Quotient.mk x : Q)) =
      (inertiaRootEquiv k o v d roots A i hw a : Γ(U.left, ⊤)ˣ) ^ o.intersectionForm (v i) x := by
  have he := o.quotientEquivZMod_symm_intCast v i hw (o.intersectionForm (v i) x)
  rw [← o.quotientEquivZMod_mk v i hw x, LinearEquiv.symm_apply_apply] at he
  have hs : ofAdd (Submodule.Quotient.mk x : Q) =
      ofAdd (Submodule.Quotient.mk w : Q) ^ o.intersectionForm (v i) x := by
    rw [← ofAdd_zsmul, he]
    rfl
  rw [inertiaRootEquiv_apply]
  erw [hs, map_zpow]
  rfl

/-- The automorphism attached to a root acts on each lattice vector by its
determinant power, including over a nonreduced base. -/
@[simp] theorem inertiaRootEquiv_symm_eval (ζ : rootsOfUnity n Γ(U.left, ⊤)) (x : N) :
    schemePointsAlgΓMulEquiv (inertiaCharacters v) U
      ((inertiaEquiv k o v d roots A).symm ((inertiaRootEquiv k o v d roots A i hw).symm ζ))
      (ofAdd (Submodule.Quotient.mk x : Q)) =
      (ζ : Γ(U.left, ⊤)ˣ) ^ o.intersectionForm (v i) x := by
  rw [inertiaRootEquiv_eval k o v d roots A i hw, MulEquiv.apply_symm_apply]

/-- Different complements give the same isomorphism. -/
theorem inertiaRootEquiv_eq {w' : N} (hw' : o.intersectionForm (v i) w' = 1) :
    inertiaRootEquiv k o v d roots A i hw = inertiaRootEquiv k o v d roots A i hw' := by
  have he : (Submodule.Quotient.mk w : Q) = Submodule.Quotient.mk w' := by
    apply (o.quotientEquivZMod v i hw).injective
    simp only [Orientation.quotientEquivZMod_mk, hw, hw']
  apply MulEquiv.ext
  intro a
  apply Subtype.ext
  rw [inertiaRootEquiv_apply, inertiaRootEquiv_apply, he]

/-- Pulling an automorphism back pulls its root of unity back as a global unit. -/
@[simp] theorem inertiaRootEquiv_pullback (f : V ⟶ U) (a : Aut A) :
    (inertiaRootEquiv k o v d roots ((TorsorWithMap.overMapPullback f).obj A) i hw
      ((TorsorWithMap.overMapPullback f).mapAut A a) : Γ(V.left, ⊤)ˣ) =
      Units.map f.left.appTop.hom.toMonoidHom (inertiaRootEquiv k o v d roots A i hw a).val := by
  obtain ⟨p, rfl⟩ := (inertiaEquiv k o v d roots A).surjective a
  rw [inertiaEquiv_pullback, inertiaRootEquiv_apply, inertiaRootEquiv_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, schemePointsAlgΓMulEquiv_precomp]
  rfl

end QPainleve.ToricQConnection.configurationStack
