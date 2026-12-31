/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Torsor.Stabilizer
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Center.Stabilizer
public import QPainleve.ToricQConnection.Configuration.Evaluation
import QPainleve.LinearAlgebra.Basis.Finrank
import QPainleve.LinearAlgebra.Orientation.IntersectionForm

/-! # The common stabilizer of the configuration stack -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology
open scoped CategoryTheory.MonObj

universe u

namespace QPainleve.ToricQConnection.configurationStack

section

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    (v : I → N)

variable [Module.Finite ℤ N]

local notation "Q" => N ⧸ LinearMap.range (Fintype.linearCombination ℤ v)

/-- Character group of the diagonalizable group fixing a configuration. -/
abbrev inertiaCharacters : FGCommGrpCat.{u} :=
  letI : AddGroup.FG (Q) := Module.Finite.iff_addGroup_fg.mp inferInstance
  FGCommGrpCat.of (Multiplicative (Q))

/-- The diagonalizable group with characters the lattice modulo the labelled rays. -/
abbrev inertiaGroup := groupScheme k (inertiaCharacters v)

end

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

local notation "B" => Spec (CommRingCat.of k)
local notation "G" => configurationGroupSheaf k N
local notation "D" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "Ω" => configurationAction k o v d roots
local notation "β" i:arg => ofAdd (Orientation.intersectionForm o (v i))
local notation "φ" i:arg => WeightEvaluation.character D fppfTopology_le_fpqcTopology (β i)

private theorem smul_eq_iff (T : (Over B)ᵒᵖ) (g : (G).obj.obj T)
    (x : (Ω).sheaf.obj.obj T) :
    g • x = x ↔ ∀ i, (φ i).hom.app T g = 1 := by
  obtain ⟨T⟩ := T
  rw [← (sectionCoordinates k o v d roots (op T)).injective.eq_iff, Subtype.ext_iff,
    funext_iff]
  exact forall_congr' fun i ↦ by
    rw [sectionCoordinates_smul, mul_eq_right]
    exact (WeightEvaluation.character_eq_one_iff _ _ _ _ _).symm

/-- Points of the configuration torus in the coordinates given by
the determinant pairing, without a choice of basis. -/
def determinantCoordinates (U : Over B) :
    (G).obj.obj (op U) ≃* (Multiplicative N →* Γ(U.left, ⊤)ˣ) :=
  letI : Module.Free ℤ N :=
    Module.Free.of_basis (Classical.choice ‹Nonempty (Module.Basis (Fin 2) ℤ N)›)
  let e := o.intersectionFormEquiv (Module.finrank_eq_of_nonempty_basis_fin ℤ N 2)
  ((uliftYonedaGrpObjEquiv (J := fppfTopology.over B) (configurationTorus k N) (op U)).trans
    (schemePointsAlgΓMulEquiv (configurationCharacters N) U)).trans
    e.symm.toAddEquiv.toMultiplicative.monoidHomCongrLeft

@[simp] theorem determinantCoordinates_apply (g : (G).obj.obj (op U)) (n : N) :
    determinantCoordinates k o U g (ofAdd n) = (D).eval U g (ofAdd (o.intersectionForm n)) := by
  let : Module.Free ℤ N :=
    Module.Free.of_basis (Classical.choice ‹Nonempty (Module.Basis (Fin 2) ℤ N)›)
  rw [diagonalizableWeightEvaluation_eval]
  erw [← Orientation.intersectionFormEquiv_apply o
    (Module.finrank_eq_of_nonempty_basis_fin ℤ N 2) n]
  rfl

local notation "Q" => N ⧸ LinearMap.range (Fintype.linearCombination ℤ v)

/-- The subgroup of all sections annihilated by every boundary character. -/
abbrev boundaryKernel (U : Over B) : Subgroup ((G).obj.obj (op U)) :=
  ⨅ i, ((φ i).hom.app (op U)).hom.ker

local notation "K" T:arg => boundaryKernel k o v T

omit [Fintype I] in
/-- Membership in the boundary kernel means that every labelled ray has
trivial determinant coordinate. -/
theorem mem_boundaryKernel_iff (g : (G).obj.obj (op U)) :
    g ∈ K U ↔ ∀ i, determinantCoordinates k o U g (ofAdd (v i)) = 1 := by
  rw [boundaryKernel, Subgroup.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [determinantCoordinates_apply]
  exact WeightEvaluation.character_eq_one_iff _ _ _ _ _

/-- An acting section fixes a configuration precisely when it belongs to
the common boundary kernel. -/
theorem smul_eq_self_iff_mem_boundaryKernel (g : (G).obj.obj (op U))
    (x : (Ω).sheaf.obj.obj (op U)) : g • x = x ↔ g ∈ K U := by
  rw [smul_eq_iff, boundaryKernel, Subgroup.mem_iInf]
  exact forall_congr' fun _ ↦ MonoidHom.mem_ker.symm

local instance finiteInertiaLattice : Module.Finite ℤ N :=
  Module.Finite.of_basis (Classical.choice ‹Nonempty (Module.Basis (Fin 2) ℤ N)›)

/-- Identify the points of the diagonalizable group with the common
kernel of the characters by which the torus acts on the centers. -/
def inertiaPointsEquiv (U : Over B) : (U ⟶ (inertiaGroup k v).X) ≃* K U :=
  (schemePointsAlgΓMulEquiv (inertiaCharacters v) U).trans
    (CharacterTorus.stabilizerEquiv v (determinantCoordinates k o U) (K U)
      (mem_boundaryKernel_iff k o v)).symm

/-- Evaluation on a lattice vector is evaluation of the inertia point
at its class in the quotient. -/
@[simp↓] theorem inertiaPointsEquiv_eval (p : U ⟶ (inertiaGroup k v).X) (n : N) :
    (D).eval U (inertiaPointsEquiv k o v U p).val (ofAdd (o.intersectionForm n)) =
      schemePointsAlgΓMulEquiv (inertiaCharacters v) U p
        (ofAdd (Submodule.Quotient.mk n : Q)) := by
  rw [← determinantCoordinates_apply]
  exact CharacterTorus.stabilizerEquiv_symm_apply v (determinantCoordinates k o U) (K U)
    (mem_boundaryKernel_iff k o v) _ n

variable {V : Over (Spec (CommRingCat.of k))}

/-- Pullback of a stabilizing section in the ambient torus. -/
@[simp] theorem inertiaPointsEquiv_map (a : V ⟶ U) (p : U ⟶ (inertiaGroup k v).X) :
    (G).obj.map a.op (inertiaPointsEquiv k o v U p).val =
      (inertiaPointsEquiv k o v V (a ≫ p)).val := by
  apply (determinantCoordinates k o V).injective
  apply MonoidHom.ext
  intro m
  obtain ⟨n, rfl⟩ := ofAdd.surjective m
  erw [determinantCoordinates_apply, determinantCoordinates_apply, (D).naturality,
    inertiaPointsEquiv_eval, inertiaPointsEquiv_eval, schemePointsAlgΓMulEquiv_precomp]
  rfl

/-- Inertia at any configuration, in the right torsor convention. A point
acts by its inverse for the left action on the underlying sheaf. -/
def inertiaEquiv : (U ⟶ (inertiaGroup k v).X) ≃* Aut A :=
  ((MulEquiv.inv _).trans (inertiaPointsEquiv k o v U)).trans
    (TorsorWithMap.stabilizerEquiv (fun i ↦ φ i) (smul_eq_iff k o v d roots) A)

/-- Translation on the underlying torsor, in the left sheaf convention. -/
@[simp] theorem inertiaEquiv_left (p : U ⟶ (inertiaGroup k v).X) :
    (inertiaEquiv k o v d roots A p).asIso.hom.left =
      A.left.translationHom ((Sheaf.overSectionsMulEquiv G U).symm
        (inertiaPointsEquiv k o v U p⁻¹).val) :=
  TorsorWithMap.stabilizerEquiv_left _ _ A _

/-- All configuration arrows commute with the action of inertia. -/
theorem inertiaEquiv_naturality {A A' : TorsorWithMap (Ω) U} (a : A ⟶ A')
    (p : U ⟶ (inertiaGroup k v).X) :
    (inertiaEquiv k o v d roots A p).asIso.hom ≫ a =
      a ≫ (inertiaEquiv k o v d roots A' p).asIso.hom :=
  TorsorWithMap.stabilizerEquiv_naturality _ _ A a _

/-- The diagonalizable group represents the automorphisms over every
test scheme, compatibly with restriction. -/
@[simp] theorem inertiaEquiv_pullback (a : V ⟶ U) (p : U ⟶ (inertiaGroup k v).X) :
    (TorsorWithMap.overMapPullback a).mapAut A (inertiaEquiv k o v d roots A p) =
      inertiaEquiv k o v d roots ((TorsorWithMap.overMapPullback a).obj A) (a ≫ p) := by
  refine TorsorWithMap.mapAut_stabilizerEquiv (fun i ↦ φ i) (smul_eq_iff k o v d roots)
    A a (inertiaPointsEquiv k o v U p⁻¹) (inertiaPointsEquiv k o v V (a ≫ p)⁻¹) ?_
  rw [inertiaPointsEquiv_map, GrpObj.comp_inv]

/-- The parameter of a chart automorphism agrees with its inertia point
at every determinant character. In particular there is no inversion of
the parameter in the right torsor coordinates. -/
@[simp] theorem chartHomEquiv_inertiaEquiv (x : U ⟶ centerScheme k v d roots)
    (p : U ⟶ (inertiaGroup k v).X) (n : N) :
    (chartHomEquiv k o v d roots x x
      (inertiaEquiv k o v d roots (chart k o v d roots x) p).asIso.hom).val
        (ofAdd (o.intersectionForm n)) =
      schemePointsAlgΓMulEquiv (inertiaCharacters v) U p
        (ofAdd (Submodule.Quotient.mk n : Q)) := by
  let T := op (Over.mk (𝟙 U))
  let a := (inertiaEquiv k o v d roots (chart k o v d roots x) p).asIso.hom
  let E := chartSectionEquiv k o v d roots x T
  have ha : a.left.hom.hom.app T (E 1) = E (inertiaPointsEquiv k o v U p⁻¹).val := by
    let g := (inertiaPointsEquiv k o v U p⁻¹).val
    have hg : GrpCat.sectionsπMonoidHom ((G).over U).obj T
        ((Sheaf.overSectionsMulEquiv G U).symm g) = g :=
      (Sheaf.overSectionsMulEquiv_apply G U _).symm.trans
        ((Sheaf.overSectionsMulEquiv G U).apply_symm_apply g)
    dsimp only [a]
    rw [inertiaEquiv_left, Sheaf.Torsor.translationHom_hom_app, hg]
    exact (chartSectionEquiv_mul k o v d roots x T g 1).symm.trans (congrArg E (mul_one g))
  have he : (D).eval U (E.symm (a.left.hom.hom.app T (E 1))) =
    (chartHomEquiv k o v d roots x x a).val⁻¹ := by
    rw [diagonalizableWeightEvaluation_eval]
    exact chartHomEquiv_apply_one k o v d roots a
  rw [ha, Equiv.symm_apply_apply, map_inv, Subgroup.coe_inv, map_inv] at he
  have he' := DFunLike.congr_fun he (ofAdd (o.intersectionForm n))
  erw [inv_apply, inv_apply, inv_inj, inertiaPointsEquiv_eval] at he'
  exact he'.symm

end QPainleve.ToricQConnection.configurationStack
