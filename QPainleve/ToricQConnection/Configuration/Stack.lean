/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import QPainleve.CategoryTheory.Sites.Torsor.LocalChart
public import QPainleve.CategoryTheory.Sites.Torsor.WithMap
public import QPainleve.Geometry.Toric.CharacterTorus.Center.Action
import QPainleve.Geometry.Toric.CharacterTorus.Center.Period
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Stack
public import TauCeti.LinearAlgebra.Orientation.IntersectionForm

/-!
# The fppf stack of toric configurations

A configuration is a torsor together with an equivariant map to the scheme of
admissible tuples. The action uses the determinant characters of the rays.
For the left action used by the sheaf API, the corresponding right torsor
has p · g = g⁻¹ • p. A chart arrow with parameter g therefore sends the
source origin to the target origin translated on the right by g. The
coordinates of the target tuple are multiplied by the boundary values of g.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Multiplicative
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.MonObj

namespace QPainleve.ToricQConnection

universe u

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local instance : AddGroup.FG (Module.Dual ℤ N) := by
  obtain ⟨b⟩ := ‹Nonempty (Module.Basis (Fin 2) ℤ N)›
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  exact Module.Finite.iff_addGroup_fg.mp inferInstance

/-- The diagonalizable group with the dual lattice as its characters. -/
abbrev configurationTorus (N : Type u) [AddCommGroup N] [Nonempty (Module.Basis (Fin 2) ℤ N)] :=
  groupScheme k (FGCommGrpCat.of (Multiplicative (Module.Dual ℤ N)))

/-- The sheaf of admissible tuples with its translation action. -/
abbrev configurationAction :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  (Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaMulActionSheaf.{u+1}
    (configurationTorus k N) (centerScheme k v d roots)

/-- The configuration stack over the big fppf site of the base. -/
abbrev configurationStack :
    LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+2} :=
  torsorWithMapPseudofunctor (configurationAction k o v d roots)

instance : (configurationStack k o v d roots).IsStack
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) := inferInstance

namespace configurationStack

variable {U : Over (Spec (CommRingCat.of k))}

/-- The configuration at a point of the atlas, with the trivial torsor. -/
def chart (x : U ⟶ centerScheme k v d roots) :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
    (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
    (configurationTorus k N) (centerScheme k v d roots) (op U)
  TorsorWithMap.trivial (configurationAction k o v d roots) (U := U) (e.symm x)

/-- Restricting a chart along a morphism agrees with the chart of the restricted point. -/
def chartOverMapPullbackIso {V : Over (Spec (CommRingCat.of k))}
    (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots) :
    chart k o v d roots (f ≫ x) ≅
      (TorsorWithMap.overMapPullback f).obj (chart k o v d roots x) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e (W : Over (Spec (CommRingCat.of k))) :=
    GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
      (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
      (configurationTorus k N) (centerScheme k v d roots) (op W)
  refine TorsorWithMap.trivialOverMapPullbackIso f ((e U).symm x) ((e V).symm (f ≫ x)) ?_
  apply (e V).injective
  dsimp only [e]
  rw [GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_map]
  simp

/-- Every configuration has an origin locally for the fppf topology. -/
theorem exists_covering_chart (A : TorsorWithMap (configurationAction k o v d roots) U) :
    ∃ S ∈ (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) U,
      ∀ ⦃V⦄ (f : V ⟶ U), S f → ∃ x : V ⟶ centerScheme k v d roots,
        Nonempty (chart k o v d roots x ≅ (TorsorWithMap.overMapPullback f).obj A) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  exact TorsorWithMap.exists_covering_trivial_iso_of_representable
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) A

/-- A morphism in the chart is precisely a translation taking one tuple to the other.
In particular its stabilizers are retained. -/
def chartHomEquiv (x y : U ⟶ centerScheme k v d roots) :
    (chart k o v d roots x ⟶ chart k o v d roots y) ≃
      { z : (Multiplicative (Module.Dual ℤ N) →* Γ(U.left, ⊤)ˣ) //
        ∀ i, z (ofAdd (o.intersectionForm (v i))) * (coordinatesEquiv k v d roots U x).val i =
          (coordinatesEquiv k v d roots U y).val i } := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  refine (TorsorWithMap.trivialHomTrivialEquivOfRepresentable.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) x y).trans ?_
  refine Equiv.subtypeEquiv
    (schemePointsAlgΓMulEquiv (FGCommGrpCat.of (Multiplicative (Module.Dual ℤ N))) U).toEquiv
    fun g ↦ ?_
  rw [← (coordinatesEquiv k v d roots U).injective.eq_iff, Subtype.ext_iff, funext_iff]
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = (coordinatesEquiv k v d roots U y).val i)
    (coordinatesEquiv_smul k v d roots o.intersectionForm.toAddMonoidHom g x i))

@[simp] theorem chartHomEquiv_id (x : U ⟶ centerScheme k v d roots) :
    (chartHomEquiv k o v d roots x x (𝟙 _)).val = 1 := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := schemePointsAlgΓMulEquiv (FGCommGrpCat.of (Multiplicative (Module.Dual ℤ N))) U
  change e (TorsorWithMap.trivialHomTrivialEquivOfRepresentable.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) x x (𝟙 _)).val = 1
  rw [TorsorWithMap.trivialHomTrivialEquivOfRepresentable_id, map_one]

@[simp] theorem chartHomEquiv_comp {x y z : U ⟶ centerScheme k v d roots}
    (f : chart k o v d roots x ⟶ chart k o v d roots y)
    (g : chart k o v d roots y ⟶ chart k o v d roots z) :
    (chartHomEquiv k o v d roots x z (f ≫ g)).val =
      (chartHomEquiv k o v d roots y z g).val * (chartHomEquiv k o v d roots x y f).val := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := schemePointsAlgΓMulEquiv (FGCommGrpCat.of (Multiplicative (Module.Dual ℤ N))) U
  let a := TorsorWithMap.trivialHomTrivialEquivOfRepresentable.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) (U := U)
  change e (a x z (f ≫ g)).val = e (a y z g).val * e (a x y f).val
  rw [← map_mul]
  exact congrArg e (TorsorWithMap.trivialHomTrivialEquivOfRepresentable_comp.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) (x := x) (y := y) (z := z) f g)

/-- Every arrow between points of the chart preserves the signed inverse periods. -/
theorem periodMap_eq_of_hom {x y : U ⟶ centerScheme k v d roots}
    (f : chart k o v d roots x ⟶ chart k o v d roots y) :
    SplitTorus.periodMap v (coordinatesEquiv k v d roots U x).val =
      SplitTorus.periodMap v (coordinatesEquiv k v d roots U y).val := by
  obtain ⟨z, hz⟩ := chartHomEquiv k o v d roots x y f
  apply CharacterTorus.periodMap_eq_of_translate v _ _
    (z.comp o.intersectionForm.toAddMonoidHom.toMultiplicative)
  intro i
  exact (mul_comm _ _).trans (hz i)

end configurationStack

end QPainleve.ToricQConnection
