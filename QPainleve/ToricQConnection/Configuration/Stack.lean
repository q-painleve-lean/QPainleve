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

/-- The character lattice of the configuration torus, bundled with finite generation. -/
abbrev configurationCharacters (N : Type u) [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] :=
  FGCommGrpCat.of (Multiplicative (Module.Dual ℤ N))

/-- The diagonalizable group with the dual lattice as its characters. -/
abbrev configurationTorus (N : Type u) [AddCommGroup N] [Nonempty (Module.Basis (Fin 2) ℤ N)] :=
  groupScheme k (configurationCharacters N)

/-- The sheaf of admissible tuples with its translation action. -/
abbrev configurationAction :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  (Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaMulActionSheaf.{u+1}
    (configurationTorus k N) (centerScheme k v d roots)

/-- The configuration stack over the big fppf site of the base. -/
abbrev configurationStack :
    LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+2} :=
  torsorWithMapPseudofunctor (configurationAction k o v d roots)

namespace configurationStack

variable {U : Over (Spec (CommRingCat.of k))}

/-- The configuration at a point of the atlas, with the trivial torsor. -/
@[expose] def chart (x : U ⟶ centerScheme k v d roots) :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
    (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
    (configurationTorus k N) (centerScheme k v d roots) (op U)
  TorsorWithMap.trivial (configurationAction k o v d roots) (U := U) (e.symm x)

private theorem restrict_chart_section {V : Over (Spec (CommRingCat.of k))}
    (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots) :
    letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let G := configurationTorus k N
    let X := centerScheme k v d roots
    let e (T : Over (Spec (CommRingCat.of k))) :=
      GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1} (J := J) G X (op T)
    (J.uliftYonedaMulActionSheaf.{u+1} G X).sheaf.obj.map f.op ((e U).symm x) =
      (e V).symm (f ≫ x) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  intro J G X e
  apply (e V).injective
  dsimp only [e]
  rw [GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_map]
  simp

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
  exact TorsorWithMap.trivialOverMapPullbackIso f ((e U).symm x) ((e V).symm (f ≫ x))
    (restrict_chart_section k o v d roots f x)

/-- The comparison preserves every torsor section, including the origin. -/
@[simp] theorem chartOverMapPullbackIso_hom_left_hom_hom_app
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots)
    (T : (Over V)ᵒᵖ)
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    (chartOverMapPullbackIso k o v d roots f x).hom.left.hom.hom.app T g = g := by
  unfold chartOverMapPullbackIso
  exact TorsorWithMap.trivialOverMapPullbackIso_hom_left_hom_hom_app _ _ _ _ _ _

/-- The inverse comparison preserves every torsor section, including the origin. -/
@[simp] theorem chartOverMapPullbackIso_inv_left_hom_hom_app
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots)
    (T : (Over V)ᵒᵖ)
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    (chartOverMapPullbackIso k o v d roots f x).inv.left.hom.hom.app T g = g := by
  unfold chartOverMapPullbackIso
  exact TorsorWithMap.trivialOverMapPullbackIso_inv_left_hom_hom_app _ _ _ _ _ _

/-- Every configuration has an origin locally for the fppf topology. -/
theorem exists_covering_chart (A : TorsorWithMap (configurationAction k o v d roots) U) :
    ∃ S ∈ (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) U,
      ∀ ⦃V⦄ (f : V ⟶ U), S f → ∃ x : V ⟶ centerScheme k v d roots,
        Nonempty (chart k o v d roots x ≅ (TorsorWithMap.overMapPullback f).obj A) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  exact TorsorWithMap.exists_covering_trivial_iso_of_representable.{u+1}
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
    (schemePointsAlgΓMulEquiv (configurationCharacters N) U).toEquiv
    fun g ↦ ?_
  rw [← (coordinatesEquiv k v d roots U).injective.eq_iff, Subtype.ext_iff, funext_iff]
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = (coordinatesEquiv k v d roots U y).val i)
    (coordinatesEquiv_smul k v d roots o.intersectionForm.toAddMonoidHom g x i))

/-- In left-action coordinates the source origin maps to the inverse of the
transporting character, including for a translation fixing all centers. -/
theorem chartHomEquiv_apply_one {x y : U ⟶ centerScheme k v d roots}
    (f : chart k o v d roots x ⟶ chart k o v d roots y) :
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let G := configurationTorus k N
    let eG := GrothendieckTopology.uliftYonedaGrpObjEquiv.{u+1} (J := J) G (op U)
    schemePointsAlgΓMulEquiv (configurationCharacters N) U
      (eG (f.left.hom.hom.app (op (Over.mk (𝟙 U)))
        (1 : (J.uliftYonedaGrp.{u+1}.obj G).obj.obj (op U)))) =
      (chartHomEquiv k o v d roots x y f).val⁻¹ := by
  intro J G eG
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := schemePointsAlgΓMulEquiv (configurationCharacters N) U
  exact (congrArg e (TorsorWithMap.trivialHomTrivialEquivOfRepresentable_apply_one.{u+1}
    J G (centerScheme k v d roots) (x := x) (y := y) f)).trans (map_inv e _)

@[simp] theorem chartHomEquiv_id (x : U ⟶ centerScheme k v d roots) :
    (chartHomEquiv k o v d roots x x (𝟙 _)).val = 1 := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := schemePointsAlgΓMulEquiv (configurationCharacters N) U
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
  let e := schemePointsAlgΓMulEquiv (configurationCharacters N) U
  let a := TorsorWithMap.trivialHomTrivialEquivOfRepresentable.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) (U := U)
  change e (a x z (f ≫ g)).val = e (a y z g).val * e (a x y f).val
  rw [← map_mul]
  exact congrArg e (TorsorWithMap.trivialHomTrivialEquivOfRepresentable_comp.{u+1}
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
    (centerScheme k v d roots) (x := x) (y := y) (z := z) f g)

/-- Pulling a chart arrow back along a change of base restricts every
value of its character by the induced map on global units. -/
@[simp] theorem chartHomEquiv_overMapPullback {V : Over (Spec (CommRingCat.of k))}
    (f : V ⟶ U) {x y : U ⟶ centerScheme k v d roots}
    (φ : chart k o v d roots x ⟶ chart k o v d roots y) (m : Multiplicative (Module.Dual ℤ N)) :
    (chartHomEquiv k o v d roots (f ≫ x) (f ≫ y)
      ((chartOverMapPullbackIso k o v d roots f x).hom ≫
        (TorsorWithMap.overMapPullback f).map φ ≫
        (chartOverMapPullbackIso k o v d roots f y).inv)).val m =
      Units.map f.left.appTop.hom ((chartHomEquiv k o v d roots x y φ).val m) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
  let G := configurationTorus k N
  let X := centerScheme k v d roots
  let L := configurationCharacters N
  refine (congrArg (fun g ↦ schemePointsAlgΓMulEquiv L V g m)
    (TorsorWithMap.trivialHomTrivialEquivOfRepresentable_pullback.{u+1}
      J G X f (x := x) (y := y) (restrict_chart_section k o v d roots f x)
        (restrict_chart_section k o v d roots f y) φ)).trans ?_
  rw [schemePointsAlgΓMulEquiv_precomp]
  rfl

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
