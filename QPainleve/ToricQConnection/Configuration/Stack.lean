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
public import QPainleve.LinearAlgebra.Basis.Nonempty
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
  have := Module.Free.of_nonempty_basis (Fin 2) (R := ℤ) (M := N)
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
def chart (x : U ⟶ centerScheme k v d roots) :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let e := GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
    (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
    (configurationTorus k N) (centerScheme k v d roots) (op U)
  TorsorWithMap.trivial (configurationAction k o v d roots) (U := U) (e.symm x)

/-- The sections of the chart torsor are the points of the configuration torus. -/
def chartSectionEquiv (x : U ⟶ centerScheme k v d roots) (T : (Over U)ᵒᵖ) :
    (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left) ≃
        (chart k o v d roots x).left.sheaf.obj.obj T :=
  Equiv.refl _

/-- Restricting a chart section restricts its torus point. -/
@[simp] theorem chartSectionEquiv_map (x : U ⟶ centerScheme k v d roots)
    {T T' : (Over U)ᵒᵖ} (f : T ⟶ T')
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    (chart k o v d roots x).left.sheaf.obj.map f
      (chartSectionEquiv k o v d roots x T g) =
        chartSectionEquiv k o v d roots x T'
          ((((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
            (configurationTorus k N)).obj.map f.unop.left.op g) := by
  rfl

/-- Left multiplication of torus points translates the corresponding chart section. -/
@[simp] theorem chartSectionEquiv_mul (x : U ⟶ centerScheme k v d roots)
    (T : (Over U)ᵒᵖ)
    (g h : ((((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).over U).obj.obj T) :
    chartSectionEquiv k o v d roots x T (g * h) =
      g • chartSectionEquiv k o v d roots x T h := by
  let G := ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)
  exact (Sheaf.Torsor.trivial_smul (G := G.over U) (U := T) g h).symm

/-- In this trivialization the map to the center scheme is the orbit map. -/
@[simp] theorem chart_hom_app (x : U ⟶ centerScheme k v d roots) (T : (Over U)ᵒᵖ)
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let e := GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
      (J := J) (configurationTorus k N) (centerScheme k v d roots) (op U)
    (chart k o v d roots x).hom.hom.hom.app T (chartSectionEquiv k o v d roots x T g) =
      g • (configurationAction k o v d roots).sheaf.obj.map T.unop.hom.op (e.symm x) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  intro J e
  exact TorsorWithMap.trivial_hom_hom_hom_app (X := configurationAction k o v d roots)
    (e.symm x) T g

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
    (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_symm_map.{u+1}
      (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))) _ _ f x)

private theorem chart_eqToHom {x y : U ⟶ centerScheme k v d roots} (h : x = y) :
    letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
    let e := GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{u+1}
      (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
      (configurationTorus k N) (centerScheme k v d roots) (op U)
    eqToHom (congrArg (chart k o v d roots) h) =
      TorsorWithMap.trivialHom (X := configurationAction k o v d roots)
        (U := U) (x := e.symm x) (y := e.symm y) 1 (by rw [one_smul, h]) := by
  subst y
  intro e
  exact (TorsorWithMap.trivialHom_one (X := configurationAction k o v d roots)
    (U := U) (e.symm x)).symm

/-- Comparison with the chart of the identity restriction. -/
theorem chartOverMapPullbackIso_id (x : U ⟶ centerScheme k v d roots) :
    (chartOverMapPullbackIso k o v d roots (𝟙 U) x).hom ≫
      (TorsorWithMap.overMapPullbackId (configurationAction k o v d roots) U).hom.app
        (chart k o v d roots x) =
      eqToHom (congrArg (chart k o v d roots) (Category.id_comp x)) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  rw [chart_eqToHom k o v d roots (Category.id_comp x)]
  exact TorsorWithMap.trivialOverMapPullbackIso_hom_comp_overMapPullbackId_hom_app
    (X := configurationAction k o v d roots) (U := U) _ _
    (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_symm_map.{u+1}
      (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))) _ _ (𝟙 U) x)

/-- One restriction along a composite agrees with the two successive comparisons. -/
theorem chartOverMapPullbackIso_comp {V W : Over (Spec (CommRingCat.of k))}
    (a : V ⟶ U) (b : W ⟶ V) (x : U ⟶ centerScheme k v d roots) :
    (chartOverMapPullbackIso k o v d roots (b ≫ a) x).hom ≫
      (TorsorWithMap.overMapPullbackCompSymm (configurationAction k o v d roots)
        a b (b ≫ a) rfl).hom.app (chart k o v d roots x) =
      eqToHom (congrArg (chart k o v d roots) (Category.assoc b a x)) ≫
        (chartOverMapPullbackIso k o v d roots b (a ≫ x)).hom ≫
        (TorsorWithMap.overMapPullback b).map (chartOverMapPullbackIso k o v d roots a x).hom := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  let H {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) (y : T ⟶ centerScheme k v d roots) :=
    GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_symm_map.{u+1}
      (J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (configurationTorus k N)
      (centerScheme k v d roots) f y
  rw [chart_eqToHom k o v d roots (Category.assoc b a x)]
  exact TorsorWithMap.trivialOverMapPullbackIso_hom_comp_overMapPullbackCompSymm_hom_app
    (X := configurationAction k o v d roots) a b _ _ _ _
    (H a x) (H (b ≫ a) x) (H b (a ≫ x))


/-- The comparison preserves every torsor section, including the origin. -/
@[simp] theorem chartOverMapPullbackIso_hom_left_hom_hom_app
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots)
    (T : (Over V)ᵒᵖ)
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    (chartOverMapPullbackIso k o v d roots f x).hom.left.hom.hom.app T
      (chartSectionEquiv k o v d roots (f ≫ x) T g) =
        chartSectionEquiv k o v d roots x (op ((Over.map f).obj T.unop)) g := by
  unfold chartSectionEquiv chartOverMapPullbackIso
  exact TorsorWithMap.trivialOverMapPullbackIso_hom_left_hom_hom_app _ _ _ _ _ _

/-- The inverse comparison preserves every torsor section, including the origin. -/
-- Apply the comparison before simp reduces the underlying object of Over.map.
@[simp↓] theorem chartOverMapPullbackIso_inv_left_hom_hom_app
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ U) (x : U ⟶ centerScheme k v d roots)
    (T : (Over V)ᵒᵖ)
    (g : (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (configurationTorus k N)).obj.obj (op T.unop.left)) :
    (chartOverMapPullbackIso k o v d roots f x).inv.left.hom.hom.app T
      (chartSectionEquiv k o v d roots x (op ((Over.map f).obj T.unop)) g) =
        chartSectionEquiv k o v d roots (f ≫ x) T g := by
  unfold chartSectionEquiv chartOverMapPullbackIso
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

/-- In local chart coordinates the arrow built from a character acts by
right multiplication by the restricted inverse character. -/
@[simp] theorem chartHomEquiv_symm_apply_left_hom_hom_app
    {x y : U ⟶ centerScheme k v d roots}
    (z : { z : (Multiplicative (Module.Dual ℤ N) →* Γ(U.left, ⊤)ˣ) //
      ∀ i, z (ofAdd (o.intersectionForm (v i))) * (coordinatesEquiv k v d roots U x).val i =
        (coordinatesEquiv k v d roots U y).val i }) (T : (Over U)ᵒᵖ) :
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let G := configurationTorus k N
    let eG := GrothendieckTopology.uliftYonedaGrpObjEquiv.{u+1} (J := J) G (op U)
    let e := schemePointsAlgΓMulEquiv (configurationCharacters N) U
    ∀ g : (J.uliftYonedaGrp.{u+1}.obj G).obj.obj (op T.unop.left),
      ((chartHomEquiv k o v d roots x y).symm z).left.hom.hom.app T
          (chartSectionEquiv k o v d roots x T g) =
        chartSectionEquiv k o v d roots y T
          (g * (J.uliftYonedaGrp.{u+1}.obj G).obj.map T.unop.hom.op
            (eG.symm (e.symm z.val))⁻¹) := by
  intro J G eG e g
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  change ((TorsorWithMap.trivialHomTrivialEquivOfRepresentable.{u+1} J G
    (centerScheme k v d roots) x y).symm _).left.hom.hom.app T g = _
  rw [TorsorWithMap.trivialHomTrivialEquivOfRepresentable_symm_apply_left_hom_hom_app]
  rfl

/-- In left-action coordinates the source origin maps to the inverse of the
transporting character, including for a translation fixing all centers. -/
theorem chartHomEquiv_apply_one {x y : U ⟶ centerScheme k v d roots}
    (f : chart k o v d roots x ⟶ chart k o v d roots y) :
    let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
    let G := configurationTorus k N
    let eG := GrothendieckTopology.uliftYonedaGrpObjEquiv.{u+1} (J := J) G (op U)
    schemePointsAlgΓMulEquiv (configurationCharacters N) U
      (eG ((chartSectionEquiv k o v d roots y (op (Over.mk (𝟙 U)))).symm
        (f.left.hom.hom.app (op (Over.mk (𝟙 U)))
          (chartSectionEquiv k o v d roots x (op (Over.mk (𝟙 U))) 1)))) =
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
      J G X f (x := x) (y := y) φ)).trans ?_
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
