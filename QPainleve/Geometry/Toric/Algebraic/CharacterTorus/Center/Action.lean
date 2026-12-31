/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.GroupTheory.GroupAction.SubMulAction
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.TorusLocalization
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Translation on the scheme of admissible centers

The period restrictions depend only on relations among the rays. A translation
through any additive map on the ray lattice therefore preserves the admissible
locus. We construct its action on the representing scheme from the action on
points of arbitrary test schemes.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Multiplicative
open TauCeti DiagonalizableGroup SplitTorus

namespace QPainleve.CharacterTorus.Period

universe u

variable (k : Type u) [CommRing k] {I : Type u} {N : Type*} [Fintype I] [AddCommGroup N] (v : I → N)
variable (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

/-- The affine scheme of admissible labeled centers over the coefficient ring. -/
abbrev centerScheme : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (CenterRing k v d roots))).asOver (Spec (CommRingCat.of k))

/-- Admissible tuples of global units on a test scheme. -/
private def centerPresheaf : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type u where
  obj T := { t : I → Γ(T.unop.left, ⊤)ˣ // Admissible d roots (periodMap v t) }
  map f := ↾fun t ↦ ⟨fun i ↦ Units.map f.unop.left.appTop.hom (t.val i), by
    rw [periodMap_map]
    exact t.property.map _⟩
  map_id T := by
    ext t i
    simp
  map_comp f g := by
    ext t i
    simp
    rfl

/-- A point of the center scheme amounts to an admissible tuple, also on
nonaffine test schemes. -/
private def centerRepresentation : (centerPresheaf k v d roots).RepresentableBy
    (centerScheme k v d roots) where
  homEquiv {T} := (schemePointsAlgΓEquiv (CenterRing k v d roots) T).trans
    (centerPointsEquiv k v d roots)
  homEquiv_comp {T U} f x := by
    refine (congrArg (centerPointsEquiv k v d roots)
      (schemePointsAlgΓEquiv_precomp (CenterRing k v d roots) f x)).trans ?_
    apply Subtype.ext
    funext i
    change (centerPointsEquiv k v d roots _).val i =
      Units.map ((algΓ (CommRingCat.of k)).map f).unop.hom.toMonoidHom
      ((centerPointsEquiv k v d roots (schemePointsAlgΓEquiv (CenterRing k v d roots) U x)).val i)
    rw [centerPointsEquiv_apply, centerPointsEquiv_apply]
    rfl

variable {M : Type u} [AddCommGroup M] [AddGroup.FG M] (β : N →+ M)

open scoped CategoryTheory.MonObj

local notation "G" => FGCommGrpCat.of (Multiplicative M)

/-- Translation of an admissible tuple by a point of the diagonalizable group. -/
@[instance_reducible]
private def centerTranslation (U : Over (Spec (CommRingCat.of k))) :
    MulAction (U ⟶ (groupScheme k G).X) ((centerPresheaf k v d roots).obj (op U)) := by
  let weight := β.comp (Fintype.linearCombination ℤ v).range.subtype.toAddMonoidHom
  let restrict := (MonoidHom.compHom' weight.toMultiplicative).comp
    (schemePointsAlgΓMulEquiv G U).toMonoidHom
  letI := MulAction.compHom (I → Γ(U.left, ⊤)ˣ) ((imagePointsMap v).comp restrict)
  let admissible : SubMulAction (U ⟶ (groupScheme k G).X) (I → Γ(U.left, ⊤)ˣ) :=
    { carrier := {t | Admissible d roots (periodMap v t)}
      smul_mem' := by
        intro g x hx
        change Admissible d roots (periodMap v (imagePointsMap v (restrict g) * x))
        rw [periodMap_imagePointsMap_mul]
        exact hx }
  exact SubMulAction.mulAction admissible

private theorem centerTranslation_apply {U : Over (Spec (CommRingCat.of k))}
    (g : U ⟶ (groupScheme k G).X) (x : (centerPresheaf k v d roots).obj (op U)) (i : I) :
    letI := centerTranslation k v d roots β
    (g • x).val i = schemePointsAlgΓMulEquiv G U g (ofAdd (β (v i))) * x.val i := by
  change imagePointsMap v _ i * x.val i = _
  rw [imagePointsMap_apply]
  rfl

private theorem restriction_translation :
    letI := centerTranslation k v d roots β
    ∀ ⦃V U : Over (Spec (CommRingCat.of k))⦄ (f : U ⟶ V) (g : V ⟶ (groupScheme k G).X)
      (x : (centerPresheaf k v d roots).obj (op V)),
      (centerPresheaf k v d roots).map f.op (g • x) =
        (f ≫ g) • (centerPresheaf k v d roots).map f.op x := by
  let := centerTranslation k v d roots β
  intro V U f g x
  apply Subtype.ext
  funext i
  change Units.map f.left.appTop.hom ((g • x).val i) =
    ((f ≫ g) • (centerPresheaf k v d roots).map f.op x).val i
  rw [centerTranslation_apply k v d roots β, centerTranslation_apply k v d roots β,
    map_mul, schemePointsAlgΓMulEquiv_precomp]
  rfl

/-- The diagonalizable group with character group M acts through the boundary map β. -/
@[instance_reducible]
def centerAction : ModObj (groupScheme k G).X (centerScheme k v d roots) :=
  letI := centerTranslation k v d roots β
  TauCeti.ModObj.ofRepresentableBy (F := centerPresheaf k v d roots) _
    (restriction_translation k v d roots β)
    (centerRepresentation k v d roots)

variable {U : Over (Spec (CommRingCat.of k))}

/-- Evaluate the labeled coordinates of a scheme-valued point. -/
def coordinatesEquiv (U : Over (Spec (CommRingCat.of k))) :
    (U ⟶ centerScheme k v d roots) ≃
      {t : I → Γ(U.left, ⊤)ˣ // Admissible d roots (periodMap v t)} :=
  (centerRepresentation k v d roots).homEquiv

/-- Coordinate evaluation agrees with the ring-level description of the center scheme. -/
theorem coordinatesEquiv_apply (x : U ⟶ centerScheme k v d roots) :
    coordinatesEquiv k v d roots U x =
      centerPointsEquiv k v d roots (schemePointsAlgΓEquiv (CenterRing k v d roots) U x) := by
  rfl

@[simp] theorem coordinatesEquiv_precomp {V : Over (Spec (CommRingCat.of k))}
    (f : U ⟶ V) (x : V ⟶ centerScheme k v d roots) (i : I) :
    (coordinatesEquiv k v d roots U (f ≫ x)).val i =
      Units.map f.left.appTop.hom ((coordinatesEquiv k v d roots V x).val i) :=
  congrArg (fun t ↦ t.val i) ((centerRepresentation k v d roots).homEquiv_comp f x)

/-- A translated coordinate is multiplied by the character on its boundary weight. -/
@[simp] theorem coordinatesEquiv_smul (g : U ⟶ (groupScheme k G).X)
    (x : U ⟶ centerScheme k v d roots) (i : I) :
    letI := centerAction k v d roots β
    (coordinatesEquiv k v d roots U (g • x)).val i =
      schemePointsAlgΓMulEquiv G U g (ofAdd (β (v i))) *
        (coordinatesEquiv k v d roots U x).val i := by
  let := centerTranslation k v d roots β
  refine (congrArg (fun t ↦ t.val i) (TauCeti.ModObj.homEquiv_smul_ofRepresentableBy
    (F := centerPresheaf k v d roots) (restriction_translation k v d roots β)
    (centerRepresentation k v d roots) g x)).trans ?_
  exact centerTranslation_apply k v d roots β g _ i

end QPainleve.CharacterTorus.Period
