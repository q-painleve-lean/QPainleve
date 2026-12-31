/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Scalar.Gerbe
public import QPainleve.ToricQConnection.Moduli.Ordered.Scalar.Faithful
public import QPainleve.CategoryTheory.Sites.Descent.RelativeGerbe.Moduli
import QPainleve.CategoryTheory.Sites.Descent.Moduli.LocalIso

/-! # The sheaf of stable classes over configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) (r : I → ℕ) [Fintype (Set.range v)]

local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "D" => rayDiagram k o v d roots s (fun _ ↦ s.first)
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

local notation "Ω" => configurationStack k o v d roots
local notation "P" => OrderedDiagram.stableProperty (D) (wt) (rk)

open TauCeti.Stack

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "J" => fppfTopology.over (Spec (CommRingCat.of k))

local instance (U : S) : ((J).over U).WEqualsLocallyBijective (Type 1) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{1} _

variable {T : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (α : T ⟶ configurationStack k o v d roots)

local notation "A" => stableFamilyOver k o v d roots s r α
local notation "B" => stableRigidificationOver k o v d roots s r α

local notation "p" => toRelativeStableRigidification k o v d roots s r α

/-- Two families over the parameters have the same rigidified class exactly
when they are locally isomorphic with their configuration identifications. -/
theorem moduliClass_toRelativeStableRigidification_eq_iff_locally_isomorphic
    [T.IsPrestack J] [∀ a, Quiver.IsThin (T.obj a)]
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {U : S} (x y : (A).obj (.mk (op U))) :
    (B).moduliClass (((p).app _).toFunctor.obj x) =
        (B).moduliClass (((p).app _).toFunctor.obj y) ↔
      ∃ R ∈ (J) U, ∀ ⦃V : S⦄ (f : V ⟶ U), R f →
        Nonempty (((A).map f.op.toLoc).toFunctor.obj x ≅ ((A).map f.op.toLoc).toFunctor.obj y) := by
  have := faithful_stableRigidificationProjection k o v d roots s r h
  have hs : Presieve.IsSeparated J (B).moduliFunctor :=
    fun _ R hR ↦ (B).isSeparatedFor_moduliFunctor_of_isThin ((B).isPrestackFor' R hR)
  simpa only [moduliFunctorMap_app_moduliClass] using
    (A).app_moduliClass_eq_iff_locally_isomorphic (p).moduliFunctorMap hs x y

variable [T.IsStack (fppfTopology.over (Spec (CommRingCat.of k)))] [∀ a, Quiver.IsThin (T.obj a)]

/-- The fppf sheaf of isomorphism classes in the rigidification
after fixing a thin stack of parameters. -/
abbrev relativeStableModuli
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V)) : Sheaf J (Type 2) :=
  ⟨(B).moduliFunctor, (isSheaf_iff_isSheaf_of_type J _).mpr
    (isSheaf_moduliFunctor_twoFiberProduct_stableRigidificationProjection
      k o v d roots s r h α)⟩

/-- The relative rigidification presents the fppf sheafification of the
original isomorphism classes over the same parameters. -/
def relativeStableModuliIso
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V)) :
    (A).moduliSheaf J ≅ relativeStableModuli k o v d roots s r α h :=
  (p).moduliSheafIsoOfIsSheaf J (relativeStableModuli k o v d roots s r α h).property

/-- The comparison extends the rigidification map on presheaves of classes. -/
@[simp]
theorem toSheafify_relativeStableModuliIso_hom_hom
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V)) :
    toSheafify J (A).moduliFunctor ≫ (relativeStableModuliIso k o v d roots s r α h).hom.hom =
      (p).moduliFunctorMap :=
  (p).toSheafify_moduliSheafIsoOfIsSheaf_hom_hom J
    (relativeStableModuli k o v d roots s r α h).property

/-- The comparison sends an actual family to its own rigidified class. -/
@[simp↓]
theorem relativeStableModuliIso_hom_app_toSheafify_moduliClass
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {U : Sᵒᵖ} (x : (A).obj (.mk U)) :
    (relativeStableModuliIso k o v d roots s r α h).hom.hom.app U
      ((toSheafify J (A).moduliFunctor).app U ((A).moduliClass x)) =
        (B).moduliClass (((p).app (.mk U)).toFunctor.obj x) :=
  (p).moduliSheafIsoOfIsSheaf_hom_app_toSheafify_moduliClass J
    (relativeStableModuli k o v d roots s r α h).property x

/-- The inverse comparison sends the class of a rigidified family back
to the image of the family in the associated sheaf. -/
@[simp↓]
theorem relativeStableModuliIso_inv_app_moduliClass
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {U : Sᵒᵖ} (x : (A).obj (.mk U)) :
    (relativeStableModuliIso k o v d roots s r α h).inv.hom.app U
      ((B).moduliClass (((p).app (.mk U)).toFunctor.obj x)) =
        (toSheafify J (A).moduliFunctor).app U ((A).moduliClass x) :=
  (p).moduliSheafIsoOfIsSheaf_inv_app_moduliClass J
    (relativeStableModuli k o v d roots s r α h).property x

end QPainleve.ToricQConnection.configurationStack
