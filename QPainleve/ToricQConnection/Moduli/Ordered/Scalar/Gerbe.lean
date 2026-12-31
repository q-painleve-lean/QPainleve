/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Scalar.Faithful
public import QPainleve.CategoryTheory.Sites.Descent.RelativeGerbe.MapRight
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Moduli
import QPainleve.CategoryTheory.Sites.Descent.RelativeGerbe.LocallyFull
import QPainleve.CategoryTheory.Sites.Descent.Moduli.LocalIso

/-! # The sheaf of stable classes over configurations

The scalar quotient is full and essentially surjective over every test scheme.
Stackification preserves these properties locally. Thus both objects and
isomorphisms in the rigidification lift fppf locally, also after a change of
parameters. Only the claim that the resulting classes already form a sheaf
uses scalarity of vertical automorphisms and a thin parameter stack.
-/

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

local notation "π" => stableFamilyScalarProjection k o v d roots s r
local notation "q" => toStableRigidification k o v d roots s r

local instance (U : S) : ((J).over U).WEqualsLocallyBijective (Type 1) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{1} _

instance : (q).IsRelativeGerbe J := by
  have : (π).IsLocallyEssSurj J := isLocallyEssSurj_of_essSurj (π) fun _ ↦ by infer_instance
  have (U : S) : ((q).app (.mk (op U))).toFunctor.ReflectsIsomorphisms :=
    ⟨fun _ ↦ by infer_instance⟩
  exact isRelativeGerbe_of_isLocallyFull J q

variable {T : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (α : T ⟶ configurationStack k o v d roots)

/-- Stable ordered modules with the given parameters and an identification
of the underlying configuration. -/
abbrev stableFamilyOver : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  twoFiberProduct.{2, 1, 0, 1} α (stableProjection k o v d roots s r)

/-- The pullback of the scalar rigidification over the same parameters. -/
abbrev stableRigidificationOver : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  twoFiberProduct.{2, 1, 0, 1} α
    (stableRigidificationProjection k o v d roots s r)

local notation "A" => stableFamilyOver k o v d roots s r α
local notation "B" => stableRigidificationOver k o v d roots s r α

/-- Apply the rigidification to the ordered module, transporting the given
identification along its compatibility with the configuration projection. -/
abbrev toRelativeStableRigidification : A ⟶ B :=
  twoFiberProduct.mapRight.{2, 1, 0, 1} α (q)
    (toStableRigidificationCompProjectionIso k o v d roots s r).symm

local notation "p" => toRelativeStableRigidification k o v d roots s r α

instance : (p).IsRelativeGerbe J :=
  twoFiberProduct.isRelativeGerbe_mapRight.{1, 0, 1, 2} α (q) _

/-- Finitely many rigidified classes over the same base admit simultaneous
stable representatives, including their configuration identifications.
No descent hypothesis on the parameter category is required. -/
theorem exists_covering_stableFamilyOver_lifts {U : S} {ι : Type*} [Finite ι]
    (y : ι → (B).moduliFunctor.obj (op U)) :
    ∃ R ∈ (J) U, ∀ ⦃V : S⦄ (f : V ⟶ U), R f → ∃ x : ι → (A).obj (.mk (op V)),
      ∀ i, (B).moduliClass (((p).app _).toFunctor.obj (x i)) =
        (B).moduliFunctor.map f.op (y i) := by
  simpa only [moduliFunctorMap_app_moduliClass] using
    (A).exists_covering_moduliClass_lifts J (p).moduliFunctorMap y

/-- Two families over the parameters have the same rigidified class exactly
when they are locally isomorphic with their configuration identifications. -/
theorem relativeStableModuliClass_eq_iff [T.IsPrestack J] [∀ a, Quiver.IsThin (T.obj a)]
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
  moduliSheafIso (p) J ≪≫ (sheafificationIso (relativeStableModuli k o v d roots s r α h)).symm

/-- The comparison sends an actual family to its own rigidified class. -/
@[simp↓]
theorem relativeStableModuliIso_hom_app_toSheafify_moduliClass
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {U : Sᵒᵖ} (x : (A).obj (.mk U)) :
    (relativeStableModuliIso k o v d roots s r α h).hom.hom.app U
      ((toSheafify J (A).moduliFunctor).app U ((A).moduliClass x)) =
        (B).moduliClass (((p).app (.mk U)).toFunctor.obj x) := by
  let M := relativeStableModuli k o v d roots s r α h
  let c := (B).moduliClass (((p).app (.mk U)).toFunctor.obj x)
  rw [relativeStableModuliIso, Iso.trans_hom, moduliSheafIso_hom]
  change (sheafificationIso M).inv.hom.app U
    (((p).moduliSheafMap J).hom.app U
      ((toSheafify J (A).moduliFunctor).app U ((A).moduliClass x))) = c
  rw [moduliSheafMap_hom_app_toSheafify_moduliClass]
  exact (isoSheafify J M.property).hom_inv_id_app_apply U c

/-- The inverse comparison sends the class of a rigidified family back
to the image of the family in the associated sheaf. -/
@[simp↓]
theorem relativeStableModuliIso_inv_app_moduliClass
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {U : Sᵒᵖ} (x : (A).obj (.mk U)) :
    (relativeStableModuliIso k o v d roots s r α h).inv.hom.app U
      ((B).moduliClass (((p).app (.mk U)).toFunctor.obj x)) =
        (toSheafify J (A).moduliFunctor).app U ((A).moduliClass x) := by
  rw [← relativeStableModuliIso_hom_app_toSheafify_moduliClass k o v d roots s r α h x]
  exact ((sheafToPresheaf J _).mapIso
    (relativeStableModuliIso k o v d roots s r α h)).hom_inv_id_app_apply U _

end QPainleve.ToricQConnection.configurationStack
