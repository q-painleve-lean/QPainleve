/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Rigidification
public import QPainleve.CategoryTheory.Sites.Descent.RelativeGerbe.MapRight
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Moduli
import QPainleve.CategoryTheory.Sites.Descent.RelativeGerbe.LocallyFull
import QPainleve.CategoryTheory.Sites.Descent.Moduli.LocalIso

/-! # Local lifting of stable families over configurations

The scalar quotient is full and essentially surjective over every test scheme.
Stackification preserves these properties locally. Thus both objects and
isomorphisms in the rigidification lift fppf locally, also after a change of
parameters.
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

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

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

end QPainleve.ToricQConnection.configurationStack
