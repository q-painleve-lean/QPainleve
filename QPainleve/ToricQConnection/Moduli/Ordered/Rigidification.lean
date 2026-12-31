/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Scalar.Quotient
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Total
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Universal

/-! # Relative scalar rigidification of the stable ordered family

First take the quotient on arrows over a fixed configuration. Stackification
for the fppf topology then gives the universal map into stacks killing these
scalars. The projection to configurations extends across this map.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

local notation "D₀" => D (fun _ ↦ s.first)

variable [Fintype (Set.range v)]

local notation "Ω" => configurationStack k o v d roots
local notation "P" => OrderedDiagram.stableProperty (D₀) (wt) (rk)

open TauCeti.Stack

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "J" => fppfTopology.over (Spec (CommRingCat.of k))
local notation "Q" => stableScalarFamily k o v d roots s r
local notation "π" => stableFamilyScalarProjection k o v d roots s r

/-- Local bijectivity on fppf slices for presheaves valued in `Type 1`. -/
local instance wEqualsLocallyBijective_fppfOver (U : S) :
    ((J).over U).WEqualsLocallyBijective (Type 1) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{1} _

/-- The fppf stack associated to the relative scalar quotient of stable families. -/
abbrev stableRigidification : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  stackificationOfPseudofunctor.{1, 1, 2} J Q

local notation "M" => stableRigidification k o v d roots s r

instance : (M).IsStack J := by
  let : (J).HasCofinalSmallCovers.{1} :=
    GrothendieckTopology.hasCofinalSmallCovers_of_small.{1} J
  infer_instance

-- Expose the groupoid instance without asking callers to resolve the
-- universe of local bijectivity on each slice.
instance (i : LocallyDiscrete Sᵒᵖ) : IsGroupoid ((M).obj i) := by
  infer_instance

/-- Divide the vertical arrows by units and pass to the associated stack. -/
abbrev toStableRigidification : stableFamily k o v d roots s r ⟶ M := π ≫
  toStackificationOfPseudofunctor.{1, 1, 2} J Q

local notation "q" => toStableRigidification k o v d roots s r

/-- Keep the configuration, including its automorphisms, under rigidification. -/
abbrev stableRigidificationProjection : M ⟶ Ω :=
  stackificationOfPseudofunctorLift.{1, 1, 2} J (stableScalarFamilyProjection k o v d roots s r)

/-- The pullback of the scalar rigidification over the same parameters. -/
abbrev stableRigidificationOver {T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (α : T ⟶ Ω) : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} α
    (stableRigidificationProjection k o v d roots s r)

/-- The map to the rigidification is over the configuration stack. -/
def toStableRigidificationCompProjectionIso :
    q ≫ stableRigidificationProjection k o v d roots s r ≅ stableProjection k o v d roots s r :=
  (Bicategory.associator _ _ _) ≪≫
    Bicategory.whiskerLeftIso π (toStackificationOfPseudofunctorCompLiftIso.{1, 1, 2} J
      (stableScalarFamilyProjection k o v d roots s r)) ≪≫
    stableFamilyScalarProjectionCompIso k o v d roots s r

/-- Apply the rigidification to the ordered module, transporting the given
identification along its compatibility with the configuration projection. -/
abbrev toRelativeStableRigidification {T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (α : T ⟶ Ω) : stableFamilyOver k o v d roots s r α ⟶
      stableRigidificationOver k o v d roots s r α :=
  twoFiberProduct.mapRight.{2, 1, 0, 1} α (q)
    (toStableRigidificationCompProjectionIso k o v d roots s r).symm

/-- Two arrows identified after stackification already have the same image
in the configuration stack. In particular a nontrivial configuration
automorphism cannot become an identity in the rigidification. -/
theorem stableProjection_map_eq_of_toStableRigidification_map_eq
    (i : LocallyDiscrete Sᵒᵖ) {X Y : (stableFamily k o v d roots s r).obj i} (f g : X ⟶ Y)
    (h : ((q).app i).toFunctor.map f = ((q).app i).toFunctor.map g) :
    ((stableProjection k o v d roots s r).app i).toFunctor.map f =
      ((stableProjection k o v d roots s r).app i).toFunctor.map g := by
  have he : (precomp Ω q).essImage (stableProjection k o v d roots s r) :=
    ⟨stableRigidificationProjection k o v d roots s r,
      ⟨toStableRigidificationCompProjectionIso k o v d roots s r⟩⟩
  exact ((q).homRel.respects_iff _).mp
    ((q).respects_homRel_of_mem_essImage_precomp he) i X Y f g
    (by rwa [homRel_rel, Functor.homRel_iff])

/-- Every modification between restrictions to stable families extends uniquely.
For this part the target need only be a prestack. -/
def fullyFaithfulPrecompToStableRigidification (T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2})
    [T.IsPrestack J] : (precomp T q).FullyFaithful := by
  let L := toStackificationOfPseudofunctor.{1, 1, 2} J Q
  letI : (precomp T L).Full := full_precomp_toStackificationOfPseudofunctor.{1, 1, 2} J Q T
  letI : (precomp T L).Faithful :=
    faithful_precomp_toStackificationOfPseudofunctor.{1, 1, 2} J Q T
  exact ((Functor.FullyFaithful.ofFullyFaithful (precomp T L)).comp
    (fullyFaithfulPrecomp (π) T)).ofIso (associatorNatIsoRight (π) L T).symm

/-- A map from stable ordered families to an fppf stack factors up to isomorphism
through the rigidification precisely when all relative units act trivially. -/
theorem mem_essImage_precomp_toStableRigidification_iff
    {E : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}} [E.IsStack J]
    (θ : stableFamily k o v d roots s r ⟶ E) :
    (precomp E q).essImage θ ↔ KillsRelativeScalars Ω (P) θ := by
  let L : (Q) ⟶ (M) := toStackificationOfPseudofunctor.{1, 1, 2} J Q
  have : (precomp E L).IsEquivalence :=
    isEquivalence_precomp_toStackificationOfPseudofunctor.{1, 1, 2} J Q E
  erw [Functor.essImage_eq_of_natIso (associatorNatIsoRight (π) L E),
    Functor.essImage_comp_of_essSurj (F := precomp E L)]
  exact mem_essImage_precomp_totalFamilyMap_scalarDiagramProjection_iff Ω (P) θ

/-- The unit annihilates each relative scalar, also on nonreduced test schemes.
Apply this to a configuration, a stable object and a global unit to obtain the
corresponding identity of arrows. -/
theorem toStableRigidification_killsRelativeScalars :
    KillsRelativeScalars Ω (P) (q) :=
  (mem_essImage_precomp_toStableRigidification_iff k o v d roots s r (q)).mp
    ⟨𝟙 (M), ⟨Bicategory.rightUnitor _⟩⟩

end QPainleve.ToricQConnection.configurationStack
