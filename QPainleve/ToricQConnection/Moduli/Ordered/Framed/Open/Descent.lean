/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.BaseChange
public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.Representable
public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Open.BaseChange

/-! # Descent for the framed locus of simultaneous lifting -/

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open TauCeti (IsPrimitive)
open TauCeti.Stack Pseudofunctor Bicategory

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : Function.FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period

local notation "B" => centerScheme k v d ∅
local notation "F" => chartFunctor k o v d ∅
local notation "P" => framedStable k o v d s
local notation "O" U:arg => LocallyDiscrete.mk (op U)
local notation "pt" x:arg => CategoryTheory.Functor.obj
  (Over.iteratedSliceBackward B) (Over.mk x)
local notation "alg" U:arg => algebraAt (integralAlgebra k o v d ∅)
  (CategoryTheory.Functor.obj (F) U)
local notation "Z" => framedStableEpiAtZeroFamily k o v d s
local notation "η" => framedStableEpiAtZeroInclusion k o v d s

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)
local notation "W" => framedStableEpiAtZeroOpen k o v d s hv
local notation "ι" => framedStableEpiAtZeroOpenι k o v d s hv

/-- The pullback of the lifting family along a stable diagram is represented
by its open subscheme, as a family over the original test scheme. -/
theorem exists_equivalence_framedStableEpiAtZeroOpen {U : Over B} (M : (P).obj (O U)) :
    ∃ e : Bicategory.Equivalence
        (ofPresheaf.{1} (yoneda.obj (Over.mk (Scheme.overOpensι U.left (W M) ≫ U.hom))))
        (twoFiberProduct (yonedaPullbackObj (P) U M) (η)),
      e.hom ≫ twoFiberProduct.fst (yonedaPullbackObj (P) U M) (η) =
        ofPresheafMap (yoneda.map (ι M)) :=
  ((η).localImageSieve_eq_generateSingleton_iff M (ι M)).mp
    (framedStableEpiAtZero_localImageSieve_eq_generateSingleton k o v d s hv M)

variable (J : GrothendieckTopology (Over (centerScheme k v d ∅))) [J.Subcanonical]

include hv

/-- Simultaneous lifting can be checked locally for every subcanonical
topology on the framed test category. -/
theorem framedStableEpiAtZeroInclusion_isLocal :
    (η).essImageObjectProperty.IsLocal J := by
  apply (η).isLocal_essImage_of_mono J
  intro U M
  exact ⟨_, ι M, inferInstance,
    framedStableEpiAtZero_localImageSieve_eq_generateSingleton k o v d s hv M⟩

/-- Effective descent on the stable family restricts to the lifting locus. -/
theorem framedStableEpiAtZeroFamily_isStack_of_isStack [(P).IsStack J] :
    (Z).IsStack J :=
  (η).isStack_of_isLocal_essImage J (fullyFaithfulFramedStableEpiAtZeroInclusion k o v d s)
    (framedStableEpiAtZeroInclusion_isLocal k o v d s hv J)

/-- The lifting condition cuts out a stack in every stack mapping to
stable diagrams, without assuming descent for the target. -/
theorem isStack_twoFiberProduct_framedStableEpiAtZeroInclusion
    {X : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}} [X.IsStack J] (α : X ⟶ P) :
    (twoFiberProduct α (η)).IsStack J :=
  twoFiberProduct.isStack_of_isLocal_essImage_right α (η) J
    (framedStableEpiAtZeroInclusion_isLocal k o v d s hv J)

/-- Even allowing covers of the test scheme, simultaneous lifting for
all stable families is equivalent to surjectivity on geometric points. -/
theorem framedStableEpiAtZeroInclusion_isLocallyEssSurj_iff :
    (η).IsLocallyEssSurj J ↔
      ∀ {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ (B).left)
        (M : (P).obj (O (pt x))),
        Epi (Subobject.quotientDiagonal (fun i ↦
          filtration (A := (alg (pt x)).X) M.obj i 0)) := by
  rw [← (η).exists_equivalence_iff_isLocallyEssSurj_of_isLocal J
    (framedStableEpiAtZeroInclusion_isLocal k o v d s hv J)]
  exact framedStableEpiAtZeroInclusion_equivalence_iff k o v d s hv

end QPainleve.ToricQConnection.configurationStack
