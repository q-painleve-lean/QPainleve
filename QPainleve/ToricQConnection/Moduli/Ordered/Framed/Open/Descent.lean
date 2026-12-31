/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.Yoneda
public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Open.BaseChange

/-! # Descent for the framed locus of simultaneous lifting -/

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open TauCeti (IsPrimitive)
open TauCeti.Stack Pseudofunctor Bicategory Pseudofunctor.StrongTrans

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

/-- The category of lifts of each stable family satisfies descent, since
it is represented by the simultaneous lifting open. -/
theorem isStack_twoFiberProduct_yonedaPullbackObj_framedStableEpiAtZeroInclusion
    {U : Over B} (M : (P).obj (O U)) :
    (twoFiberProduct (yonedaPullbackObj (P) U M) (η)).IsStack J := by
  obtain ⟨e, _⟩ := exists_equivalence_framedStableEpiAtZeroOpen k o v d s hv M
  apply (Pseudofunctor.isStack_iff_of_isEquivalence e.hom
    (fun _ ↦ e.isEquivalence_hom_app _)).mp
  exact (Pseudofunctor.isStack_ofPresheaf_iff _ J).mpr
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- Simultaneous lifting can be checked locally for every subcanonical
topology on the framed test category. -/
theorem isLocal_essImageObjectProperty_framedStableEpiAtZeroInclusion :
    (η).essImageObjectProperty.IsLocal J :=
  ((η).isLocal_essImage_iff_forall_isStack_twoFiberProduct_yonedaPullbackObj J).mpr
    fun M ↦ isStack_twoFiberProduct_yonedaPullbackObj_framedStableEpiAtZeroInclusion
      k o v d s hv J M

/-- Effective descent on the stable family restricts to the lifting locus. -/
theorem framedStableEpiAtZeroFamily_isStack_of_isStack [(P).IsStack J] :
    (Z).IsStack J :=
  ((η).isStack_iff_forall_isStack_twoFiberProduct_yonedaPullbackObj J).mpr
    fun M ↦ isStack_twoFiberProduct_yonedaPullbackObj_framedStableEpiAtZeroInclusion
      k o v d s hv J M

/-- The lifting condition cuts out a stack in every stack mapping to
stable diagrams, without assuming descent for the target. -/
theorem isStack_twoFiberProduct_framedStableEpiAtZeroInclusion
    {X : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}} [X.IsStack J] (α : X ⟶ P) :
    (twoFiberProduct α (η)).IsStack J :=
  twoFiberProduct.isStack_of_isLocal_essImage_right α (η) J
    (isLocal_essImageObjectProperty_framedStableEpiAtZeroInclusion k o v d s hv J)

/-- Even allowing covers of the test scheme, simultaneous lifting for
all stable families is equivalent to surjectivity on geometric points. -/
theorem framedStableEpiAtZeroInclusion_isLocallyEssSurj_iff :
    (η).IsLocallyEssSurj J ↔
      ∀ {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ (B).left)
        (M : (P).obj (O (pt x))),
        Epi (Subobject.quotientDiagonal (fun i ↦
          filtration (A := (alg (pt x)).X) M.obj i 0)) := by
  rw [← (η).exists_equivalence_iff_isLocallyEssSurj_of_isLocal J
    (isLocal_essImageObjectProperty_framedStableEpiAtZeroInclusion k o v d s hv J)]
  exact framedStableEpiAtZeroInclusion_equivalence_iff k o v d s hv

section Charts

variable {X : LocallyDiscrete (Over (centerScheme k v d ∅))ᵒᵖ ⥤ᵖ Cat.{0, 1}}

/-- A locally essentially surjective collection of charts suffices for the
universal lifting problem. The only test on a chart is that the open of
simultaneous lifts covers it. The chart family need not be a stack. -/
theorem framedStableEpiAtZeroInclusion_equivalence_iff_forall_generateSingleton_mem
    (α : X ⟶ P) [α.IsLocallyEssSurj J] :
    (∃ e : Bicategory.Equivalence (Z) (P), e.hom = (η)) ↔
      ∀ {U : Over B} (x : X.obj (O U)),
        Sieve.generateSingleton (ι ((α.app (O U)).toFunctor.obj x)) ∈ J U := by
  rw [(η).exists_equivalence_iff_isLocallyEssSurj_of_isLocal J
    (isLocal_essImageObjectProperty_framedStableEpiAtZeroInclusion k o v d s hv J)]
  rw [← twoFiberProduct.isLocallyEssSurj_fst_iff α (η) J,
    isLocallyEssSurj_iff_localImageSieve_mem]
  simp only [twoFiberProduct.localImageSieve_fst,
    framedStableEpiAtZero_localImageSieve_eq_generateSingleton k o v d s hv]

local notation "L" => framedStableCommonLine k o v d s hv
local notation "frames" => framedStableEpiAtZeroFrameEquivalence k o v d s hv

/-- If the lifting opens cover on the charts, every stable family splits
into a diagram framed on its common line and a line bundle. The second
projection is the restriction of a single morphism of families. -/
theorem exists_equivalence_framedStableFrame_of_forall_generateSingleton_mem
    (α : X ⟶ P) [α.IsLocallyEssSurj J]
    (h : ∀ {U : Over B} (x : X.obj (O U)),
      Sieve.generateSingleton (ι ((α.app (O U)).toFunctor.obj x)) ∈ J U) :
    ∃ e : Bicategory.Equivalence (Z) (P), e.hom = (η) ∧
      ∀ U : Over B, ∃ E : StableOrdered.WithFrame (A := (alg U).X)
          (framedStableEpiAtZero_isInvertible k o v d s hv U) ×
          Core (TauCeti.AlgebraicGeometry.InvertibleSheaf U.left.left) ≌ (P).obj (O U),
        E.functor = (frames U).functor ⋙ ((η).app (O U)).toFunctor ∧
        Nonempty (E.inverse ⋙ CategoryTheory.Prod.snd _ _ ≅
          ((e.inv ≫ (L)).app (O U)).toFunctor) := by
  obtain ⟨e, he⟩ :=
    (framedStableEpiAtZeroInclusion_equivalence_iff_forall_generateSingleton_mem
      k o v d s hv J α).mpr h
  refine ⟨e, he, fun U ↦ ⟨(frames U).trans (e.appEquivalence (O U)), ?_, ?_⟩⟩
  · rw [← he]
    rfl
  · exact ⟨Functor.isoWhiskerLeft (e.inv.app (O U)).toFunctor
      (framedStableCommonLineInverseIso k o v d s hv U)⟩

end Charts

end QPainleve.ToricQConnection.configurationStack
