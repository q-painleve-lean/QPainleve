/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedCover
public import QPainleve.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Cohomology.Ample
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.SerreVanishing

import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import QPainleve.AlgebraicGeometry.IdealSheaf.Nilpotence
import QPainleve.AlgebraicGeometry.IdealSheaf.Quotient
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-!
# Vanishing for ideal twists from a closed cover

For a finite list of closed subschemes, successive products of their defining
ideals give a filtration of an ideal sheaf. Each successive quotient is carried
by the corresponding closed subscheme. If the product annihilates the starting
ideal, Serre vanishing on the closed subschemes gives vanishing on the whole
ideal twist. This is the ideal-sheaf filtration used in the componentwise
ampleness criterion. For the componentwise ampleness application and the
finite-surjective descent it specializes, see
[Stacks Project, Lemma 33.44.15](https://stacks.math.columbia.edu/tag/0B5Y)
and [30.17.2](https://stacks.math.columbia.edu/tag/0B5V).
-/

public section

open AlgebraicGeometry CategoryTheory Filter Limits MonoidalCategory TopologicalSpace
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
private theorem eventually_subsingleton_cohomology_tensorPow_pushforward
    {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (G : Y.Modules) [G.IsQuasicoherent] [G.IsFiniteType]
    (L P : InvertibleSheaf X) (hL : (LineBundleClass.pullback i (LineBundleClass.mk L)).IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology ((P.tensorProduct (TauCeti.tensorPow L n)).obj ⊗
        (pushforward i).obj G) q) := by
  let L' := (InvertibleSheaf.pullback i).obj L
  let P' := (Scheme.Modules.pullback i).obj P.obj
  have hL' : (LineBundleClass.mk L').IsAmple := by
    rwa [← LineBundleClass.pullback_mk]
  filter_upwards [(i ≫ f).eventually_subsingleton_cohomology_tensorPow_of_isAmple
    (P' ⊗ G) L' hL'] with n h q hq
  let M := P.tensorProduct (TauCeti.tensorPow L n)
  let pull := Scheme.Modules.pullback i
  let push := pushforward i
  have hproj := i.isIso_tensorPushforwardHom ((InvertibleSheaf.toFiniteLocallyFree _).obj M) G
  let ePow := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso
    ((InvertibleSheaf.pullback i).mapTensorPowIso L n)
  let e₁ : pull.obj (TauCeti.tensorPow L n).obj ≅ (TauCeti.tensorPow L' n).obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow L n))).symm ≪≫ ePow
  let e₂ : pull.obj M.obj ≅ P' ⊗ (TauCeti.tensorPow L' n).obj :=
    pull.mapIso (P.tensorProductObjIso (TauCeti.tensorPow L n)) ≪≫
      (Functor.Monoidal.μIso pull P.obj (TauCeti.tensorPow L n).obj).symm ≪≫ (Iso.refl P' ⊗ᵢ e₁)
  let e₃ : pull.obj M.obj ⊗ G ≅ (P' ⊗ G) ⊗ (TauCeti.tensorPow L' n).obj :=
    whiskerRightIso e₂ G ≪≫ (α_ _ _ _) ≪≫
      whiskerLeftIso P' (β_ (TauCeti.tensorPow L' n).obj G) ≪≫ (α_ _ _ _).symm
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have : IsIso (i.tensorPushforwardHom M.obj G) := by
    change IsIso (i.tensorPushforwardHom E.obj G)
    exact i.isIso_tensorPushforwardHom E G
  let eH := (cohomologyFunctor X q).mapIso
      (asIso (i.tensorPushforwardHom M.obj G) ≪≫ push.mapIso e₃) ≪≫
    cohomologyPushforwardIso i ((P' ⊗ G) ⊗ (TauCeti.tensorPow L' n).obj) q
  exact eH.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr (h q hq)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}

/-- On a proper scheme over a Noetherian ring carrying an ample class, a line bundle
is ample if and only if its restrictions to a finite closed cover are ample.
The closed subschemes need only cover the underlying space. -/
theorem isAmple_iff_of_closedCover (f : X ⟶ Spec (.of R)) [IsProper f]
    {a A : LineBundleClass X} (hA : A.IsAmple)
    (l : List X.IdealSheafData) (hcover : ∀ x : X, ∃ J ∈ l, x ∈ J.support) :
    a.IsAmple ↔ ∀ J ∈ l, (pullback J.subschemeι a).IsAmple := by
  refine ⟨fun h J _ ↦ h.pullback J.subschemeι, fun h ↦ ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hA.compactSpace
  have : IsNoetherian X := {}
  have hs : l.prod.support = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨J, hJ, hx⟩ := hcover x
    exact support_le_support_list_prod_of_mem hJ hx
  obtain ⟨d, hd⟩ := l.prod.isNilpotent_of_support_eq_top hs
  let l' := (List.replicate d l).flatten
  have hp : l'.prod = 0 := by
    simpa only [l', List.prod_flatten, List.map_replicate, List.prod_replicate] using hd
  have h' (J : X.IdealSheafData) (hJ : J ∈ l') : (pullback J.subschemeι (mk L)).IsAmple := by
    obtain ⟨K, hK, hJK⟩ := List.mem_flatten.mp hJ
    exact h J ((List.eq_of_mem_replicate hK) ▸ hJK)
  apply isAmple_mk_of_subsingleton_cohomology_one_closedPoint L hA
  intro x _ P
  have := f.eventually_subsingleton_cohomology_tensorPow_ideal_of_mul_prod_eq_bot L P
    (X.fromSpecResidueField x).ker l' (by rw [hp, mul_zero]; rfl) h'
  apply Eventually.exists (f := atTop)
  filter_upwards [this, eventually_gt_atTop (0 : ℕ)] with n hvan hn
  exact ⟨hn, hvan 1 Nat.one_pos⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
