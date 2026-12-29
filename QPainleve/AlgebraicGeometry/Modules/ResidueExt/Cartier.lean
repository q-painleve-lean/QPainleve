/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Evaluation
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Stalk
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Generation
import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Cartier

/-!
# Local Ext into a line bundle on a Cartier divisor

At a point on the divisor, precisely the top two degrees contribute. Their
dimensions over the base field are the residue degree of the point. At
points off the divisor all groups vanish. Generation at the given point
suffices to hit the top group whenever global functions cover the residue field.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} (L : InvertibleSheaf X) (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)

/-- All local Ext groups into the twisted structure sheaf vanish off its support. -/
theorem subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem
    (hp : p ∉ I.support) (i : ℕ) : Subsingleton (residueExt k p M i) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible L.obj p
  have := not_nontrivial_iff_subsingleton.mp (mt I.nontrivial_stalk_pushforwardSubscheme_iff.mp hp)
  let V := of R ((L.obj ⊗ I.pushforwardSubscheme).presheaf.stalk p)
  have : Subsingleton V :=
    (tensorStalkEquivOfLeft p L.obj I.pushforwardSubscheme e.symm).injective.subsingleton
  change Subsingleton (Ext.{u} κ V i)
  exact TauCeti.subsingleton_ext_of_isZero_right κ (ModuleCat.isZero_of_subsingleton V) i

variable [IsRegularLocalRing (X.presheaf.stalk p)]

/-- A nonzero top class evaluates onto local Ext for every line bundle
generated at the given point of a closed subscheme, including at a singular point. -/
theorem surjective_residueExtEvaluation_tensor_pushforwardSubscheme
    {d : ℕ} (hd : ringKrullDim R = d)
    {η : Ext.{u} κ (of R R) d} (hη : η ≠ 0)
    (hv : Function.Surjective (X.Γevaluation p))
    (hL : ∀ y : I.subscheme, I.subschemeι y = p →
      ∃ s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤),
        y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s) :
    Function.Surjective (residueExtEvaluation k p M η) := by
  by_cases hp : p ∈ I.support
  · obtain ⟨y, hy⟩ := I.range_subschemeι.ge hp
    obtain ⟨t, ht⟩ := hL y hy
    obtain ⟨s, hs⟩ := exists_span_germ_tensor_pushforwardSubscheme_eq_top p I L y hy t ht
    apply surjective_residueExtEvaluation k p M η hd hη hv
    exact top_unique (hs ▸ Submodule.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_range_self s)))
  · have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k L p hp d
    exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- At a point cut out by a regular equation the two local Ext groups in
consecutive degrees are (noncanonically) copies of the residue field. -/
theorem residueExt_tensor_pushforwardSubscheme_of_stalkIdeal_eq_span_singleton
    {x : R} (hx : IsSMulRegular R x) (he : I.stalkIdeal p = Ideal.span {x})
    {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (hp : p ∈ I.support) :
    Nonempty (residueExt k p M n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p M (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p M i) := by
  have hm : x ∈ maximalIdeal R := by
    rwa [I.mem_support_iff_stalkIdeal_ne_top, he, ne_eq, Ideal.span_singleton_eq_top] at hp
  obtain ⟨e⟩ := I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L p
  rw [he] at e
  obtain ⟨⟨a⟩, ⟨b⟩, hc⟩ := IsRegularLocalRing.ext_residueField_quotSpanSingleton hd hx hm
  let t (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  let F := restrictScalars.{u} (X.baseRingToStalk k p)
  refine ⟨⟨(F.mapIso (t n ≪≫ₗ a).toModuleIso).toLinearEquiv⟩,
    ⟨(F.mapIso (t (n + 1) ≪≫ₗ b).toModuleIso).toLinearEquiv⟩, ?_⟩
  intro i hi hi'
  have := hc i hi hi'
  exact (t i).injective.subsingleton

/-- At every point of the Cartier divisor the two local Ext groups in
consecutive degrees are (noncanonically) copies of the residue field. -/
theorem IsEffectiveCartier.residueExt_tensor_pushforwardSubscheme
    (hI : I.IsEffectiveCartier) {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (hp : p ∈ I.support) :
    Nonempty (residueExt k p M n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p M (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p M i) := by
  obtain ⟨x, hx, he⟩ := hI.exists_stalkIdeal_eq_span_singleton p
  exact residueExt_tensor_pushforwardSubscheme_of_stalkIdeal_eq_span_singleton k L p hx he hd hp

end AlgebraicGeometry.Scheme.IdealSheafData
