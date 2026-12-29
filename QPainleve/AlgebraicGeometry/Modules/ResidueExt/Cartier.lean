/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Evaluation
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Cartier

/-!
# Local Ext into a line bundle on a Cartier divisor

At a point on the divisor, precisely the top two degrees contribute. Their
dimensions over the base field are the residue degree of the point.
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

variable [IsRegularLocalRing (X.presheaf.stalk p)]

/-- Local Ext into a sheaf whose stalk is cut out by one regular nonunit. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.residueExt_of_stalkEquiv_quotSpanSingleton
    (N : X.Modules) {x : R} (hx : IsSMulRegular R x) (hm : x ∈ maximalIdeal R)
    (e : N.presheaf.stalk p ≃ₗ[R] (R ⧸ Ideal.span {x}))
    {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ)) :
    Nonempty (residueExt k p N n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p N (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p N i) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hc⟩ := IsRegularLocalRing.ext_residueField_quotSpanSingleton hd hx hm
  let t (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  let F := restrictScalars.{u} (X.baseRingToStalk k p)
  refine ⟨⟨(F.mapIso (t n ≪≫ₗ a).toModuleIso).toLinearEquiv⟩,
    ⟨(F.mapIso (t (n + 1) ≪≫ₗ b).toModuleIso).toLinearEquiv⟩, ?_⟩
  intro i hi hi'
  have := hc i hi hi'
  exact (t i).injective.subsingleton

/-- At a point cut out by a regular equation the two local Ext groups in
consecutive degrees are (noncanonically) copies of the residue field. -/
theorem residueExt_tensor_pushforwardSubscheme_of_stalkIdeal_eq_span_singleton
    {x : R} (hx : IsSMulRegular R x) (he : I.stalkIdeal p = Ideal.span {x})
    {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (hp : p ∈ I.support) :
    Nonempty (residueExt k p M n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p M (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p M i) := by
  obtain ⟨e⟩ := I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L.obj p
    ((nonempty_linearEquiv_stalk_of_isInvertible L.obj p).map LinearEquiv.symm)
  rw [he] at e
  have hm : x ∈ maximalIdeal R := by
    rwa [I.mem_support_iff_stalkIdeal_ne_top, he, ne_eq, Ideal.span_singleton_eq_top] at hp
  exact Scheme.Modules.residueExt_of_stalkEquiv_quotSpanSingleton k p M hx hm e hd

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
