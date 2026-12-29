/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.ClosedSubscheme
import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Cartier

/-!
# Local Ext into a rank-one twist on a Cartier divisor

At a point on the divisor, precisely the top two degrees contribute. Their
dimensions over the base field are the residue degree of the point.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} (L : X.Modules) (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "M" => (L ⊗ I.pushforwardSubscheme)

variable [IsRegularLocalRing (X.presheaf.stalk p)]

/-- Local Ext into a sheaf whose stalk is cut out by one regular nonunit. -/
theorem Modules.nonempty_linearEquiv_residueExt_and_subsingleton_of_stalkEquiv_quotSpanSingleton
    (N : X.Modules) {x : R} (hx : IsSMulRegular R x) (hm : x ∈ maximalIdeal R)
    (e : N.presheaf.stalk p ≃ₗ[R] (R ⧸ Ideal.span {x}))
    {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ)) :
    Nonempty (residueExt k p N n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p N (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p N i) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hc⟩ :=
    IsRegularLocalRing.nonempty_linearEquiv_ext_residueField_quotSpanSingleton_and_subsingleton
      hd hx hm
  let t (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  let F := restrictScalars.{u} (X.baseRingToStalk k p)
  refine ⟨⟨(F.mapIso (t n ≪≫ₗ a).toModuleIso).toLinearEquiv⟩,
    ⟨(F.mapIso (t (n + 1) ≪≫ₗ b).toModuleIso).toLinearEquiv⟩, ?_⟩
  intro i hi hi'
  have := hc i hi hi'
  exact (t i).injective.subsingleton

namespace IdealSheafData

/-- At a point cut out by a regular equation the two local Ext groups in
consecutive degrees are (noncanonically) copies of the residue field. -/
theorem nonempty_linearEquiv_residueExt_tensor_and_subsingleton_of_stalkIdeal_eq_span_singleton
    {x : R} (hx : IsSMulRegular R x) (he : I.stalkIdeal p = Ideal.span {x})
    {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (hp : p ∈ I.support) (hL : Nonempty (L.presheaf.stalk p ≃ₗ[R] R)) :
    Nonempty (residueExt k p M n ≃ₗ[k] ResidueField R) ∧
    Nonempty (residueExt k p M (n + 1) ≃ₗ[k] ResidueField R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p M i) := by
  obtain ⟨e⟩ := I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L p hL
  rw [he] at e
  have hm : x ∈ maximalIdeal R := by
    rwa [I.mem_support_iff_stalkIdeal_ne_top, he, ne_eq, Ideal.span_singleton_eq_top] at hp
  exact nonempty_linearEquiv_residueExt_and_subsingleton_of_stalkEquiv_quotSpanSingleton
    k p M hx hm e hd

section

variable {p} {n : ℕ}

/-- A regular local equation makes the preceding and top Ext dimensions equal. -/
theorem finrank_residueExt_eq_finrank_residueExt_succ_of_stalkIdeal_eq_span_singleton
    (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R)) :
    Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) n) =
      Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) (n + 1)) := by
  by_cases hp : p ∈ I.support
  · obtain ⟨x, hx, he⟩ := hI hp
    obtain ⟨⟨a⟩, ⟨b⟩, -⟩ :=
      nonempty_linearEquiv_residueExt_tensor_and_subsingleton_of_stalkIdeal_eq_span_singleton
        k N p hx he hd hp hN
    rw [a.finrank_eq, b.finrank_eq]
  · have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p N hp n
    have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p N hp (n + 1)
    have : Nontrivial k := (X.baseRingToStalk k p).domain_nontrivial
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- For any surjection onto top Ext, a regular local equation identifies the
codimension of its kernel with the dimension of the preceding Ext group. -/
theorem finrank_ker_add_finrank_residueExt_of_surjective
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R))
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {f : V →ₗ[k] residueExt k p (N ⊗ I.pushforwardSubscheme) (n + 1)}
    (hf : Function.Surjective f) :
    Module.finrank k (LinearMap.ker f) +
      Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) n) = Module.finrank k V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h
  rw [finrank_residueExt_eq_finrank_residueExt_succ_of_stalkIdeal_eq_span_singleton k hI hd N hN,
    add_comm, h]

/-- A rank-one tensor factor at the point preserves the preceding Ext correction. -/
theorem finrank_ker_add_finrank_residueExt_of_surjective_tensor
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N D : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R))
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {f : V →ₗ[k] residueExt k p (D ⊗ (N ⊗ I.pushforwardSubscheme)) (n + 1)}
    (hf : Function.Surjective f) :
    Module.finrank k (LinearMap.ker f) +
      Module.finrank k (residueExt k p (D ⊗ (N ⊗ I.pushforwardSubscheme)) n) =
        Module.finrank k V := by
  obtain ⟨e⟩ := hD
  let t := tensorStalkEquivOfLeft p D (N ⊗ I.pushforwardSubscheme) e
  let a := residueExtEquivOfStalkEquiv k p t (n + 1)
  have h := finrank_ker_add_finrank_residueExt_of_surjective hI hd N hN
    (f := a.toLinearMap.comp f) (a.surjective.comp hf)
  rw [LinearEquiv.ker_comp] at h
  rw [(residueExtEquivOfStalkEquiv k p t n).finrank_eq, h]

end

end IdealSheafData

end AlgebraicGeometry.Scheme
