/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Stalks of line bundles restricted to closed subschemes

A local trivialization identifies the stalk of a twisted structure sheaf of a closed
subscheme with the ambient local ring modulo the stalk ideal. For an effective Cartier
divisor this gives a presentation by a single regular equation, including at points
outside its support.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The stalk of the direct image of the structure sheaf of a closed subscheme
is the quotient by its stalk ideal as a module over the ambient local ring. -/
theorem nonempty_linearEquiv_stalk_pushforwardSubscheme (p : X) :
    Nonempty (I.pushforwardSubscheme.presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
      (X.presheaf.stalk p ⧸ I.stalkIdeal p)) := by
  by_cases hp : p ∈ I.support
  · have hp : p ∈ Set.range I.subschemeι := by rwa [range_subschemeι]
    obtain ⟨q, rfl⟩ := hp
    let f := stalkPushforwardₛₗ I.subschemeι (Scheme.Modules.unit I.subscheme) q
    let e := (unitStalkLinearEquiv q).symm
    let g := (I.stalkQuotientStalkIdealEquiv q).symm
    refine ⟨LinearEquiv.ofBijective
      { toFun := fun m ↦ g (e (f m))
        map_add' := by intros; simp only [map_add]
        map_smul' := ?_ }
      (g.bijective.comp (e.bijective.comp (stalkPushforwardₛₗ_bijective _ _ _
        I.subschemeι.isEmbedding.isInducing)))⟩
    intro a m
    rw [map_smulₛₗ, e.map_smul, smul_eq_mul, map_mul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq]
    exact congrArg (· * _) (I.stalkQuotientStalkIdealEquiv_symm_stalkMap q a)
  · have := subsingleton_stalk_pushforward I.subschemeι (Scheme.Modules.unit I.subscheme)
      (y := p) (by rwa [range_subschemeι, I.support.isClosed.closure_eq])
    have : Subsingleton (X.presheaf.stalk p ⧸ I.stalkIdeal p) :=
      Submodule.Quotient.subsingleton_iff.mpr (I.stalkIdeal_eq_top_of_notMem_support hp)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A twist by an invertible sheaf does not change the isomorphism class of the
stalk of the structure sheaf of a closed subscheme over the ambient local ring. -/
theorem nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme (L : InvertibleSheaf X) (p : X) :
    Nonempty ((L.obj ⊗ I.pushforwardSubscheme).presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
      (X.presheaf.stalk p ⧸ I.stalkIdeal p)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible L.obj p
  obtain ⟨g⟩ := I.nonempty_linearEquiv_stalk_pushforwardSubscheme p
  exact ⟨tensorStalkEquivOfLeft p L.obj I.pushforwardSubscheme e.symm ≪≫ₗ g⟩

/-- A single regular equation presents the stalk of the twisted structure sheaf of
an effective Cartier divisor. The equation is a nonunit exactly on the support. -/
theorem IsEffectiveCartier.exists_stalk_tensor_pushforwardSubscheme_equiv
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X) (p : X) :
    let R := X.presheaf.stalk p
    ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x} ∧
      (x ∈ IsLocalRing.maximalIdeal R ↔ p ∈ I.support) ∧
      Nonempty ((L.obj ⊗ I.pushforwardSubscheme).presheaf.stalk p ≃ₗ[R] (R ⧸ Ideal.span {x})) := by
  obtain ⟨x, hx, hIₓ⟩ := hI.exists_stalkIdeal_eq_span_singleton p
  refine ⟨x, hx, hIₓ, ?_, ?_⟩
  · rw [I.mem_support_iff_stalkIdeal_ne_top, hIₓ, ne_eq, Ideal.span_singleton_eq_top]
    rfl
  · rw [← hIₓ]
    exact I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L p

end AlgebraicGeometry.Scheme.IdealSheafData
