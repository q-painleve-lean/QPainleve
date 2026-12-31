/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Invariant
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import QPainleve.Algebra.Module.LocalizedModule.Semilinear
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.Module.Torsion.Field

/-! # Invariant submodules above a localized horizontal action -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {w : N} {x : Dual ℤ N} (hw : x w = 1)
    {R : Type*} [CommSemiring R] [Algebra K R] [Module R M] [IsScalarTower K R M]
    {r : Rˣ} (hx : Algebra.lsmul K K M (r : R) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module R W] (p : Submonoid R)
    (f : M →ₗ[R] W) [IsLocalizedModule p f]
    {L : Type*} [CommSemiring L] [Algebra R L] [IsLocalization p L]
    [Module L W] [IsScalarTower R L W]
    {σ : L →+* L} {G : W →ₛₗ[σ] W}
    (hg : Function.Semiconj f (a (of (ofAdd (o.intersectionForm w)))) G)

include hw hx hg p in
/-- If the degree-one character acts by a horizontal unit, invariance of
the full preimage is exactly preservation and reflection of membership by
the boundary action on the localization. The localization map need not
be injective, and the localized operator need not be linear over L. -/
theorem forall_mem_invtSubmodule_comap_iff (V : Submodule L W) :
    (∀ l, ((V.restrictScalars R).comap f).restrictScalars K ∈ (a l).invtSubmodule) ↔
      V.comap G = V := by
  let D := (V.restrictScalars R).comap f
  let b := a (of (ofAdd (o.intersectionForm w)))
  have hb : Function.Bijective b :=
    ((TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q)
      (ofAdd (o.intersectionForm w))).map a).smul_bijective
  have he : (D.restrictScalars K).map (a (of (ofAdd x))) = D.restrictScalars K := by
    rw [← hx]
    change (Algebra.lsmul K K M (r : R)) • D.restrictScalars K = _
    rw [Submodule.smul_restrictScalars_of_forall (Algebra.lsmul K K M (r : R)) (r : R)
      (fun _ ↦ rfl) D, Submodule.smul_eq_self_of_isUnit r.isUnit]
  have hc : (((V.comap G).restrictScalars R).comap f).restrictScalars K =
      (D.restrictScalars K).comap b := by
    ext z
    change G (f z) ∈ V ↔ f (b z) ∈ V
    rw [show f (b z) = G (f z) from hg z]
  rw [forall_mem_invtSubmodule_iff_map_eq hw he,
    ← (comap_injective_of_surjective hb.surjective).eq_iff,
    comap_map_eq_of_injective hb.injective, ← hc,
    ← (localized'gi L p f).u_injective.eq_iff,
    ← (restrictScalars_injective K R M).eq_iff, eq_comm]

open scoped LaurentPolynomial nonZeroDivisors
open LaurentPolynomial Function

section

variable {K M : Type*} [CommRing K] [IsDomain K] {q : Kˣ} [AddCommMonoid M] [Module K M]
    {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {σ : L →+* L} {G : W →ₛₗ[σ] W}

include hw in
/-- An extension of the boundary character to the rational fibre is
automatically bijective. On a nonzero fibre the scalar map must also
be surjective, even when compatibility with rescaling is not assumed. -/
theorem bijective_and_surjective_of_semiconj_boundary
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    [IsLocalization K[T;T⁻¹]⁰ L]
    (hg : Function.Semiconj f (a (of (ofAdd (o.intersectionForm w)))) G) :
    Function.Bijective G ∧ (Nontrivial W → Function.Surjective σ) := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact ⟨bijective_of_subsingleton G, fun h ↦ (not_nontrivial_iff_subsingleton.mpr hW h).elim⟩
  let : CommRing L := (algebraMap K[T;T⁻¹] L).commSemiringToCommRing
  let : Field L := IsFractionRing.toField K[T;T⁻¹]
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup L
  let b := a (of (ofAdd (o.intersectionForm w)))
  let F : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M :=
    { toFun := b
      map_add' := map_add b
      map_smul' := fun r y ↦ by
        change b (r • y) = rescaleEquiv q r • b y
        rw [rescaleEquiv_apply]
        apply b.map_smul_of_map_T_one_smul
        intro z
        have hT (y : M) : (T 1 : K[T;T⁻¹]) • y = a (of (ofAdd x)) y := DFunLike.congr_fun hx y
        rw [rescale_T, zpow_one, mul_smul, laurentPolynomialC_smul, hT, hT]
        have hmul := congrArg a (oriented_boundary_mul o h q w x)
        rw [map_mul, map_smul, map_mul, hw, zpow_one] at hmul
        exact LinearMap.congr_fun hmul z }
  have hb : Bijective F := (isUnit_map_ofAdd a (o.intersectionForm w)).smul_bijective
  obtain ⟨hG, hσ⟩ := IsLocalizedModule.bijective_and_surjective_of_semiconj L L f f
    (e := (rescaleEquiv q).toRingEquiv) (MulEquivClass.map_nonZeroDivisors (rescaleEquiv q))
    hb (G := G) (fun y ↦ hg y)
  exact ⟨hG, fun _ ↦ hσ⟩

end

end QPainleve.IntegralTorus
