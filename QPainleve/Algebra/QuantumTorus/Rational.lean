/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent
public import QPainleve.Algebra.Polynomial.Laurent.InvariantSubmodule
public import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing

/-! # Rational invariant subspaces of an integral torus representation -/

public noncomputable section

open scoped nonZeroDivisors LaurentPolynomial
open LaurentPolynomial Submodule Module

namespace QPainleve.IntegralTorus.Operators

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {q : Kˣ}
    (p : Operators q (Module.End K M))
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M] [Module.Finite K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = p.X.val)
    (hq : ¬ IsOfFinOrder q)
    {L N : Type*} [Field L] [Algebra K[T;T⁻¹] L] [IsFractionRing K[T;T⁻¹] L]
    [AddCommGroup N] [Module K[T;T⁻¹] N] [Module L N] [IsScalarTower K[T;T⁻¹] L N]
    {f : M →ₗ[K[T;T⁻¹]] N} [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {τ : L →+* L} {G : N →ₛₗ[τ] N} (he : Function.Semiconj f p.F.val G)

omit [Module.Finite K[T;T⁻¹] M] [Algebra K[T;T⁻¹] L] [IsFractionRing K[T;T⁻¹] L]
    [IsScalarTower K[T;T⁻¹] L N] [IsLocalizedModule K[T;T⁻¹]⁰ f] in
private theorem semiconj_laurentShift (he : Function.Semiconj f p.F.val G) :
    Function.Semiconj f (p.laurentShift hx) G := by
  intro x
  rw [laurentShift_apply, he x]

/-- All torus submodules correspond to the rational invariant subspaces by
localization and inverse image. The rational model can be any realization
of the localized module carrying the extension of the shift. -/
def rationalOrderIso :
    {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P} ≃o
      {V : Submodule L N // Set.MapsTo G V V} :=
  (p.laurentOrderIso hx).trans (invariantLocalizedOrderIso K[T;T⁻¹]⁰
    (p.semiconj_laurentShift hx he)
    (isClosed_saturation_of_mapsTo hq (p.laurentShift_bijective hx).2))

/-- The forward map is the rational span of the given subspace. -/
@[simp]
theorem rationalOrderIso_apply
    (P : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (p.rationalOrderIso hx hq he P).val = span L (f '' P.val) := by
  rw [rationalOrderIso, OrderIso.trans_apply, invariantLocalizedOrderIso_apply,
    localized'_eq_span, ← coe_restrictScalars K, laurentOrderIso_apply]

/-- The inverse map takes the full preimage in the original representation. -/
@[simp]
theorem rationalOrderIso_symm_apply (V : {V : Submodule L N // Set.MapsTo G V V}) :
    ((p.rationalOrderIso hx hq he).symm V).val =
      ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K := by
  rw [rationalOrderIso, OrderIso.symm_trans_apply, laurentOrderIso_symm_apply,
    invariantLocalizedOrderIso_symm_apply]

/-- The dimension of a rational invariant subspace is the Laurent rank of the
corresponding torus submodule. -/
theorem finrank_rationalOrderIso
    (P : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    finrank L (p.rationalOrderIso hx hq he P).val =
      finrank K[T;T⁻¹] (p.laurentOrderIso hx P).val := by
  rw [rationalOrderIso, OrderIso.trans_apply, invariantLocalizedOrderIso_apply]
  exact finrank_localized' L le_rfl f _

/-- Rationalization detects the zero torus submodule. -/
@[simp↓]
theorem rationalOrderIso_eq_bot_iff
    (P : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (p.rationalOrderIso hx hq he P).val = ⊥ ↔ P.val = ⊥ := by
  let B : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P} :=
    ⟨⊥, fun a x h ↦ (congrArg (p.lift a) (show x = 0 from h)).trans (map_zero _)⟩
  have hb : (p.rationalOrderIso hx hq he B).val = ⊥ := by
    rw [rationalOrderIso_apply]
    simp [B]
  rw [← hb, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]
  exact Subtype.ext_iff

/-- Rationalization detects the full torus submodule. -/
@[simp↓]
theorem rationalOrderIso_eq_top_iff
    (P : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (p.rationalOrderIso hx hq he P).val = ⊤ ↔ P.val = ⊤ := by
  let T' : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P} :=
    ⟨⊤, fun _ _ _ ↦ Submodule.mem_top⟩
  have ht : (p.rationalOrderIso hx hq he T').val = ⊤ := by
    rw [rationalOrderIso_apply]
    exact (localized'_eq_span L K[T;T⁻¹]⁰ f ⊤).symm.trans (localized'_top _ _ _)
  rw [← ht, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]
  exact Subtype.ext_iff

/-- The nonzero proper submodules tested by stability correspond exactly
to dimensions strictly between zero and the rational rank. -/
theorem rationalOrderIso_finrank_iff
    (P : {P : Submodule K M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (0 < finrank L (p.rationalOrderIso hx hq he P).val ∧
      finrank L (p.rationalOrderIso hx hq he P).val < finrank L N) ↔
      P.val ≠ ⊥ ∧ P.val ≠ ⊤ := by
  have : Module.Finite L N := Module.Finite.of_isLocalizedModule K[T;T⁻¹]⁰ f
  rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, rationalOrderIso_eq_bot_iff,
    ne_eq (P.val) ⊤, ← p.rationalOrderIso_eq_top_iff hx hq he P]
  exact and_congr_right' ⟨fun h ht ↦ h.ne (eq_top_iff_finrank_eq.mp ht), finrank_lt⟩

end QPainleve.IntegralTorus.Operators
