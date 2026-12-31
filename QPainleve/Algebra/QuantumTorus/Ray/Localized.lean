/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Invariant
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.Span.Basic
import QPainleve.Algebra.Module.LocalizedModule.Invariant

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
  rw [forall_mem_invtSubmodule_iff_map_eq hw he,
    ← (comap_injective_of_surjective hb.surjective).eq_iff,
    comap_map_eq_of_injective hb.injective, eq_comm, Submodule.ext_iff,
    comap_eq_iff_forall_mem_of_isLocalizedModule p hg V]
  rfl

include hw hx hg p in
/-- The full preimage is the greatest torus-invariant submodule whose
image spans the prescribed invariant subspace. -/
theorem isGreatest_comap_with_span_image_eq {V : Submodule L W} (hv : V.comap G = V) :
    IsGreatest {S : Submodule K M | (∀ l, S ∈ (a l).invtSubmodule) ∧ span L (f '' S) = V}
      (((V.restrictScalars R).comap f).restrictScalars K) := by
  refine ⟨⟨(forall_mem_invtSubmodule_comap_iff hw hx p f hg V).mpr hv, ?_⟩, ?_⟩
  · simpa only [localized'_eq_span, coe_restrictScalars] using (localized'gi L p f).l_u_eq V
  · rintro S ⟨-, hs⟩
    exact (span_image_le_iff (p := V) (f := f)).mp hs.le

end QPainleve.IntegralTorus
