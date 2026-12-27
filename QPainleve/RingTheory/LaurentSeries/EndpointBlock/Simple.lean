/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicVector
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Simplicity of a cyclic endpoint block

Transport the primitive shift to finite indices and use cyclicity of every
nonzero vector. This works even for dilation of finite order.
-/

public section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries Fin.CommRing

namespace QPainleve.EndpointBlock

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] {p τ : Kˣ} {a ℓ n : ℤ}
  {W : Submodule K⸨X⸩ (ZMod m → K⸨X⸩)}

/-- A primitive cyclic block has no proper nonzero forward stable subspace. -/
theorem eq_bot_or_eq_top_of_stable
    (h : (m : ℤ) * ℓ + a * n = 1) (hw : Set.MapsTo (frobenius m p τ a ℓ n) W W) :
    W = ⊥ ∨ W = ⊤ := by
  let e := LinearEquiv.piCongrLeft' K⸨X⸩ (fun _ ↦ K⸨X⸩) (ZMod.finEquiv m).toEquiv
  let D : AddMonoid.End (Fin m → K⸨X⸩) := e.symm.toLinearMap.toAddMonoidHom.comp
    ((frobenius m p τ a ℓ n).toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom)
  have hc : IsCoprime a (m : ℤ) := ⟨n, ℓ, by linear_combination h⟩
  let u (i : Fin m) : K⸨X⸩ :=
    single ((a + i.val) / m) (↑(weight τ a ℓ n (ZMod.finEquiv m i)) : K)
  have hd (x) (i : Fin m) : D x (i + a) = u i * rescale p (x i) := by
    change e.symm (frobenius m p τ a ℓ n (e x)) (i + a) = _
    rw [show ∀ y i, e.symm y i = y (ZMod.finEquiv m i) from fun y i ↦ by
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      exact (congrArg z ((ZMod.finEquiv m).symm_apply_apply i)).symm]
    rw [map_add, map_intCast, frobenius_apply_add]
    change _ * rescale p (x ((ZMod.finEquiv m).symm (ZMod.finEquiv m i))) = _
    rw [RingEquiv.symm_apply_apply]
    simp only [u, ZMod.finEquiv_apply, ZMod.val_natCast_of_lt i.isLt]
  have hw' (x) (hx : x ∈ W.comap e.toLinearMap) : D x ∈ W.comap e.toLinearMap := by
    change e (e.symm _) ∈ W
    rw [e.apply_symm_apply]
    exact hw hx
  have hr := TauCeti.eq_bot_or_eq_top_of_forall_isCyclicVector (fun x hx ↦
    ⟨m, isCyclicVector_of_rescale_shift ⟨m, NeZero.pos m⟩ a
      (by simpa using Int.isCoprime_iff_nat_coprime.mp hc) D p u
      (fun i ↦ orderTop_single (Units.ne_zero _)) hd x hx⟩) _ hw'
  rw [← Submodule.map_comap_eq_of_surjective e.surjective W]
  rcases hr with h | h
  · exact Or.inl (h ▸ Submodule.map_bot _)
  · right
    rw [h]
    exact (Submodule.map_top e.toLinearMap).trans (LinearMap.range_eq_top.mpr e.surjective)

end QPainleve.EndpointBlock
