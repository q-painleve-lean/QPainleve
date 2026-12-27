/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.SemilinearCentralizer
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.Artinian.Module

/-!
# Schur's lemma for semilinear operators

The endomorphisms commuting with the operator form a finite-dimensional algebra
over the fixed field. Simplicity turns a spectral value in this algebra into a
scalar description of the original endomorphism.
-/

public section

open TauCeti Module

/-- An endomorphism commuting with a simple semilinear equivalence is a scalar
when the fixed field of the automorphism is algebraically closed. -/
theorem Function.Commute.exists_eq_smul_one_of_semilinear
    {k L V : Type*} [Field k] [IsAlgClosed k] [Field L] [AddCommGroup V]
    [Module L V] [FiniteDimensional L V] (ι : k →+* L)
    {σ τ : L →+* L} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (hσ : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    {F : V ≃ₛₗ[σ] V} {f : End L V}
    (hs : ∀ W : Submodule L V, Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Commute F f) : ∃ c : k, f = ι c • (1 : End L V) := by
  by_cases hv : Subsingleton V
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hv
  let := ι.toAlgebra
  let := Module.compHom V (algebraMap k L)
  have : IsScalarTower k L V := IsScalarTower.of_compHom _ _ _
  have hι (c : k) : σ (algebraMap k L c) = algebraMap k L c := (hσ _).mpr ⟨c, rfl⟩
  let A := semilinearCentralizer k σ hι F.toLinearMap
  have : FiniteDimensional k A := finiteDimensional_semilinearCentralizer
    (fun x hx ↦ (hσ x).mp hx) (by
      change Submodule.span L (Set.range F) = ⊤
      rw [Set.range_eq_univ.mpr F.surjective, Submodule.span_univ])
  let g : A := ⟨f, mem_semilinearCentralizer_iff.mpr fun x ↦ (h x).symm⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k g
  let d := algebraMap k A c - g
  have hd : ∀ x, d.val (F x) = F (d.val x) :=
    mem_semilinearCentralizer_iff.mp d.property
  have hker : Set.MapsTo F (LinearMap.ker d.val) (LinearMap.ker d.val) := by
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    rw [hd, hx, map_zero]
  rcases hs _ hker with hz | ht
  · exfalso
    apply hc
    have : IsArtinianRing A := .of_finite k A
    apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
    have hsurj := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hz)
    intro a b hab
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    exact DFunLike.congr_fun (congrArg Subtype.val hab) y
  · refine ⟨c, LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker d.val by rw [ht]; exact trivial)
    change ι c • x - f x = 0 at hx
    exact (sub_eq_zero.mp hx).symm

namespace Function.Semiconj

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  [AddCommGroup W] [Module L W] [FiniteDimensional L W] {σ : L →+* L}
  {H : W →ₛₗ[σ] W} {f g : V →ₗ[L] W}

/-- A nonzero intertwiner from a simple semilinear operator to an operator of the
same finite rank is bijective. Only the source operator needs to be simple. -/
theorem bijective_of_semilinear {F : V →ₛₗ[σ] V} (h : Function.Semiconj f F H)
    (hs : ∀ U : Submodule L V, Set.MapsTo F U U → U = ⊥ ∨ U = ⊤)
    (hd : finrank L V = finrank L W) (hf : f ≠ 0) : Function.Bijective f := by
  have hk : Set.MapsTo F (LinearMap.ker f) (LinearMap.ker f) := by
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, h, show f x = 0 from hx, map_zero]
  rcases hs _ hk with hb | ht
  · have hi := LinearMap.ker_eq_bot.mp hb
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  · exact (hf (LinearMap.ker_eq_top.mp ht)).elim

/-- Over algebraically closed constants, a nonzero intertwiner from a simple
semilinear equivalence generates all intertwiners to an operator of the same
finite rank, with a unique scalar in the fixed field. -/
theorem iff_existsUnique_smul_of_semilinear {k : Type*} [Field k] [IsAlgClosed k]
    (ι : k →+* L) {τ : L →+* L} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (hσ : ∀ z, σ z = z ↔ z ∈ Set.range ι)
    {F : V ≃ₛₗ[σ] V}
    (hs : ∀ U : Submodule L V, Set.MapsTo F U U → U = ⊥ ∨ U = ⊤)
    (hd : finrank L V = finrank L W) (h : Function.Semiconj f F H) (hf : f ≠ 0) :
    Function.Semiconj g F H ↔ ∃! c : k, g = ι c • f := by
  constructor
  case mpr =>
    rintro ⟨c, rfl, _⟩ x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h x, map_smulₛₗ, (hσ _).mpr ⟨c, rfl⟩]
  intro hg
  have hi := bijective_of_semilinear (F := F.toLinearMap) h hs hd hf
  let e := LinearEquiv.ofBijective f hi
  let d := e.symm.toLinearMap.comp g
  have hd' (x) : f (d x) = g x := e.apply_symm_apply _
  have hc : Function.Commute F d := by
    intro x
    apply hi.injective
    rw [h, hd', hd', hg]
  obtain ⟨c, hc⟩ := Function.Commute.exists_eq_smul_one_of_semilinear
    (F := F) (f := d) ι hσ hs hc
  have he : g = ι c • f := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.smul_apply, ← hd', hc]
    simp
  refine ⟨c, he, fun y hy ↦ ?_⟩
  exact ι.injective (smul_left_injective L hf (hy.symm.trans he))

end Function.Semiconj
