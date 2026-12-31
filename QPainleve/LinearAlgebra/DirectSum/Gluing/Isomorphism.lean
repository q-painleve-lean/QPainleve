/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Adjacent
public import Mathlib.RingTheory.Length
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Length

/-!
# Detecting isomorphisms of gluings on one side of each edge

A vertexwise isomorphism descending to the gluing can still kill classes.
To construct an inverse, it suffices to lift the image of the left leg of
each edge. Injectivity of the opposite vertex forces the right leg to
match as well. On an integer chain the remaining test compares lengths.
-/

public section

open LinearMap Submodule

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [Ring R]

section

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H H' : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    [∀ i, AddCommGroup (H' i)] [∀ i, Module R (H' i)]
    {K K' : E → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)] {s t : E → V}
    {l : ∀ i, K i →ₗ[R] H (s i)} {r : ∀ i, K i →ₗ[R] H (t i)}
    {l' : ∀ i, K' i →ₗ[R] H' (s i)} {r' : ∀ i, K' i →ₗ[R] H' (t i)}

local notation "ι" => vertex H s t l r
local notation "ι'" => vertex H' s t l' r'

/-- The vertexwise inverse descends if each target left leg lifts to the
source left leg and the opposite vertices embed in the target gluing. -/
theorem bijective_of_comap_range_le (g : Gluing H s t l r →ₗ[R] Gluing H' s t l' r')
    (f : ∀ i, H i ≃ₗ[R] H' i) (hg : ∀ i x, g (ι i x) = ι' i (f i x))
    (hi : ∀ e, Function.Injective (ι' (t e)))
    (hl : ∀ e, (range (l' e)).comap (f (s e)).toLinearMap ≤ range (l e)) :
    Function.Bijective g := by
  let m := fun i ↦ (ι i).comp (f i).symm.toLinearMap
  have hm (e) (x) : m (s e) (l' e x) = m (t e) (r' e x) := by
    have hu : (f (s e)).symm (l' e x) ∈ (range (l' e)).comap (f (s e)).toLinearMap := by
      rw [mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact mem_range_self _ _
    obtain ⟨y, hy⟩ := hl e hu
    have h : ι (s e) (l e y) = ι (t e) (r e y) := vertex_left_eq_vertex_right H s t l r e y
    have hr : r e y = (f (t e)).symm (r' e x) := by
      apply (f (t e)).injective
      apply hi e
      rw [LinearEquiv.apply_symm_apply, ← hg, ← h, hg, hy, LinearEquiv.apply_symm_apply]
      exact vertex_left_eq_vertex_right H' s t l' r' e x
    simp only [m, comp_apply, LinearEquiv.coe_toLinearMap, ← hy, ← hr, h]
  let d := lift H' s t l' r' m hm
  have hd : d.comp g = LinearMap.id := by
    apply hom_ext H s t l r
    intro i x
    simp [d, m, hg]
  have hd' : g.comp d = LinearMap.id := by
    apply hom_ext H' s t l' r'
    intro i x
    simp [d, m, hg]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨d, DFunLike.congr_fun hd, DFunLike.congr_fun hd'⟩

end

variable {H H' : ℤ → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    [∀ i, AddCommGroup (H' i)] [∀ i, Module R (H' i)]
    {K K' : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)]
    {l : ∀ i, K i →ₗ[R] H i} {r : ∀ i, K i →ₗ[R] H (i + 1)}
    {l' : ∀ i, K' i →ₗ[R] H' i} {r' : ∀ i, K' i →ₗ[R] H' (i + 1)}

local notation "ι" => vertex H id (· + 1) l r
local notation "ι'" => vertex H' id (· + 1) l' r'
local notation "W" => Gluing H id (· + 1) l r
local notation "W'" => Gluing H' id (· + 1) l' r'

/-- For embedded target vertices and left edge images of finite colength,
a vertexwise isomorphism induces an isomorphism of integer gluings
precisely when it preserves these colengths. -/
theorem bijective_iff_length_quotient_eq (g : W →ₗ[R] W') (f : ∀ i, H i ≃ₗ[R] H' i)
    (hg : ∀ i x, g (ι i x) = ι' i (f i x))
    (hi' : ∀ i, Function.Injective (ι' i))
    (hf : ∀ i, Module.length R (H i ⧸ range (l i)) ≠ ⊤) :
    Function.Bijective g ↔
      ∀ i, Module.length R (H i ⧸ range (l i)) = Module.length R (H' i ⧸ range (l' i)) := by
  have hm (i) : range (l i) ≤ (range (l' i)).comap (f i).toLinearMap :=
    mapsTo_range_of_vertex i g (fun i ↦ f i) hg ((ker_eq_bot.mpr (hi' i)).le.trans bot_le)
  constructor
  · intro hb i
    have hi (j) : Function.Injective (ι j) := by
      intro x y he
      apply (f j).injective
      apply hi' j
      rw [← hg, ← hg, he]
    let d := LinearEquiv.ofBijective g hb
    have hd (j) (y) : d.symm (ι' j y) = ι j ((f j).symm y) := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, hg,
        LinearEquiv.apply_symm_apply]
    have h : range (l' i) ≤ (range (l i)).comap (f i).symm.toLinearMap :=
      mapsTo_range_of_vertex i d.symm (fun j ↦ (f j).symm) hd
        ((ker_eq_bot.mpr (hi i)).le.trans bot_le)
    rw [← map_le_iff_le_comap, ← comap_equiv_eq_map_symm] at h
    rw [le_antisymm (hm i) h]
    exact length_quotient_comap_of_surjective _ (f i).surjective _
  · intro he
    apply bijective_of_comap_range_le g f hg (fun i ↦ hi' (i + 1))
    intro i
    apply (mapQ_injective_iff _ _ _ (hm i)).mp
    exact (injective_iff_surjective_of_length_eq _ (hf i) (he i)).mpr
      (mapQ_surjective _ _ _ _ (f i).surjective)

end QPainleve.DirectSum.Gluing
