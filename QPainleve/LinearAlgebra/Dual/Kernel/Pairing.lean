/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.Projective
public import QPainleve.RingTheory.LocalProperties.Fiber.Pairing

/-! # Evaluation on a line of solutions of a linear system -/

public section

open Function Module TensorProduct

universe u

namespace LinearMap

variable {R : Type u} {M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) [Projective R (Dual R M ⧸ range d.dualMap)]
    (b : M →ₗ[R] V →ₗ[R] W)

/-- The extended pairing evaluated at a vector of the extended kernel
is evaluation at the corresponding solution of the extended system. -/
theorem baseChange₂_comp_ker_subtype (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] ker d) :
    (b.comp (ker d).subtype).baseChange₂ S x =
      b.baseChange₂ S (d.kerBaseChangeEquivOfProjectiveDualCoker S x).val := by
  have he := DFunLike.congr_fun
    (d.subtype_comp_kerBaseChangeEquivOfProjectiveDualCoker S) x
  change (d.kerBaseChangeEquivOfProjectiveDualCoker S x).val =
    (ker d).subtype.baseChange S x at he
  have hb : b.comp (ker d).subtype = b.compl₁₂ (ker d).subtype LinearMap.id := by
    ext
    rfl
  rw [he, hb, baseChange₂_compl₁₂, LinearMap.baseChange_id]
  ext
  rfl

/-- If the kernel is a line and the dual cokernel is projective, bijectivity
of evaluation is detected on the nonzero solutions of the geometric fibres. -/
theorem bijective_lift_ker_iff_forall_bijective_baseChange₂
    [Module.Invertible R (ker d)] [Module.Finite R V] [Module.Finite R W] [Projective R W] :
    Bijective (TensorProduct.lift (b.comp (ker d).subtype)) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∀ x : K ⊗[R] M,
        x ∈ ker (d.baseChange K) → x ≠ 0 → Bijective (b.baseChange₂ K x) := by
  rw [bijective_lift_iff_forall_bijective_baseChange₂]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  let e := d.kerBaseChangeEquivOfProjectiveDualCoker K
  constructor
  · intro hb x hx hn
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have hxy : (e y).val = x := congrArg Subtype.val hy
    have hny : y ≠ 0 := by
      rintro rfl
      exact hn (by simp [← hxy])
    rw [← hxy, ← baseChange₂_comp_ker_subtype]
    exact hb y hny
  · intro hb y hy
    rw [baseChange₂_comp_ker_subtype]
    exact hb _ (e y).property (by simpa using hy)

end LinearMap
