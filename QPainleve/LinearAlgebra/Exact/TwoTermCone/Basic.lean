/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Prod.FiberProduct
import TauCeti.LinearAlgebra.Prod.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The kernel and cokernel sequence of a square of modules

For a commutative square with rows `r` and `s` and columns `f` and `g`,
the total complex has differentials `(f,r)` and `(s,-g)`. Its middle homology
fits between the cokernel on row kernels and the kernel on row cokernels,
even when the four ambient modules have infinite rank.
-/

public noncomputable section

open Function LinearMap Submodule

namespace LinearMap.TwoTermCone

variable {R A B U E : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup U] [Module R U]
    [AddCommGroup E] [Module R E] (f : A →ₗ[R] B) (r : A →ₗ[R] U)
    (s : B →ₗ[R] E) (g : U →ₗ[R] E) (h : s.comp f = g.comp r)

/-- Middle homology of the total complex of the square. -/
abbrev Middle := (ker (s.coprod (-g))).Subquotient (range (f.prod r))

/-- The column map on row kernels. -/
def onKernels (h : s.comp f = g.comp r) : ker r →ₗ[R] ker s :=
  f.restrict fun _ hx ↦ LinearMap.map_mem_ker_of_comp_eq f h.symm hx

/-- The column map on row cokernels. -/
def onCokernels (h : s.comp f = g.comp r) : (U ⧸ range r) →ₗ[R] (E ⧸ range s) :=
  (range r).mapQ (range s) g (LinearMap.range_le_comap_range_of_comp_eq h.symm)

@[simp] theorem onKernels_apply (x : ker r) : (onKernels f r s g h x).val = f x.val := by rfl

@[simp] theorem onCokernels_mk (x : U) :
    onCokernels f r s g h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) := by
  rw [onCokernels, Submodule.mapQ_apply]

/-- Insert a section of the second row in degree one of the total complex. -/
def fromKernel : ker s →ₗ[R] Middle f r s g :=
  ((range (f.prod r)).comap (ker (s.coprod (-g))).subtype).mkQ.comp
    (LinearMap.fiberProductInlOfComp g (LinearMap.exact_subtype_ker_map s).linearMap_comp_eq_zero)

@[simp] theorem fromKernel_apply (x : ker s) :
    fromKernel f r s g x = Submodule.Quotient.mk
      (⟨(x.val, 0), by simp [mem_ker.mp x.property]⟩ : ker (s.coprod (-g))) := by
  rw [fromKernel, LinearMap.comp_apply, mkQ_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.coe_fiberProductInlOfComp_apply ..))

private theorem comap_range_prod_le_comap_range :
    (range (f.prod r)).comap (ker (s.coprod (-g))).subtype ≤ (range r).comap
      ((LinearMap.snd R B U).comp (ker (s.coprod (-g))).subtype) := by
  rw [Submodule.comap_comp]
  exact Submodule.comap_mono (LinearMap.range_le_comap_range_of_comp_eq
    (f := LinearMap.id) (LinearMap.snd_comp_prod f r))

/-- Project a cycle to the cokernel of the first row. -/
def toCokernel : Middle f r s g →ₗ[R] U ⧸ range r :=
  ((range (f.prod r)).comap (ker (s.coprod (-g))).subtype).mapQ (range r)
    ((LinearMap.snd R B U).comp (ker (s.coprod (-g))).subtype) (comap_range_prod_le_comap_range ..)

@[simp] theorem toCokernel_mk (x : ker (s.coprod (-g))) :
    toCokernel f r s g (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.val.2 := by
  rw [toCokernel, mapQ_apply]
  rfl

/-- The cokernel of the second row maps onto degree two of the total complex. -/
def toTop : (E ⧸ range s) →ₗ[R] E ⧸ range (s.coprod (-g)) :=
  Submodule.factor (by rw [range_coprod]; exact le_sup_left)

@[simp] theorem toTop_mk (x : E) :
    toTop s g (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by rfl

theorem surjective_toTop : Surjective (toTop s g) := by
  rw [toTop]
  exact Submodule.factor_surjective _

/-- The cocycle relation puts every first differential in the second kernel. -/
theorem range_prod_le_ker_coprod_neg (h : s.comp f = g.comp r) :
    range (f.prod r) ≤ ker (s.coprod (-g)) := by
  rw [LinearMap.range_le_ker_iff, LinearMap.coprod_comp_prod, LinearMap.neg_comp, h, add_neg_cancel]

/-- Degree zero of the total complex is the kernel on row kernels. -/
def kerProdEquiv : ker (f.prod r) ≃ₗ[R] ker (onKernels f r s g h) :=
  (comapSubtypeEquivOfLe (LinearMap.ker_prod_le_ker_right f r)).symm.trans
    (LinearEquiv.ofEq _ _ (by
      rw [onKernels, ker_restrict, ker_prod, comap_inf, comap_subtype_self, inf_top_eq]))

@[simp] theorem kerProdEquiv_apply (x : ker (f.prod r)) :
    ((kerProdEquiv f r s g h x).val : A) = x.val := by
  rfl

@[simp] theorem kerProdEquiv_symm_apply (x : ker (onKernels f r s g h)) :
    ((kerProdEquiv f r s g h).symm x).val = x.val.val := by
  rfl

theorem exact_onKernels_fromKernel :
    Exact (onKernels f r s g h) (fromKernel f r s g) := by
  intro x
  rw [fromKernel_apply, Subquotient.mk_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, mem_ker.mpr (congrArg Prod.snd ha)⟩, Subtype.ext (congrArg Prod.fst ha)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, Prod.ext rfl (mem_ker.mp a.property)⟩

/-- A class which projects to zero on the first row is represented by a cycle
supported entirely on the second row. -/
theorem exact_fromKernel_toCokernel (h : s.comp f = g.comp r) :
    Exact (fromKernel f r s g) (toCokernel f r s g) := by
  let K := ker (s.coprod (-g))
  let q := (range (f.prod r)).comap K.subtype
  have he := LinearMap.exact_fiberProductInlOfComp g (LinearMap.exact_subtype_ker_map s)
  let π := (LinearMap.snd R B U).comp K.subtype
  have hm := he.exact_mapQ_iff (p := ⊥) bot_le (comap_range_prod_le_comap_range f r s g)
  have hmap : range r ≤ q.map π := by
    dsimp only [π, q]
    rw [Submodule.map_comp, Submodule.map_comap_subtype,
      inf_eq_right.mpr (range_prod_le_ker_coprod_neg f r s g h), ← LinearMap.range_comp,
      LinearMap.snd_comp_prod]
  have hx := hm.mpr (inf_le_right.trans hmap)
  have heq := (Submodule.mkQ_surjective (⊥ : Submodule R (ker s))).comp_exact_iff_exact.mpr hx
  rw [Submodule.mapQ_mkQ] at heq
  exact heq

theorem exact_toCokernel_onCokernels :
    Exact (toCokernel f r s g) (onCokernels f r s g h) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ u =>
    constructor
    · rw [onCokernels_mk, Quotient.mk_eq_zero]
      rintro ⟨b, hb⟩
      exact ⟨Submodule.Quotient.mk ⟨(b, u), by simp [hb]⟩, toCokernel_mk ..⟩
    · rintro ⟨w, hw⟩
      induction w using Submodule.Quotient.induction_on with
      | _ x =>
        rw [← hw, toCokernel_mk, onCokernels_mk, Quotient.mk_eq_zero]
        have hx := mem_ker.mp x.property
        rw [coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hx
        exact ⟨x.val.1, hx⟩

theorem exact_onCokernels_toTop :
    Exact (onCokernels f r s g h) (toTop s g) := by
  rw [LinearMap.exact_iff, onCokernels, toTop, Submodule.factor,
    ker_mapQ, comap_id, range_mapQ, range_coprod, range_neg, Submodule.map_sup,
    mkQ_map_self, bot_sup_eq]

/-- Exactness in the middle is equivalent to surjectivity on row kernels
and injectivity on row cokernels. The end groups may both be nonzero. -/
theorem exact_prod_coprod_neg_iff :
    Exact (f.prod r) (s.coprod (-g)) ↔
      Surjective (onKernels f r s g h) ∧ Injective (onCokernels f r s g h) := by
  rw [LinearMap.exact_iff, le_antisymm_iff,
    and_iff_left (range_prod_le_ker_coprod_neg f r s g h),
    ← Submodule.Subquotient.subsingleton_iff]
  have hl := Function.Exact.surjective_iff_injective
    (g := (fromKernel f r s g).toAddMonoidHom) (h := (toCokernel f r s g).toAddMonoidHom)
    (exact_onKernels_fromKernel f r s g h) (exact_fromKernel_toCokernel f r s g h)
  have hr := Function.Exact.surjective_iff_injective
    (g := (toCokernel f r s g).toAddMonoidHom) (h := (onCokernels f r s g h).toAddMonoidHom)
    (exact_fromKernel_toCokernel f r s g h) (exact_toCokernel_onCokernels f r s g h)
  refine Iff.trans ?_ (and_congr hl.symm hr)
  constructor
  · intro hm
    exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩
  · rintro ⟨hi, hs⟩
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨w, rfl⟩ := hs z
    exact hi <| ((exact_fromKernel_toCokernel f r s g h).apply_apply_eq_zero w).trans
      (map_zero (toCokernel f r s g)).symm

end LinearMap.TwoTermCone
