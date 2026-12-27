/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.KernelSquare
public import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Exact

/-!
# Eliminating a pair of lattices from a three-term complex

Suppose the second differential is `(x,y) ↦ f x + g y` and `g` maps `L` bijectively
to `L'`. In the middle term we keep the first summand and replace the second by
its quotient by `L`. At the right we quotient by `L'`. This preserves all three
cohomology groups, over an arbitrary ring and without finiteness hypotheses.

For the complex of local deformations one takes `f` to be expansion at the ends
and `g` to be minus the local difference operator. The first map may include
horizontal sections at the ends.
-/

public noncomputable section

open Function Submodule

namespace LinearMap

variable {R A B M N : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {g : M →ₗ[R] N} {L : Submodule R M} {L' : Submodule R N}

section

variable [AddCommMonoid B] [Module R B] (f : B →ₗ[R] N)

/-- The truncated second differential. -/
def coprodMapQ (h : Set.MapsTo g L L') : (B × (M ⧸ L)) →ₗ[R] (N ⧸ L') :=
  (L'.mkQ.comp f).coprod (L.mapQ L' g h)

@[simp] theorem coprodMapQ_apply_mk (h : Set.MapsTo g L L') (x : B) (y : M) :
    coprodMapQ f h (x, Submodule.Quotient.mk y) = Submodule.Quotient.mk (f x + g y) := by
  change L ≤ L'.comap g at h
  simp only [coprodMapQ, coprod_apply, comp_apply, mkQ_apply, mapQ_apply, Quotient.mk_add]

/-- Passing to the two quotients commutes with the second differential. -/
theorem coprodMapQ_comp_prodMap_mkQ (h : Set.MapsTo g L L') :
    (coprodMapQ f h).comp (id.prodMap L.mkQ) = L'.mkQ.comp (f.coprod g) :=
  LinearMap.ext fun ⟨x, y⟩ ↦ coprodMapQ_apply_mk f h x y

private theorem ker_prodMap_mkQ_eq_image :
    (ker ((id : B →ₗ[R] B).prodMap L.mkQ) : Set (B × M)) = (inr R B M) '' (L : Set M) := by
  rw [ker_prodMap, ker_id, ker_mkQ, ← Submodule.map_inr]
  rfl

/-- On the kernels of projection, the differential is precisely the lattice bijection. -/
theorem bijOn_coprod_ker_prodMap_mkQ (hg : Set.BijOn g L L') :
    Set.BijOn (f.coprod g) (ker ((id : B →ₗ[R] B).prodMap L.mkQ)) (ker L'.mkQ) := by
  rw [ker_prodMap_mkQ_eq_image, ker_mkQ, ← Set.bijOn_comp_iff inr_injective.injOn]
  simpa only [← coe_comp, coprod_inr] using hg

variable {a : A →ₗ[R] B × M}

/-- Truncating a complex still gives a complex. -/
theorem range_prodMap_mkQ_comp_le_ker_coprodMapQ (h : Set.MapsTo g L L')
    (ha : range a ≤ ker (f.coprod g)) :
    range ((id.prodMap L.mkQ).comp a) ≤ ker (coprodMapQ f h) := by
  rw [range_le_ker_iff, ← comp_assoc, coprodMapQ_comp_prodMap_mkQ, comp_assoc,
    range_le_ker_iff.mp ha, comp_zero]

/-- The truncated complex has the same degree-zero cycles. -/
theorem ker_prodMap_mkQ_comp_eq (hi : Set.InjOn g L) (ha : range a ≤ ker (f.coprod g)) :
    ker ((id.prodMap L.mkQ).comp a) = ker a := by
  have h : Set.InjOn (f.coprod g)
      (ker ((id : B →ₗ[R] B).prodMap L.mkQ)) := by
    rw [ker_prodMap_mkQ_eq_image, ← Set.InjOn.comp_iff inr_injective.injOn, ← coe_comp,
      coprod_inr]
    exact hi
  apply ker_comp_eq_ker_of_disjoint
  refine Disjoint.mono_left ha (Disjoint.symm (disjoint_ker.mpr ?_))
  exact fun x hx hzero ↦ h hx (Submodule.zero_mem _) (hzero.trans (map_zero _).symm)

end

variable [AddCommGroup B] [Module R B] (f : B →ₗ[R] N) {a : A →ₗ[R] B × M}

/-- Project the class of a cycle to its class modulo the two lattices. -/
def coprodMapQH1Equiv (hg : Set.BijOn g L L') (ha : range a ≤ ker (f.coprod g)) :
    (ker (f.coprod g)).Subquotient (range a) ≃ₗ[R]
      (ker (coprodMapQ f hg.mapsTo)).Subquotient (range ((id.prodMap L.mkQ).comp a)) :=
  subquotientKerEquivOfBijOn (coprodMapQ_comp_prodMap_mkQ f hg.mapsTo)
    (surjective_prodMap surjective_id L.mkQ_surjective)
    (bijOn_coprod_ker_prodMap_mkQ f hg) ha (range_comp _ _).symm

@[simp] theorem coprodMapQH1Equiv_mk (hg : Set.BijOn g L L')
    (ha : range a ≤ ker (f.coprod g))
    (x : ker (f.coprod g)) :
    coprodMapQH1Equiv f hg ha (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(id.prodMap L.mkQ) x.val,
        map_mem_ker_of_comp_eq _ (coprodMapQ_comp_prodMap_mkQ f hg.mapsTo).symm x.property⟩ :
        ker (coprodMapQ f hg.mapsTo)) := by
  exact subquotientKerEquivOfBijOn_mk _ _ _ _ _ _

/-- A lift satisfying the original equation represents the inverse class. -/
theorem coprodMapQH1Equiv_symm_mk (hg : Set.BijOn g L L') (ha : range a ≤ ker (f.coprod g))
    {x : ker (f.coprod g)} {y : ker (coprodMapQ f hg.mapsTo)}
    (he : (id.prodMap L.mkQ) x.val = y.val) :
    (coprodMapQH1Equiv f hg ha).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk x :=
  subquotientKerEquivOfBijOn_symm_mk _ _ _ _ _ he

/-- Quotienting the equations by the second lattice identifies obstruction spaces. -/
def coprodMapQCokernelEquiv (h : Set.MapsTo g L L') (hs : Set.SurjOn g L L') :
    (N ⧸ range (f.coprod g)) ≃ₗ[R] ((N ⧸ L') ⧸ range (coprodMapQ f h)) :=
  let he := (exact_prod_coprod_iff_surjOn_ker (coprodMapQ_comp_prodMap_mkQ f h)
    (surjective_prodMap surjective_id L.mkQ_surjective)).mpr (by
      rw [ker_prodMap_mkQ_eq_image, ker_mkQ, ← Set.surjOn_comp_iff, ← coe_comp, coprod_inr]
      exact hs)
  he.quotientRangeLinearEquiv <|
    (surjective_coprod_neg_iff ..).mpr (by rw [range_eq_top.mpr L'.mkQ_surjective, sup_top_eq])

@[simp] theorem coprodMapQCokernelEquiv_mk (h : Set.MapsTo g L L')
    (hs : Set.SurjOn g L L') (y : N) :
    coprodMapQCokernelEquiv f h hs (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Submodule.Quotient.mk y) :=
  Function.Exact.quotientRangeLinearEquiv_mk _ _ _

/-- Lift the class of a local equation by any representative. -/
@[simp] theorem coprodMapQCokernelEquiv_symm_mk (h : Set.MapsTo g L L')
    (hs : Set.SurjOn g L L') (y : N) :
    (coprodMapQCokernelEquiv f h hs).symm (Submodule.Quotient.mk (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk y :=
  Function.Exact.quotientRangeLinearEquiv_symm_mk _ _ _

end LinearMap
