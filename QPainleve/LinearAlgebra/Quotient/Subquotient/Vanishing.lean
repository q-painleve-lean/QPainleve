/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Vanishing of an induced map on a subquotient

To test the vanishing of the extended map it suffices to compare the
extended source numerator with the extended target denominator. Only the
target numerator needs to remain embedded under extension of scalars.
-/

public section

open scoped TensorProduct

namespace Submodule.Subquotient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P Q : Submodule R M} {P' Q' : Submodule R N}
  (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)

private theorem exists_surjective_of_ker_le {S A B X : Type*} [Ring S]
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup X] [Module S X]
    (f : A →ₗ[S] B) (hf : Function.Surjective f) (p q : Submodule S X)
    (t : A →ₗ[S] p) (ht : Function.Surjective t)
    (h : LinearMap.ker f ≤ (q.comap p.subtype).comap t) :
    ∃ π : B →ₗ[S] p.Subquotient q, Function.Surjective π := by
  let q := q.comap p.subtype
  obtain ⟨π, he, -⟩ := (LinearMap.existsUnique_comp_eq_iff_ker_le (q.mkQ ∘ₗ t) f hf).mpr
    (by rwa [LinearMap.ker_comp, ker_mkQ])
  refine ⟨π, Function.Surjective.of_comp (g := f) ?_⟩
  change Function.Surjective (π ∘ₗ f)
  rw [he]
  exact (mkQ_surjective q).comp ht

/-- The tensor of a subquotient surjects onto the subquotient of the extended
images, even when the numerator no longer embeds. -/
theorem exists_surjective_baseChange (S : Type*) [Ring S] [Algebra R S]
    (P Q : Submodule R M) :
    ∃ π : S ⊗[R] P.Subquotient Q →ₗ[S] (P.baseChange S).Subquotient (Q.baseChange S),
      Function.Surjective π := by
  let f := (Q.comap P.subtype).mkQ
  refine exists_surjective_of_ker_le (f.baseChange S)
    (LinearMap.baseChange_surjective S (mkQ_surjective _)) (P.baseChange S) (Q.baseChange S)
    (P.toBaseChange S) (P.toBaseChange_surjective S) ?_
  rw [LinearMap.ker_baseChange_of_surjective S f (mkQ_surjective _), baseChange_le_iff_le_comap]
  intro x hx
  exact tmul_mem_baseChange_of_mem 1 ((ker_mkQ (Q.comap P.subtype)).le hx : (x : M) ∈ Q)

/-- Vanishing after extension of scalars can be read on the images of
the original submodules, even if the source numerator fails to stay embedded. -/
theorem baseChange_map_eq_zero_iff {S : Type*} [Ring S] [Algebra R S]
    (hi : Function.Injective (P'.subtype.lTensor S)) (h : Q' ≤ P' ∨ P' ≤ Q') :
    (map f hp hq).baseChange S = 0 ↔ (P.baseChange S).map (f.baseChange S) ≤ Q'.baseChange S := by
  rw [map_le_iff_le_comap, baseChange_le_iff_le_comap]
  have he (x : P) :
      (map f hp hq).baseChange S ((1 : S) ⊗ₜ[R] Quotient.mk x) = 0 ↔
        f.baseChange S ((1 : S) ⊗ₜ[R] (x : M)) ∈ Q'.baseChange S := by
    rw [← (baseChangeSubquotientEquiv hi h).map_eq_zero_iff, LinearMap.baseChange_tmul,
      map_mk, baseChangeSubquotientEquiv_tmul_mk, mk_eq_zero_iff, LinearMap.baseChange_tmul]
  constructor
  · intro hzero x hx
    exact (he ⟨x, hx⟩).mp (by rw [hzero]; rfl)
  · intro hle
    apply LinearMap.ext_one_tmul
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    exact (he x).mpr (hle x.property)

end Submodule.Subquotient
