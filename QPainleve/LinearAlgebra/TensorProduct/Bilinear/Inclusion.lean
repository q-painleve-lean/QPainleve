/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import QPainleve.LinearAlgebra.Dual.Inclusion
import QPainleve.LinearAlgebra.Dual.BaseChange
import QPainleve.LinearAlgebra.Dual.FinitePresentation
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Bilinear images on generators after scalar extension

Test an inclusion on the second argument using generators over the
original ring, even if the first argument is a new submodule that only
appears after extending scalars.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R S M V W κ : Type*}

section Semiring

variable [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]

/-- The images of the original generators suffice to compute the
bilinear image against any submodule over the new base. -/
theorem map₂_baseChange₂_span_range (b : M →ₗ[R] V →ₗ[R] W) (v : κ → V)
    (L : Submodule S (S ⊗[R] M)) :
    map₂ (b.baseChange₂ S) L ((span R (Set.range v)).baseChange S) =
      ⨆ j, L.map ((b.flip (v j)).baseChange S) := by
  rw [baseChange_span, ← Set.range_comp, span_range_eq_iSup, map₂_iSup_right]
  refine iSup_congr fun j ↦ ?_
  rw [map₂_span_singleton_eq_map_flip, LinearMap.flip_baseChange₂, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.baseChange₂_tmul, one_smul]

end Semiring

variable [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]

/-- Testing the equations obtained by projection to the original target
quotient detects the inclusion of images over any test algebra. -/
theorem map₂_baseChange₂_span_range_le_baseChange_iff (b : M →ₗ[R] V →ₗ[R] W)
    (v : κ → V) (Q : Submodule R W) (L : Submodule S (S ⊗[R] M)) :
    map₂ (b.baseChange₂ S) L ((span R (Set.range v)).baseChange S) ≤ Q.baseChange S ↔
      ∀ j, L ≤ LinearMap.ker ((Q.mkQ.comp (b.flip (v j))).baseChange S) := by
  rw [map₂_baseChange₂_span_range, iSup_le_iff]
  apply forall_congr'
  intro j
  rw [LinearMap.baseChange_comp, LinearMap.ker_comp, LinearMap.ker_baseChange_of_surjective S
    Q.mkQ Q.mkQ_surjective, ker_mkQ, map_le_iff_le_comap]

end Submodule

open Submodule

/-- After any scalar extension the common zeros of the inclusion relations
are precisely the parameters that carry the extended source into the
extended target. The test submodule need not descend to the original ring. -/
theorem LinearMap.forall_mem_inclusionRelations_baseChange_eq_zero_iff
    {R S M V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommGroup W] [Module R W] (b : M →ₗ[R] V →ₗ[R] W)
    (P : Submodule R V) (Q : Submodule R W) [Module.Projective R (W ⧸ Q)]
    (L : Submodule S (S ⊗[R] M)) :
    (∀ x ∈ L, ∀ ψ ∈ b.inclusionRelations P Q, Module.Dual.baseChange S ψ x = 0) ↔
      map₂ (b.baseChange₂ S) L (P.baseChange S) ≤ Q.baseChange S := by
  have h := b.inclusionRelations_span_range Q P.subtype
  rw [← LinearMap.coe_range, Submodule.range_subtype, span_eq] at h
  have he := map₂_baseChange₂_span_range_le_baseChange_iff b P.subtype Q L
  rw [← LinearMap.coe_range, Submodule.range_subtype, span_eq] at he
  rw [h, he]
  exact forall_mem_iSup_range_dualMap_baseChange_eq_zero_iff _ _

open Module

namespace LinearMap

universe u

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Projective R N] (d : M →ₗ[R] N)
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (b : ∀ i, M →ₗ[R] V i →ₗ[R] W i)
    (P : ∀ i, Submodule R (V i)) (Q : ∀ i, Submodule R (W i))
    [∀ i, Projective R (W i ⧸ Q i)]

/-- A parameter solves the combined equations precisely when all of its
evaluations carry the extended source stages into the extended targets. -/
theorem forall_mem_iSup_inclusionRelations_baseChange_eq_zero_iff (x : S ⊗[R] M) :
    (∀ φ ∈ ⨆ i, (b i).inclusionRelations (P i) (Q i), Module.Dual.baseChange S φ x = 0) ↔
      ∀ i, ((P i).baseChange S).map ((b i).baseChange₂ S x) ≤ (Q i).baseChange S := by
  change (⨆ i, (b i).inclusionRelations (P i) (Q i)) ≤
    ker ((Module.Dual.baseChange S).flip x) ↔ _
  rw [iSup_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← map₂_span_singleton_eq_map, ← forall_mem_inclusionRelations_baseChange_eq_zero_iff]
  constructor
  · intro h y hy φ hφ
    exact (span_singleton_le_iff_mem x (ker (Module.Dual.baseChange S φ))).mpr (h hφ) hy
  · exact fun h φ hφ ↦ h x (mem_span_singleton_self x) φ hφ

local notation "D" => range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i)

/-- Any presentation of the combined relation module with projective
target parametrizes exactly the solutions satisfying all inclusions,
after arbitrary base change. -/
theorem mem_ker_baseChange_iff_of_range_dualMap_eq_sup_inclusionRelations
    {N' : Type*} [AddCommMonoid N'] [Module R N'] [Projective R N'] {e : M →ₗ[R] N'}
    (he : range e.dualMap = D) {S : Type*} [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    x ∈ ker (e.baseChange S) ↔ x ∈ ker (d.baseChange S) ∧
      ∀ i, ((P i).baseChange S).map ((b i).baseChange₂ S x) ≤ (Q i).baseChange S := by
  rw [mem_ker_baseChange_iff_forall_mem_range_dualMap, he,
    mem_ker_baseChange_iff_forall_mem_range_dualMap,
    ← forall_mem_iSup_inclusionRelations_baseChange_eq_zero_iff]
  exact sup_le_iff (c := ker ((Module.Dual.baseChange S).flip x))

/-- If the combined relations are finitely generated, a single map into a
finite free module imposes both the equations and the inclusions on every
test algebra. The index set of inclusions can itself be infinite. -/
theorem exists_mem_ker_baseChange_iff_map_le (h : (D).FG) :
    ∃ (n : ℕ) (e : M →ₗ[R] Fin n → R), range e.dualMap = D ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] M),
        x ∈ ker (e.baseChange S) ↔ x ∈ ker (d.baseChange S) ∧
          ∀ i, ((P i).baseChange S).map ((b i).baseChange₂ S x) ≤ (Q i).baseChange S := by
  obtain ⟨n, e, he⟩ := h.exists_range_dualMap_eq
  exact ⟨n, e, he, fun _ _ _ ↦
    d.mem_ker_baseChange_iff_of_range_dualMap_eq_sup_inclusionRelations b P Q he⟩

end LinearMap
