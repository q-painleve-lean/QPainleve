/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Stability
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Index

/-!
# Gluing on invariant torus submodules at all cuts

A single finite intersection in the ambient module and finite initial
grades suffice for perfectness on every invariant submodule. The signed
change of the Euler characteristic is given by the grades on that
submodule, even when some cuts move in opposite directions.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open Module Submodule TauCeti.DerivedDeRham

universe u v w

namespace QPainleve.IntegralTorus

variable {ι : Type v} {M : Type u} {N : Type*}
    [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} [Field R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hf : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hb : Module.Finite R (intersectionStep F b))
    [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] (c : ι → ℤ)
    {U : DerivedCategory (ModuleCat.{max u v} R)}
    {g : U ⟶ (singleFunctor (ModuleCat.{max u v} R) 0).obj
      (ModuleCat.of R (S × ∀ i, (F i (c i)).comap S.subtype))}
    {δ : (singleFunctor (ModuleCat.{max u v} R) 0).obj (ModuleCat.of R (ι → S)) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g ((singleFunctor (ModuleCat.{max u v} R) 0).map
      (ModuleCat.ofHom (LinearMap.gluingDifference fun i ↦
        ((F i (c i)).comap S.subtype).subtype))) δ ∈ distTriang _)

section

include heq hs ha he hf hinj hprim hb hT

/-- All invariant intersections have perfect gluing fibre, including the
zero and full submodules. -/
theorem isPerfect_gluing_of_rayEquivariant [Finite ι] : IsPerfect R U := by
  apply (isPerfect_gluing_iff (fun i ↦ F i (c i)) S hT).mpr
  have h := finite_defects_comap_of_rayEquivariant heq hs ha he
    (fun _ ↦ inferInstance) hinj hprim (b := b) inferInstance c
  rw [filtrationDiagonal_def] at h
  exact h

omit hb in
/-- The Euler characteristic of gluing on the submodule, in terms of
the reference diagonal index and the signed changes of the cuts. -/
theorem homologyEulerChar_gluing_of_rayEquivariant [Fintype ι]
    (hk : Module.Finite R (LinearMap.ker
      (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) b))) :
    homologyEulerChar U = diagonalIndex (fun i ↦ F i (b i)) S -
      ∑ i, (c i - b i) *
        (finrank R (((F i 0).comap S.subtype).Subquotient ((F i 1).comap S.subtype)) : ℤ) := by
  rw [homologyEulerChar_gluing_eq_diagonalIndex (fun i ↦ F i (c i)) S hT,
    diagonalIndex_of_rayEquivariant heq hs ha he hf hinj hprim hk c]

end

local notation "L" T:arg => fun i ↦ Submodule.comap (Submodule.subtype T) (F i (c i))
local notation "A" => singleFunctor (ModuleCat R) 0

include heq ha he hf hinj hprim in
/-- At index one, the torus hypotheses discharge the finiteness assumption in
the subdiagram test. Smaller local steps at a fixed common vertex are allowed. -/
theorem isIndexStable_iff_forall_perfect_subdiagram_of_rayEquivariant [Finite ι]
    (hi : (filtrationDiagonal F c).index = 1) :
    IsIndexStable (fun l ↦ a l) (fun i ↦ F i (c i)) ↔
      ∀ (S : Submodule R M) (T : ι → Submodule R S), (∀ l, S ∈ (a l).invtSubmodule) →
        T ≤ (L S) → (S ≠ ⊤ ∨ T ≠ (L S)) →
      ∀ (U : DerivedCategory (ModuleCat.{max u v} R))
        (g : U ⟶ (A).obj (ModuleCat.of R (S × ∀ i, T i)))
        (δ : (A).obj (ModuleCat.of R (ι → S)) ⟶ U⟦(1 : ℤ)⟧),
        Triangle.mk g ((A).map (ModuleCat.ofHom
          (LinearMap.gluingDifference fun i ↦ (T i).subtype))) δ ∈ distTriang _ →
        IsPerfect R U → homologyEulerChar U ≤ 0 := by
  rw [filtrationDiagonal_def] at hi
  apply isIndexStable_iff_forall_perfect_subdiagram hi
  intro S _ _ hv
  have hc := finite_cokernel_filtrationDiagonal_comap_of_rayEquivariant
    heq hv ha he (fun _ ↦ inferInstance) hinj hprim c
  rw [filtrationDiagonal_def] at hc
  exact hc

end QPainleve.IntegralTorus
