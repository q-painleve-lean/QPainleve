/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Lattice
import TauCeti.LinearAlgebra.LinearMap.Ker
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-!
# Induced diagonals on torus submodules

The character shifts act on every invariant submodule, with the same
degrees as on the ambient module. Finiteness of the initial grades
therefore controls every induced diagonal cokernel.
-/

public section

open Module Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)

variable (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hfin : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)

include heq ha hf hprim in
/-- Noetherianity of a single intersection propagates to every diagonal
kernel, even without exhaustiveness or distinctness of the directions. -/
theorem isNoetherian_ker_filtrationDiagonal_of_rayEquivariant [Finite ι]
    {b : ι → ℤ} (hb : IsNoetherian R (intersectionStep F b)) (c : ι → ℤ) :
    IsNoetherian R (LinearMap.ker (filtrationDiagonal F c)) := by
  rw [ker_filtrationDiagonal]
  exact isNoetherian_intersectionStep_of_lattice_shifts ha
    (fun i m ↦ (exists_ray_shift heq m).imp fun _ h ↦ h.1 i) hf hprim hb c

include heq ha he hfin hinj hprim in
/-- Finiteness of the ambient diagonal cokernel follows from the ray data alone.
In particular no choice of a transverse character is part of the input. -/
theorem finite_cokernel_filtrationDiagonal_of_rayEquivariant [Finite ι] (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  exact finite_cokernel_filtrationDiagonal_of_lattice_shifts ha he
    (fun m ↦ (exists_ray_shift heq m).imp fun _ h ↦ h.1)
    (fun i ↦ Or.inl ⟨inferInstance, hfin i⟩) hinj hprim c

include heq ha he hf hinj hprim

include hs in
/-- The diagonal cokernel on every invariant submodule is finitely generated at
every cut. The ambient module need not have finite diagonal kernel. -/
theorem finite_cokernel_filtrationDiagonal_comap_of_rayEquivariant [Finite ι] (c : ι → ℤ) :
    Module.Finite R ((∀ i, S ⧸ (F i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) c)) := by
  refine finite_cokernel_filtrationDiagonal_of_lattice_shifts
    (F := fun i n ↦ (F i n).comap S.subtype)
    (fun i _ _ h ↦ comap_mono (ha i h)) ?_ (exists_ray_shift_on_submodule heq hs) ?_ hinj hprim c
  · intro i
    rw [← comap_iSup_of_directed S.subtype (ha i).directed_le, he, comap_top]
  · intro i
    exact Or.inr (Subquotient.isNoetherian_comap (F i 0) (F i 1) S.subtype)

include hs in
/-- Both defects on every invariant submodule are finite at every cut.
The intersection in the ambient module need only be Noetherian at one cut. -/
theorem finite_defects_comap_of_rayEquivariant [Finite ι]
    {b : ι → ℤ} (hb : IsNoetherian R (intersectionStep F b)) (c : ι → ℤ) :
    Module.Finite R (LinearMap.ker (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) c)) ∧
    Module.Finite R ((∀ i, S ⧸ (F i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) c)) := by
  refine ⟨?_, finite_cokernel_filtrationDiagonal_comap_of_rayEquivariant
    heq hs ha he hf hinj hprim c⟩
  have hk := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant heq ha hf hprim hb c
  rw [ker_filtrationDiagonal] at hk ⊢
  refine Module.Finite.of_injective _ (LinearMap.injective_restrict S.injective_subtype
    (q := intersectionStep F c) ?_)
  intro x hx
  rw [mem_intersectionStep] at hx ⊢
  exact hx

end QPainleve.IntegralTorus
