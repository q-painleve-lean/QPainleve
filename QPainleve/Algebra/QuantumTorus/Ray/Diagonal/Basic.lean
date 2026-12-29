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

open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

section

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)

include heq in
/-- Each character acts by a simultaneous shift preserving every torus
submodule. Invariance under the inverse uses the full torus action. -/
theorem exists_ray_shift (m : Dual ℤ N) :
    ∃ T : M ≃ₗ[R] M, (∀ i n, (F i n).map T.toLinearMap = F i (n + m (v i))) ∧
      ∀ S : Submodule R M, (∀ l, S ∈ (a l).invtSubmodule) → S.map T.toLinearMap = S := by
  let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).unit
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M (Units.map a.toMonoidHom u)
  refine ⟨e, fun i n ↦ (isRayEquivariant_def _ _ _).mp (heq i) m n, fun S hs ↦ ?_⟩
  exact le_antisymm ((Module.End.mem_invtSubmodule_iff_map_le _).mp (hs u))
    (Module.End.mem_invtSubmodule_symm_iff_le_map.mp (hs ↑u⁻¹))

include heq hs in
/-- Monomials restrict to simultaneous shifts on the induced filtrations of
every invariant submodule, including the zero and full submodules. -/
theorem exists_ray_shift_on_submodule
    (m : Dual ℤ N) :
    ∃ T : S ≃ₗ[R] S, ∀ i n, ((F i n).comap S.subtype).map T.toLinearMap =
      (F i (n + m (v i))).comap S.subtype := by
  obtain ⟨e, ht, hS⟩ := exists_ray_shift heq m
  let T := e.ofSubmodules S S (hS S hs)
  refine ⟨T, fun i n ↦ ?_⟩
  apply comap_injective_of_surjective (f := T.toLinearMap) T.surjective
  rw [comap_map_eq_of_injective T.injective]
  rw [← ht]
  change _ = ((F i n).map e.toLinearMap |>.comap e.toLinearMap).comap S.subtype
  rw [comap_map_eq_of_injective e.injective]

end

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)

variable (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)

include heq ha hf hprim in
/-- Noetherianity of a single intersection propagates to every diagonal
kernel, even without exhaustiveness or distinctness of the directions. -/
theorem isNoetherian_ker_filtrationDiagonal_of_rayEquivariant [Finite ι]
    {b : ι → ℤ} (hb : IsNoetherian R (intersectionStep F b)) (c : ι → ℤ) :
    IsNoetherian R (LinearMap.ker (filtrationDiagonal F c)) := by
  rw [ker_filtrationDiagonal]
  exact isNoetherian_intersectionStep_of_lattice_shifts ha
    (fun m ↦ (exists_ray_shift heq m).imp fun _ h ↦ h.1) hf hprim hb c

include heq ha he hf hinj hprim

/-- Finiteness of the ambient diagonal cokernel follows from the ray data alone.
In particular no choice of a transverse character is part of the input. -/
theorem finite_cokernel_filtrationDiagonal_of_rayEquivariant [Finite ι] (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  exact finite_cokernel_filtrationDiagonal_of_lattice_shifts ha he
    (fun m ↦ (exists_ray_shift heq m).imp fun _ h ↦ h.1) hf hinj hprim c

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
    exact Subquotient.isNoetherian_comap (F i 0) (F i 1) S.subtype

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
