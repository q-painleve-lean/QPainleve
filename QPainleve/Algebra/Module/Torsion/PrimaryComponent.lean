/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.PrimaryComponent

/-! # Separation of one primary component -/

public section

open Submodule

/-- Only coprimality with the chosen ideal is needed to separate its
primary component from the sum of the others. -/
theorem QPainleve.disjoint_primaryComponent_iSup_of_isCoprime {R ι : Type*} [CommRing R]
    (M : Type*) [AddCommMonoid M] [Module R M] {p : ι → Ideal R} (j : ι)
    (hp : ∀ i, i ≠ j → IsCoprime (p j) (p i)) :
    Disjoint ((p j).primaryComponent M) (⨆ i, ⨆ _ : i ≠ j, (p i).primaryComponent M) := by
  rw [iSup_subtype', Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨s, hs⟩ := Ideal.exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx'
  -- Package the finitely many factors killing x as one ideal. They need not
  -- be pairwise coprime, but their product is coprime to the chosen ideal.
  let J := (s.map fun i ↦ p i.val).prod
  have hJ : IsCoprime (p j) J := by
    refine Ideal.isCoprime_iff_sup_eq.mpr (Ideal.sup_multiset_prod_eq_top fun q hq ↦ ?_)
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hq
    exact (hp i i.property).sup_eq
  let q : Bool → Ideal R := fun b ↦ if b then p j else J
  have hq : Pairwise (fun i k ↦ IsCoprime (q i) (q k)) := by
    simp [Pairwise, q, hJ, hJ.symm]
  have hd := (Ideal.iSupIndep_primaryComponent_of_pairwise_isCoprime
    (M := M) (p := q) hq).pairwiseDisjoint (show true ≠ false by decide)
  exact Submodule.disjoint_def.mp hd x hx
    ((Ideal.primaryComponent_mem M J x).mpr ⟨1, by rw [pow_one]; exact hs⟩)

namespace LinearMap

section PrimaryComponent

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

/-- A semilinear map carries the `I`-primary component into the `(I.map σ)`-primary component. -/
theorem primaryComponent_le_comap (I : Ideal R) (f : M →ₛₗ[σ] N) :
    I.primaryComponent M ≤ ((I.map σ).primaryComponent N).comap f := by
  intro x hx
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem M x).mp hx
  refine ((I.map σ).primaryComponent_mem N (f x)).mpr ⟨n, (mem_torsionBySet_iff _ _).mpr ?_⟩
  intro ⟨a, ha⟩
  have htor : (I.map σ) ^ n ≤ Ideal.torsionOf S N (f x) := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro r hr
    change σ r • f x = 0
    rw [← map_smulₛₗ, (mem_torsionBySet_iff _ _).mp hn ⟨r, hr⟩, map_zero]
  exact (Ideal.mem_torsionOf_iff _ _).mp (htor ha)

/-- For an injective semilinear map, the contraction of the `(I.map σ)`-primary component is
precisely the `I`-primary component. -/
theorem comap_primaryComponent_of_injective (I : Ideal R) {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) :
    ((I.map σ).primaryComponent N).comap f = I.primaryComponent M := by
  refine le_antisymm (fun x hx ↦ ?_) (f.primaryComponent_le_comap I)
  obtain ⟨n, hn⟩ := ((I.map σ).primaryComponent_mem N (f x)).mp hx
  refine (I.primaryComponent_mem M x).mpr ⟨n, (mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦ ?_⟩
  have hmem : σ r ∈ (I.map σ) ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem σ hr
  apply hf
  rw [map_smulₛₗ, map_zero]
  exact (mem_torsionBySet_iff _ _).mp hn ⟨σ r, hmem⟩

end PrimaryComponent

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- Contraction preserves `I`-primary quotients along any semilinear map. -/
theorem primaryComponent_quotient_comap {I : Ideal R} {Q : Submodule S N} (f : M →ₛₗ[σ] N)
    (ht : (I.map σ).primaryComponent (N ⧸ Q) = ⊤) :
    I.primaryComponent (M ⧸ Q.comap f) = ⊤ := by
  let q : (M ⧸ Q.comap f) →ₛₗ[σ] (N ⧸ Q) :=
    Submodule.mapQ (Q.comap f) Q f le_rfl
  have hq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    simp
  rw [← comap_primaryComponent_of_injective I hq, ht, comap_top]

/-- Extension along a spanning semilinear map preserves `I`-primary quotients. -/
theorem primaryComponent_quotient_span_image {I : Ideal R} {P : Submodule R M} (f : M →ₛₗ[σ] N)
    (hspan : span S (Set.range f) = ⊤) (hp : I.primaryComponent (M ⧸ P) = ⊤) :
    (I.map σ).primaryComponent (N ⧸ span S (f '' P)) = ⊤ := by
  let q : (M ⧸ P) →ₛₗ[σ] (N ⧸ span S (f '' P)) :=
    Submodule.mapQ P (span S (f '' P)) f (fun x hx ↦ subset_span ⟨x, hx, rfl⟩)
  have hle : span S (Set.range f) ≤
      ((I.map σ).primaryComponent (N ⧸ span S (f '' P))).comap (span S (f '' P)).mkQ := by
    refine span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact q.primaryComponent_le_comap I (hp ▸ mem_top : Submodule.Quotient.mk x ∈ _)
  rw [hspan] at hle
  refine eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact hle mem_top

end LinearMap
