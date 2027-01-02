/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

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

namespace Ideal

section PrimaryComponent

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

/-- A semilinear map carries the `I`-primary component into the `(I.map σ)`-primary component. -/
theorem primaryComponent_le_comap (I : Ideal R) (f : M →ₛₗ[σ] N) :
    I.primaryComponent M ≤ ((I.map σ).primaryComponent N).comap f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := IsScalarTower.of_compHom R S N
  intro x hx
  apply (Ideal.mem_primaryComponent_map_iff (S := S) I).mpr
  simpa only [LinearMap.coe_toLinearMapOfCompHom] using
    (I.primaryComponent_map_mem (f.toLinearMapOfCompHom fun _ _ ↦ rfl) ⟨x, hx⟩)

/-- For an injective semilinear map, the contraction of the `(I.map σ)`-primary component is
precisely the `I`-primary component. -/
theorem comap_primaryComponent_of_injective (I : Ideal R) {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) :
    ((I.map σ).primaryComponent N).comap f = I.primaryComponent M := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := IsScalarTower.of_compHom R S N
  let g : M →ₗ[R] N := f.toLinearMapOfCompHom fun _ _ ↦ rfl
  have hg : Function.Injective g := by
    simpa only [g, LinearMap.coe_toLinearMapOfCompHom] using hf
  refine le_antisymm (fun x hx ↦ ?_) (I.primaryComponent_le_comap f)
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem N (f x)).mp
    ((Ideal.mem_primaryComponent_map_iff (S := S) I).mp hx)
  refine (I.primaryComponent_mem M x).mpr ⟨n, ?_⟩
  rw [← LinearMap.comap_torsionBySet_of_injective hg]
  simpa only [Submodule.mem_comap, g, LinearMap.coe_toLinearMapOfCompHom] using hn

end PrimaryComponent

end Ideal

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- Contraction preserves `I`-primary quotients along any semilinear map. -/
theorem primaryComponent_quotient_comap {I : Ideal R} {Q : Submodule S N} (f : M →ₛₗ[σ] N)
    (ht : (I.map σ).primaryComponent (N ⧸ Q) = ⊤) :
    I.primaryComponent (M ⧸ Q.comap f) = ⊤ := by
  let q : (M ⧸ Q.comap f) →ₛₗ[σ] (N ⧸ Q) :=
    Submodule.mapQ (Q.comap f) Q f le_rfl
  have hq : Function.Injective q := (Submodule.mapQ_injective_iff _ _ f le_rfl).2 le_rfl
  rw [← I.comap_primaryComponent_of_injective hq, ht, comap_top]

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
    exact I.primaryComponent_le_comap q (hp ▸ mem_top : Submodule.Quotient.mk x ∈ _)
  rw [hspan] at hle
  refine eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact hle mem_top

end LinearMap
