/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Semilinear
public import QPainleve.RingTheory.LaurentSeries.Approximation
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Lifting
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Approximation

/-!
# Principal parts of a Laurent polynomial submodule at distinct slopes

An invariant series span splits along the slope components. Laurent
approximation then fills all their principal parts simultaneously.
Keeping arbitrary upper bounds in addition gives the corresponding
statement for jets. The expansion map can have a kernel, and only a
submodule of its image has to generate the invariant Laurent series span.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open Submodule LinearMap Function

namespace QPainleve.LaurentSeries.HasLatticeSlope

section

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {σ : R⸨X⸩ →+* R⸨X⸩} {G : ∀ i, M i →ₛₗ[σ] M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (G i) (s i)) (hne : Injective s)

variable [∀ i, Module R (M i)] [∀ i, IsScalarTower R R⸨X⸩ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i}

include hs hne in
/-- For distinct slopes it suffices to know that the series action
sends the expansions into their span and that the local variable
acts onto the expansion image.
The lattices used for approximation can differ from the slope witnesses. -/
theorem surjective_pi_mkQ_of_mapsTo_range
    (hg : Set.MapsTo (fun (x : ∀ i, M i) i ↦ G i (x i)) (Set.range f)
      (span R⸨X⸩ (Set.range f)))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hL : ∀ i w, f w i ∈ span R⸨X⸩ (L i : Set (M i)))
    (hp : ∀ i w, f w i ∈ L i → w ∈ P i) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) :=
  surjective_pi_mkQ_of_span_eq_pi_map_proj hz hL hp (span_eq_pi_of_mapsTo hs hne hg)

end

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)]
    [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R[T;T⁻¹] (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R[T;T⁻¹] R⸨X⸩ (M i)]
    {F : ∀ i, M i →+ M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hi : ∀ i, Injective (F i)) (hne : Injective s)
    {Q : Submodule R[T;T⁻¹] (∀ i, M i)} {S : Submodule R⸨X⸩ (∀ i, M i)}
    (hQ : S ≤ span R⸨X⸩ (Q : Set (∀ i, M i)))
    (hS : (fun x i ↦ F i (x i)) '' (S : Set (∀ i, M i)) = S)
    {L : ∀ i, Submodule R⟦X⟧ (M i)}
    (hL : (Q : Set (∀ i, M i)) ⊆ span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ i, M i)))

include hs hi hne hQ hS hL in
/-- Each component may prescribe its own principal part in the projected
series span. A single Laurent polynomial section realizes all of them. -/
theorem exists_sub_mem_pi {x : ∀ i, M i} (hx : ∀ i, x i ∈ S.map (proj i)) :
    ∃ y ∈ Q, ∀ i, x i - y i ∈ L i := by
  have hx' : x ∈ S := (eq_pi_of_injective hs hi hS hne).ge (mem_pi.mpr fun i _ ↦ hx i)
  obtain ⟨y, hy, he⟩ := exists_sub_mem_of_mem_laurentSeries_span hL (hQ hx')
  exact ⟨y, hy, fun i ↦ mem_pi.mp he i (Set.mem_univ _)⟩

variable [∀ i, Module R (M i)]
    [∀ i, IsScalarTower R R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {U : ∀ i, Submodule R (M i)} (hle : ∀ i, Submodule.restrictScalars R (L i) ≤ U i)
    {W : Type*} [AddCommGroup W] [Module R W] {P : Submodule R W}
    (f : W →ₗ[R] ∀ i, M i) (hp : (Q : Set (∀ i, M i)) ⊆ P.map f)
    (hf : Set.MapsTo f P S)

local notation "A" => P ⊓ Submodule.comap f (Submodule.pi Set.univ U)
local notation "B" => (fun i ↦ Submodule.restrictScalars R (L i))
local notation "C" => (fun i ↦ Submodule.restrictScalars R (Submodule.map (proj i) S) ⊓ U i)

include hs hi hne hQ hS hL hle hp in
/-- Approximating modulo smaller lattices preserves all prescribed upper
bounds without any independence assumption on the initial sections. -/
theorem pi_le_map_sup :
    Submodule.pi Set.univ C ≤ (A).map f ⊔ Submodule.pi Set.univ B := by
  rw [← map_inf_eq_map_inf_comap, inf_comm (P.map f),
    inf_sup_assoc_of_le _ (pi_mono fun i _ ↦ hle i)]
  refine le_inf (pi_mono fun _ _ ↦ inf_le_right) ?_
  intro x hx
  obtain ⟨y, hy, he⟩ := exists_sub_mem_pi hs hi hne hQ hS hL
    (x := x) (fun i ↦ (mem_pi.mp hx i (Set.mem_univ _)).1)
  exact mem_sup.mpr ⟨y, hp hy, x - y, mem_pi.mpr (fun i _ ↦ he i), add_sub_cancel ..⟩

/-- The subquotient cut out by inverse images under the expansion map computes
the product of the local intervals. Taking all upper bounds equal to
`⊤` gives the principal parts of the projected subspaces. -/
def principalPartsEquiv :
    (A).Subquotient ((Submodule.pi Set.univ B).comap f) ≃ₗ[R]
      ∀ i, (C i).Subquotient (B i) :=
  Subquotient.piEquivOfLeSup f (fun x hx ↦ mem_pi.mpr fun i hi ↦
    ⟨⟨f x, hf hx.1, rfl⟩, mem_pi.mp hx.2 i hi⟩) (pi_le_map_sup hs hi hne hQ hS hL hle f hp)

@[simp↓] theorem principalPartsEquiv_mk (x : ↥(A)) (i : ι) :
    principalPartsEquiv hs hi hne hQ hS hL hle f hp hf (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk
        (⟨f x i, ⟨f x, hf x.property.1, rfl⟩,
          mem_pi.mp x.property.2 i (Set.mem_univ _)⟩ : C i) := by
  rw [principalPartsEquiv, Subquotient.piEquivOfLeSup_mk]

/-- A section with the given expansions represents the inverse class. -/
@[simp] theorem principalPartsEquiv_symm_apply (x : ↥(A)) :
    (principalPartsEquiv hs hi hne hQ hS hL hle f hp hf).symm (fun i ↦
      Submodule.Quotient.mk (⟨f x i, ⟨f x, hf x.property.1, rfl⟩,
        mem_pi.mp x.property.2 i (Set.mem_univ _)⟩ : C i)) = Submodule.Quotient.mk x := by
  rw [principalPartsEquiv, Subquotient.piEquivOfLeSup_symm_apply]

end QPainleve.LaurentSeries.HasLatticeSlope
