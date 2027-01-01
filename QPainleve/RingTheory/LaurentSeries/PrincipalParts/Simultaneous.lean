/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Pi.Comap
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Approximation
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
import QPainleve.LinearAlgebra.Pi.Span
import QPainleve.LinearAlgebra.Quotient.Pi.Preimage
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Simultaneous principal parts of a Laurent expansion

An expansion whose image is stable under both shifts and spans the
product after extension to Laurent series realizes arbitrary principal
parts in all factors at once. For projective lattices one can lift them
linearly. Intervals of nested submodules compute the corresponding intervals
of the preimage filtration, with no injectivity hypothesis.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open Submodule Module TauCeti.LaurentSeries

namespace LinearMap

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {f : W →ₗ[R] ∀ i, M i}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {L : ∀ i, Submodule R⟦X⟧ (M i)} (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤)

local notation "P" => fun i ↦ Submodule.restrictScalars R (L i)
local notation "U" => Submodule.pi Set.univ (P)
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ ((P) i) ∘ₗ proj i ∘ₗ f)

include hz hf hL

/-- A spanning expansion fills the product modulo the prescribed
lattice in each factor. -/
theorem range_sup_pi_restrictScalars_eq_top :
    range f ⊔ U = ⊤ := by
  apply range_sup_restrictScalars_eq_top_of_span_eq_top hz hf (L := Submodule.pi Set.univ L)
  rw [coe_pi, span_pi_of_zero_mem (fun i ↦ (L i).zero_mem)]
  simp only [hL, pi_top]

/-- Arbitrary tuples of principal parts have a common representative. -/
theorem surjective_pi_mkQ_comp_proj_of_span_eq_top : Function.Surjective Δ :=
  (surjective_pi_mkQ_comp_proj_iff f (P)).mpr (range_sup_pi_restrictScalars_eq_top hz hf hL)

section

variable [∀ i, Projective R⟦X⟧ (L i)]

/-- The quotient by the simultaneous preimage is projective, also
for infinite-dimensional spaces of principal parts. -/
theorem projective_quotient_comap_pi_restrictScalars :
    Projective R (W ⧸ (U).comap f) := by
  have (i : ι) : Projective R (M i ⧸ (P) i) := projective_quotient_restrictScalars (hL i)
  exact Projective.of_equiv
    (quotientComapPiEquivOfSupEqTop f (P) (range_sup_pi_restrictScalars_eq_top hz hf hL)).symm

/-- There is a linear choice of common representative for all tuples.
The choice is not part of the expansion data. -/
theorem exists_rightInverse_pi_mkQ_comp_proj :
    ∃ s : (∀ i, M i ⧸ (P) i) →ₗ[R] W, Δ ∘ₗ s = LinearMap.id := by
  have (i : ι) : Projective R (M i ⧸ (P) i) := projective_quotient_restrictScalars (hL i)
  exact (Δ).exists_rightInverse_of_surjective
    (range_eq_top.mpr (surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf hL))

end

variable {S : ∀ i, Submodule R (M i)} (hle : ∀ i, (L i).restrictScalars R ≤ S i)

local notation "V" => Submodule.pi Set.univ S

include hle

/-- Approximation subject to arbitrary coefficient-linear upper bounds. -/
private theorem pi_le_map_comap_sup_pi_restrictScalars :
    V ≤ ((V).comap f).map f ⊔ U := by
  rw [map_comap_eq, inf_comm (range f), inf_sup_assoc_of_le _ (pi_mono fun i _ ↦ hle i),
    range_sup_pi_restrictScalars_eq_top hz hf hL, inf_top_eq]

/-- Every window of the preimage filtration is the product of the
local windows. Only the lower bounds have to be lattices. -/
def piSubquotientEquivOfSpanEqTop :
    ((V).comap f).Subquotient ((U).comap f) ≃ₗ[R] ∀ i, (S i).Subquotient ((P) i) :=
  Subquotient.piEquivOfLeSup f le_rfl (pi_le_map_comap_sup_pi_restrictScalars hz hf hL hle)

@[simp↓] theorem piSubquotientEquivOfSpanEqTop_mk (w : (V).comap f) (i : ι) :
    piSubquotientEquivOfSpanEqTop hz hf hL hle (Submodule.Quotient.mk w) i =
      Submodule.Quotient.mk (⟨f w i, mem_pi.mp w.property i (Set.mem_univ _)⟩ : S i) :=
  Subquotient.piEquivOfLeSup_mk ..

@[simp] theorem piSubquotientEquivOfSpanEqTop_symm_apply (w : (V).comap f) :
    (piSubquotientEquivOfSpanEqTop hz hf hL hle).symm (fun i ↦
      Submodule.Quotient.mk (⟨f w i, mem_pi.mp w.property i (Set.mem_univ _)⟩ : S i)) =
      Submodule.Quotient.mk w :=
  Subquotient.piEquivOfLeSup_symm_apply ..

end LinearMap

namespace QPainleve.LaurentSeries

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i} [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {L : ∀ i, Submodule R⟦X⟧ (M i)} (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤)

local notation "step(" i ")" => Submodule.restrictScalars R (L i)
local notation "row(" i ")" => Submodule.comap
  (LinearMap.comp (LinearMap.proj i) f) step(i)
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ row(i))
include hz hf

omit [Finite ι] in
/-- A spanning lattice and the projected expansion generate the entire factor. -/
theorem range_proj_comp_sup_lattice (i : ι) (hLi : span R⸨X⸩ (L i : Set (M i)) = ⊤) :
    LinearMap.range ((LinearMap.proj i).comp f) ⊔ step(i) = ⊤ := by
  let p := (LinearMap.proj i : (∀ a, M a) →ₗ[R⸨X⸩] M i)
  have he : Set.range ((LinearMap.proj i).comp f) = p '' Set.range f := Set.range_comp p f
  apply LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top _ _
    hLi
  · rw [he, ← Set.image_smul_comm p _ _ (fun x ↦ p.map_smul_of_tower _ x), hz]
  · rw [he]
    exact Submodule.span_image_eq_top_of_surjective hf (LinearMap.proj_surjective i)

omit [Finite ι] in
/-- The quotients by the individual tests are projective over the
coefficient ring, including when principal parts have infinite rank. -/
theorem projective_quotient_comap_lattice (i : ι)
    (hLi : span R⸨X⸩ (L i : Set (M i)) = ⊤) [Projective R⟦X⟧ (L i)] :
    Projective R (W ⧸ row(i)) := by
  have : Projective R (M i ⧸ step(i)) :=
    projective_quotient_restrictScalars hLi
  exact Projective.of_equiv (LinearMap.quotientComapEquivOfSupEqTop _ _
    (range_proj_comp_sup_lattice hz hf i hLi)).symm

include hL

/-- All individual classes of sections lift to one common section. -/
theorem surjective_pi_mkQ_comap_lattice : Function.Surjective Δ :=
  LinearMap.surjective_pi_mkQ_comap (fun i ↦ (LinearMap.proj (R := R) (φ := M) i).comp f)
    (LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf hL)

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- Representatives for tuples of individual classes may be chosen
linearly, without choosing bases for the graded pieces. -/
theorem exists_rightInverse_pi_mkQ_comap_lattice :
    ∃ s : (∀ i, W ⧸ row(i)) →ₗ[R] W, Δ ∘ₗ s = LinearMap.id := by
  have (i : ι) := projective_quotient_comap_lattice hz hf i (hL i)
  exact (Δ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surjective_pi_mkQ_comap_lattice hz hf hL))

end QPainleve.LaurentSeries
