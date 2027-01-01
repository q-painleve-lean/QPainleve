/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.LinearAlgebra.Span.Preimage
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Recovering a cyclic end flag from algebraic sections

Pull every lattice back along the expansion of sections. The Laurent
span condition implies that this family determines all the lattices,
including their order. A morphism intertwining the two operators can
be tested on just one flag of preimages.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule Set

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R M W : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)
    [AddCommGroup W] [Module R W] (f : W →ₗ[R] M)

/-- The algebraic sections satisfying the bound at degree `k` and flag
step `j`. The map to a single ray need not be injective. -/
def preimage (k : ℤ) (j : Fin (r + 1)) : Submodule R W :=
  ((D.lattice k j).toSubmodule.restrictScalars R).comap f

@[simp] theorem mem_preimage {k : ℤ} {j : Fin (r + 1)} {w : W} :
    w ∈ D.preimage f k j ↔ f w ∈ D.lattice k j := Iff.rfl

/-- Each ordered step gives decreasing bounds in the degree. -/
theorem antitone_preimage (j : Fin (r + 1)) : Antitone fun k ↦ D.preimage f k j :=
  fun _ _ h _ hw ↦ D.lattice_left_antitone j h hw

/-- The order on the stages is increasing within each degree. -/
theorem monotone_preimage (k : ℤ) : Monotone (D.preimage f k) :=
  fun _ _ h _ hw ↦ D.lattice_right_monotone k h hw

variable {f} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

section

include hz hf

/-- The power series span of the expansions recovers the original lattice. -/
theorem span_image_preimage (k : ℤ) (j : Fin (r + 1)) :
    span R⟦X⟧ (f '' (D.preimage f k j : Set W)) = (D.lattice k j).toSubmodule :=
  LinearMap.span_image_preimage_eq_of_span_eq_top hz hf (D.lattice k j).span_eq_top

/-- Inclusions can be read on algebraic sections, even for different
degrees and different flag positions. -/
theorem preimage_le_iff {k l : ℤ} {i j : Fin (r + 1)} :
    D.preimage f k i ≤ D.preimage f l j ↔ D.lattice k i ≤ D.lattice l j := by
  change _ ↔ (D.lattice k i).toSubmodule ≤ (D.lattice l j).toSubmodule
  rw [← D.span_image_preimage hz hf k i]
  exact (span_image_le_iff (f := f) (s := (D.preimage f k i : Set W))
    (p := (D.lattice l j).toSubmodule)).symm

/-- The degree-zero preimages determine the whole cyclic flag. -/
theorem ext_of_preimage {D' : CyclicEndFlag p F m a t d L}
    (h : ∀ j, D.preimage f 0 j = D'.preimage f 0 j) : D = D' := by
  apply CyclicEndFlag.ext
  funext j
  apply ProjectiveLattice.toSubmodule_injective
  simpa only [span_image_preimage _ hz hf, lattice_zero] using
    congrArg (fun U : Submodule R W ↦ span R⟦X⟧ (f '' (U : Set W))) (h j)

end

variable {S N V : Type*} [CommRing S] [AddCommGroup N] [Module S N] [Module S⟦X⟧ N]
    [Module S⸨X⸩ N] [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    {r' m' : ℕ} {a' : ℤ} {p' : Sˣ} {F' : N ≃ₗ[S] N} {t' : Fin r' → S} {d' : Fin r' → ℕ}
    {L' : ProjectiveLattice S⟦X⟧ S⸨X⸩ N} (E : CyclicEndFlag p' F' m' a' t' d' L')
    [AddCommGroup V] [Module S V] {g : V →ₗ[S] N}

include hz hf in
/-- Only the source expansions have to span to detect preservation. -/
theorem mapsTo_preimage_iff {σ : R⟦X⟧ →+* S⟦X⟧} {b : M →ₛₗ[σ] N} {u : W → V}
    (h : ∀ w, g (u w) = b (f w)) (k : ℤ) (j : Fin (r + 1))
    (l : ℤ) (s : Fin (r' + 1)) :
    MapsTo u (D.preimage f k j) (E.preimage g l s) ↔
      MapsTo b (D.lattice k j) (E.lattice l s) :=
  mapsTo_preimage_iff_of_commutes (K := (E.lattice l s).toSubmodule)
    (D.span_image_preimage hz hf k j) h

include hz hf in
/-- For an intertwiner, checking one ordered flag on algebraic sections
is equivalent to respecting the entire periodic chain. -/
theorem forall_mapsTo_preimage_zero_iff
    {t' : Fin r → S} {d' : Fin r → ℕ} (E : CyclicEndFlag p' F' m a t' d' L')
    {σ : R⟦X⟧ →+* S⟦X⟧} {b : M →ₛₗ[σ] N} {u : W → V}
    (h : ∀ w, g (u w) = b (f w))
    (hZ : ∀ x, b ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b x)
    (hF : ∀ x, b (F x) = F' (b x)) :
    (∀ j, MapsTo u (D.preimage f 0 j) (E.preimage g 0 j)) ↔
      ∀ k j, MapsTo b (D.lattice k j) (E.lattice k j) := by
  simp only [D.mapsTo_preimage_iff hz hf E h, D.mapsTo_lattice_iff E hZ hF, forall_const]

include hz hf in
/-- Isomorphisms of sections detect equality of the corresponding formal
lattices if both expansion maps span and are stable under the local variable. -/
theorem bijOn_preimage_iff
    (hz' : (unitX : S⸨X⸩ˣ) • Set.range g = Set.range g) (hg : span S⸨X⸩ (Set.range g) = ⊤)
    {σ : R⟦X⟧ →+* S⟦X⟧} {τ : S⟦X⟧ →+* R⟦X⟧}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] {b : M ≃ₛₗ[σ] N} {u : W ≃ V}
    (h : ∀ w, g (u w) = b (f w)) (k : ℤ) (j : Fin (r + 1))
    (l : ℤ) (s : Fin (r' + 1)) :
    BijOn u (D.preimage f k j) (E.preimage g l s) ↔
      BijOn b (D.lattice k j) (E.lattice l s) :=
  bijOn_preimage_iff_of_commutes (D.span_image_preimage hz hf k j)
    (E.span_image_preimage hz' hg l s) h

end QPainleve.ToricQConnection.CyclicEndFlag
