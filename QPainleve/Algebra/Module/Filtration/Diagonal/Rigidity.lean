/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Injective
public import QPainleve.LinearAlgebra.Eigenspace.Evaluation
public import QPainleve.LinearAlgebra.End.FilteredCentralizer

/-!
# Rigidity of maps between stable filtered modules

A common operator taking both zero steps onto the desired steps on a
given ray transfers strictness to that degree. For the torus action one
uses any monomial of that degree, with no choice of a lift as part of the data.
-/

public section

open LinearMap Module Function

namespace Submodule.IsIndexStable

variable {ι Λ K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {A : Λ → Module.End K M} {B : Λ → Module.End K N}
    {P : ι → ℤ → Submodule K M} {Q : ι → ℤ → Submodule K N}

/-- A nonzero intertwiner between stable modules of the same positive
index and grade dimensions is a filtered isomorphism as soon as it
respects the zero steps. Joint separation is used only on the source. -/
theorem bijective_of_shifts
    [hcP : FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0)) (hq : IsIndexStable B (fun i ↦ Q i 0))
    (hi : 0 < (filtrationDiagonal P 0).index)
    (he : (filtrationDiagonal P 0).index = (filtrationDiagonal Q 0).index)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (hd : ∀ i n, finrank K ((P i n).Subquotient (P i (n + 1))) =
      finrank K ((Q i n).Subquotient (Q i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n ∧ (Q i 0).map (B l) = Q i n)
    {f : M →ₗ[K] N} (hne : f ≠ 0) (hc : ∀ l, f ∘ₗ A l = B l ∘ₗ f)
    (hm : ∀ i, (P i 0).map f ≤ Q i 0) :
    Bijective f ∧ ∀ i n, (P i n).map f = Q i n := by
  rw [filtrationDiagonal_def] at hcP hi
  rw [filtrationDiagonal_def, filtrationDiagonal_def] at he
  have hz := hp.map_eq hq hi hne hc hm he
  have h (i : ι) (n : ℤ) : (P i n).map f = Q i n := by
    obtain ⟨l, u, v⟩ := ht i n
    rw [← u, ← v, ← Submodule.map_comp, hc, Submodule.map_comp, hz]
  exact ⟨⟨f.injective_of_map_steps_eq ha hex hs h hf hd, hp.surjective hq hi hne hc hm⟩, h⟩

/-- If the filtered centralizer of the source consists of scalars, every intertwiner
respecting the zero steps is a unique scalar multiple of any fixed nonzero such map. -/
theorem existsUnique_eq_smul_of_filteredCentralizer_eq_bot
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0)) (hq : IsIndexStable B (fun i ↦ Q i 0))
    (hi : 0 < (filtrationDiagonal P 0).index)
    (he : (filtrationDiagonal P 0).index = (filtrationDiagonal Q 0).index)
    (hE : Module.End.filteredCentralizer A (fun i ↦ P i 0) = ⊥)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (hd : ∀ i n, finrank K ((P i n).Subquotient (P i (n + 1))) =
      finrank K ((Q i n).Subquotient (Q i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n ∧ (Q i 0).map (B l) = Q i n)
    {f : M →ₗ[K] N} (hne : f ≠ 0) (hc : ∀ l, f ∘ₗ A l = B l ∘ₗ f)
    (hm : ∀ i, (P i 0).map f ≤ Q i 0)
    (g : M →ₗ[K] N) (hg : ∀ l, g ∘ₗ A l = B l ∘ₗ g)
    (hu : ∀ i, (P i 0).map g ≤ Q i 0) : ∃! c : K, g = c • f := by
  obtain ⟨hb, hstep⟩ := hp.bijective_of_shifts hq hi he ha hex hs hf hd ht hne hc hm
  have : Nontrivial M := by
    by_contra! h
    exact hne (Subsingleton.elim _ _)
  exact f.existsUnique_eq_smul_of_filteredCentralizer_eq_bot hb.1 hc hE g hg
    (by rw [range_eq_top.mpr hb.2]; exact le_top)
    (fun i ↦ (hu i).trans (hstep i 0).ge)

variable [IsAlgClosed K]

/-- Over an algebraically closed field a stable filtered module of positive
index has only scalar endomorphisms. An eigenvector can be found on the
finite intersection even when the module itself is infinite dimensional. -/
theorem exists_eq_smul_id
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0)) (hi : 0 < (filtrationDiagonal P 0).index)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n)
    (f : Module.End K M) (hc : ∀ l, f ∘ₗ A l = A l ∘ₗ f)
    (hm : ∀ i, (P i 0).map f ≤ P i 0) :
    ∃ c : K, f = c • LinearMap.id := by
  have hpos := finrank_ker_pos_of_index_pos hi
  have := Module.finite_of_finrank_pos hpos
  have hn := Module.finrank_pos_iff.mp hpos
  let D := Module.End.filteredCentralizer A (fun i ↦ P i 0)
  have hfD : f ∈ D := Module.End.mem_filteredCentralizer_iff.mpr ⟨hc, hm⟩
  have hD : D ≤ (ker (filtrationDiagonal P 0)).endPreserving K := by
    rw [ker_filtrationDiagonal, intersectionStep_def]
    rw [show D = _ from Module.End.filteredCentralizer_def A (fun i ↦ P i 0)]
    exact inf_le_right.trans (iInf_endPreserving_le K (fun i ↦ P i 0))
  let ev := ((ker (filtrationDiagonal P 0)).endPreservingRestrictHom K).comp
    (Subalgebra.inclusion hD)
  have hinj (g : D) (hg : g ≠ 0) : Injective (ev g) := by
    have hg' : g.val ≠ 0 := fun h ↦ hg (Subtype.ext h)
    obtain ⟨hcomm, hmap⟩ := Module.End.mem_filteredCentralizer_iff.mp g.property
    have H := hp.bijective_of_shifts hp hi rfl ha hex hs hf (fun _ _ ↦ rfl)
      (fun i n ↦ (ht i n).imp fun _ h' ↦ ⟨h', h'⟩) hg' hcomm hmap
    have hev : ev g = g.val.restrict ((mem_endPreserving K).mp (hD g.property)) := by
      ext x
      simp [ev]
    rw [hev]
    rw [injective_restrict_iff, ker_eq_bot.mpr H.1.1]
    simp
  have hone : Bijective (ev 1) := by rw [map_one]; exact bijective_id
  obtain ⟨c, h, _⟩ := ev.toLinearMap.existsUnique_eq_smul_of_injective_apply_of_bijective_apply
    hinj (x := 1) hone ⟨f, hfD⟩
  exact ⟨c, congrArg Subtype.val h⟩

/-- A nonzero intertwiner generates the whole space of intertwiners
respecting the zero steps. Adding more homogeneous linear constraints,
for instance preservation of intermediate flag steps, cannot increase
the dimension. -/
theorem existsUnique_eq_smul
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0)) (hq : IsIndexStable B (fun i ↦ Q i 0))
    (hi : 0 < (filtrationDiagonal P 0).index)
    (he : (filtrationDiagonal P 0).index = (filtrationDiagonal Q 0).index)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (hd : ∀ i n, finrank K ((P i n).Subquotient (P i (n + 1))) =
      finrank K ((Q i n).Subquotient (Q i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n ∧ (Q i 0).map (B l) = Q i n)
    {f : M →ₗ[K] N} (hne : f ≠ 0) (hc : ∀ l, f ∘ₗ A l = B l ∘ₗ f)
    (hm : ∀ i, (P i 0).map f ≤ Q i 0)
    (g : M →ₗ[K] N) (hg : ∀ l, g ∘ₗ A l = B l ∘ₗ g)
    (hu : ∀ i, (P i 0).map g ≤ Q i 0) : ∃! c : K, g = c • f := by
  refine hp.existsUnique_eq_smul_of_filteredCentralizer_eq_bot hq hi he ?_ ha hex hs hf hd ht
    hne hc hm g hg hu
  exact Module.End.filteredCentralizer_eq_bot_iff.mpr
    (hp.exists_eq_smul_id hi ha hex hs hf (fun i n ↦ (ht i n).imp fun _ h' ↦ h'.1))

end Submodule.IsIndexStable
