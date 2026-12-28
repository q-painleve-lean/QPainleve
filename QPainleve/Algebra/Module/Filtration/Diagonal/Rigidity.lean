/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Injective
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.Basic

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
    [hkP : FiniteDimensional K (ker (filtrationDiagonal P 0))]
    [hcP : FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    [hkQ : FiniteDimensional K (ker (filtrationDiagonal Q 0))]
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
  rw [filtrationDiagonal_def] at hkP hcP hkQ hi
  rw [filtrationDiagonal_def, filtrationDiagonal_def] at he
  have hz := (hp.map_eq hq hi hne hc hm he).1
  have h (i : ι) (n : ℤ) : (P i n).map f = Q i n := by
    obtain ⟨l, u, v⟩ := ht i n
    rw [← u, ← v, ← Submodule.map_comp, hc, Submodule.map_comp, hz]
  exact ⟨⟨f.injective_of_map_steps_eq ha hex hs h hf hd, hp.surjective hq hi hne hc hm⟩, h⟩

variable [IsAlgClosed K]

/-- Over an algebraically closed field a stable filtered module of positive
index has only scalar endomorphisms. An eigenvector can be found on the
finite intersection even when the module itself is infinite dimensional. -/
theorem exists_eq_smul_id
    [FiniteDimensional K (ker (filtrationDiagonal P 0))]
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0)) (hi : 0 < (filtrationDiagonal P 0).index)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n)
    (f : Module.End K M) (hc : ∀ l, f ∘ₗ A l = A l ∘ₗ f)
    (hm : ∀ i, (P i 0).map f ≤ P i 0) :
    ∃ c : K, f = c • LinearMap.id := by
  have hn : Nontrivial (ker (filtrationDiagonal P 0)) := by
    rw [index_eq_finrank_sub] at hi
    have hpos : 0 < finrank K (ker (filtrationDiagonal P 0)) := by omega
    exact Module.finrank_pos_iff.mp hpos
  have hk : ∀ x ∈ ker (filtrationDiagonal P 0), f x ∈ ker (filtrationDiagonal P 0) := by
    simp only [ker_filtrationDiagonal, intersectionStep_def, mem_iInf]
    exact fun _ hx i ↦ hm i (mem_map_of_mem (hx i))
  obtain ⟨c, h⟩ := Module.End.exists_eigenvalue (f.restrict hk)
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let g := f - c • LinearMap.id
  have hg (l : Λ) : g ∘ₗ A l = A l ∘ₗ g := by
    simp only [g, sub_comp, comp_sub, smul_comp, comp_smul, hc l]
    rfl
  have hu (i : ι) : (P i 0).map g ≤ P i 0 :=
    map_le_iff_le_comap.mpr (Submodule.le_comap_sub_algebraMap
      (map_le_iff_le_comap.mp (hm i)) c)
  have hz : g x = 0 := sub_eq_zero.mpr (congrArg Subtype.val hx.apply_eq_smul)
  by_contra hne
  have H := hp.bijective_of_shifts hp hi rfl ha hex hs hf (fun _ _ ↦ rfl)
    (fun i n ↦ (ht i n).imp fun _ h' ↦ ⟨h', h'⟩) hne hg hu
  exact hx.2 (Subtype.ext (H.1.1 (hz.trans (map_zero g).symm)))

/-- A nonzero intertwiner generates the whole space of intertwiners
respecting the zero steps. Adding more homogeneous linear constraints,
for instance preservation of intermediate flag steps, cannot increase
the dimension. -/
theorem existsUnique_eq_smul
    [FiniteDimensional K (ker (filtrationDiagonal P 0))]
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    [FiniteDimensional K (ker (filtrationDiagonal Q 0))]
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
  obtain ⟨hb, hstep⟩ := hp.bijective_of_shifts hq hi he ha hex hs hf hd ht hne hc hm
  let e := LinearEquiv.ofBijective f hb
  let u := e.symm.toLinearMap ∘ₗ g
  have heq : f ∘ₗ u = g := by
    ext x
    exact e.apply_symm_apply (g x)
  have hc' (l : Λ) : u ∘ₗ A l = A l ∘ₗ u := by
    apply (LinearMap.cancel_left hb.1).mp
    rw [← LinearMap.comp_assoc, heq, ← LinearMap.comp_assoc, hc,
      LinearMap.comp_assoc, heq, hg]
  have hm' (i : ι) : (P i 0).map u ≤ P i 0 := by
    rw [← map_le_map_iff_of_injective hb.1, ← Submodule.map_comp, heq, hstep]
    exact hu i
  obtain ⟨c, h⟩ := hp.exists_eq_smul_id hi ha hex hs hf
    (fun i n ↦ (ht i n).imp fun _ h' ↦ h'.1) u hc' hm'
  have hgf : g = c • f := by rw [← heq, h, comp_smul]; rfl
  exact ⟨c, hgf, fun d hd' ↦ smul_left_injective K hne (hd'.symm.trans hgf)⟩

end Submodule.IsIndexStable
