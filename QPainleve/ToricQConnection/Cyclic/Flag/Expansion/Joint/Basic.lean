/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.LinearAlgebra.Pi.Basic
import QPainleve.ToricQConnection.Cyclic.Flag.PeriodRank
import TauCeti.LinearAlgebra.Pi
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Recovery
import QPainleve.LinearAlgebra.Span.Preimage

/-!
# Simultaneous recovery of cyclic end lattices and their finite quotients

One space of sections supplies one Laurent expansion into the product
of the punctured factors. We can reconstruct each stage even when all
the other rays impose bounds at the same time. Intervals between these
joint bounds are products of local jets, including partial flags.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))

local notation "lat(" i "," k "," j ")" => ProjectiveLattice.toSubmodule
  (lattice (D i) (k i) (j i))
local notation "step(" i "," k "," j ")" => Submodule.restrictScalars R lat(i,k,j)

section

variable {W : Type*} [AddCommMonoid W] [Module R W] (f : W →ₗ[R] ∀ i, M i)

/-- Impose a possibly different degree and flag position on each ray. -/
def jointPreimage (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) : Submodule R W :=
  (Submodule.pi Set.univ (fun i ↦ step(i,k,j))).comap f

theorem jointPreimage_def (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) :
    jointPreimage D f k j = (Submodule.pi Set.univ (fun i ↦ step(i,k,j))).comap f := by
  rw [jointPreimage]

/-- A joint bound is the intersection of the individual ray bounds. -/
theorem jointPreimage_eq_iInf_expansionStep (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) :
    jointPreimage D f k j = ⨅ i, (D i).expansionStep (LinearMap.proj i ∘ₗ f) (k i) (j i) := by
  simp only [jointPreimage_def, Submodule.comap_pi_eq_iInf, ← expansionStep_eq_comap]

@[simp] theorem mem_jointPreimage {k : ι → ℤ} {j : ∀ i, Fin (r i + 1)} {w : W} :
    w ∈ jointPreimage D f k j ↔ ∀ i, f w i ∈ (D i).lattice (k i) (j i) := by
  simp [jointPreimage, Submodule.mem_comap, Submodule.mem_pi]

section

variable {p' : ι → Rˣ} {F' : ∀ i, M i ≃ₗ[R] M i}
    {m' r' : ι → ℕ} {a' : ι → ℤ}
    {t' : ∀ i, Fin (r' i) → R} {d' : ∀ i, Fin (r' i) → ℕ}
    {L' : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (E : ∀ i, CyclicEndFlag (p' i) (F' i) (m' i) (a' i) (t' i) (d' i) (L' i))
    {l k : ι → ℤ} {s : ∀ i, Fin (r i + 1)} {j : ∀ i, Fin (r' i + 1)}

/-- Pointwise inclusion suffices for arbitrary families and arbitrary expansions. -/
theorem jointPreimage_mono
    (h : ∀ i, (D i).lattice (l i) (s i) ≤ (E i).lattice (k i) (j i)) :
    jointPreimage D f l s ≤ jointPreimage E f k j :=
  fun _ hw ↦ (mem_jointPreimage E f).mpr fun i ↦ h i ((mem_jointPreimage D f).mp hw i)

end

section

variable (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))

local notation "π(" i ")" => (LinearMap.proj i ∘ₗ f)

/-- Joint separation can be checked on the combined expansion. -/
@[simp↓] theorem iInf₂_expansionStep :
    (⨅ i, ⨅ n : ℤ, (D i).expansionStep π(i) (n + k i) (j i)) = LinearMap.ker f := by
  have he (i : ι) : (⨅ n : ℤ, (D i).expansionStep π(i) (n + k i) (j i)) = LinearMap.ker π(i) :=
    (Equiv.iInf_comp (g := fun n ↦ (D i).expansionStep π(i) n (j i)) (Equiv.addRight (k i))).trans
      ((D i).iInf_expansionStep π(i) (j i))
  simp only [he]
  exact (LinearMap.ker_pi (fun i ↦ π(i))).symm

/-- It suffices to raise all degrees simultaneously. -/
@[simp↓] theorem iInf_jointPreimage :
    (⨅ n : ℤ, jointPreimage D f (fun i ↦ n + k i) j) = LinearMap.ker f := by
  simp only [jointPreimage_eq_iInf_expansionStep]
  rw [iInf_comm]
  exact iInf₂_expansionStep D f k j

/-- For finitely many rays, lowering all bounds together exhausts the source,
including when some bounds cut out intermediate steps of a flag. -/
@[simp↓] theorem iSup_jointPreimage [Finite ι] :
    (⨆ n : ℤ, jointPreimage D f (fun i ↦ n + k i) j) = ⊤ := by
  let P (n : ℤᵒᵈ) (i : ι) := (D i).expansionStep π(i) (OrderDual.ofDual n + k i) (j i)
  have ha : Monotone P :=
    fun _ _ h i ↦ (D i).expansionStep_antitone π(i) (j i) (add_le_add_left h _)
  have he (i : ι) : (⨆ n, P n i) = ⊤ :=
    (Equiv.iSup_comp (g := fun n ↦ (D i).expansionStep π(i) n (j i)) (Equiv.addRight (k i))).trans
      ((D i).iSup_expansionStep π(i) (j i))
  simp only [jointPreimage_eq_iInf_expansionStep]
  change (⨆ n, ⨅ i, P n i) = ⊤
  rw [iSup_iInf_eq_iInf_iSup_of_monotone ha]
  simp [he]

/-- Raising all cuts together shrinks the space of bounded sections. -/
theorem jointPreimage_add_antitone :
    Antitone fun n : ℤ ↦ jointPreimage D f (fun i ↦ n + k i) j :=
  fun _ _ h ↦ jointPreimage_mono D f D fun i ↦
    (D i).lattice_left_antitone (j i) (add_le_add_left h _)

/-- A single degree shift suffices to bound the poles of a section. -/
theorem exists_mem_jointPreimage_add [Finite ι] (w : W) :
    ∃ n : ℤ, w ∈ jointPreimage D f (fun i ↦ n + k i) j :=
  (mem_iSup_of_directed _ (jointPreimage_add_antitone D f k j).directed_le).mp
    (by rw [iSup_jointPreimage]; exact mem_top)

end

section

variable {p' : ι → Rˣ} {F' : ∀ i, M i ≃ₗ[R] M i}
    {m' r' : ι → ℕ} {a' : ι → ℤ}
    {t' : ∀ i, Fin (r' i) → R} {d' : ∀ i, Fin (r' i) → ℕ}
    {L' : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (E : ∀ i, CyclicEndFlag (p' i) (F' i) (m' i) (a' i) (t' i) (d' i) (L' i))
    {l k : ι → ℤ} {s : ∀ i, Fin (r i + 1)} {j : ∀ i, Fin (r' i + 1)}

/-- A spanning expansion detects inclusion between bounds from different
families, even when the flag lengths and the reference lattices differ. -/
theorem jointPreimage_le_iff [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤) :
    jointPreimage D f l s ≤ jointPreimage E f k j ↔
      ∀ i, (D i).lattice (l i) (s i) ≤ (E i).lattice (k i) (j i) := by
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_jointPreimage]
  exact f.forall_mem_subset_iff hz (L := fun i ↦ lat(i,l,s))
    (K := fun i ↦ ((E i).lattice (k i) (j i)).toSubmodule)
    ((Submodule.span_pi_eq_top fun i ↦ ((D i).lattice (l i) (s i)).span_eq_top).trans hf.symm)

end

variable [Finite ι] {f}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

include hz hf

/-- All the local lattices are recovered from the same joint bound. -/
theorem span_image_jointPreimage (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) (i : ι) :
    span R⟦X⟧ ((fun w ↦ f w i) '' (jointPreimage D f k j : Set W)) = lat(i,k,j) := by
  have he : (jointPreimage D f k j : Set W) = {w | ∀ l, f w l ∈ lat(l,k,j)} := by
    ext w
    exact mem_jointPreimage D f
  rw [he]
  exact f.span_image_proj_forall_mem hz (L := fun l ↦ lat(l,k,j))
    ((Submodule.span_pi_eq_top fun l ↦ ((D l).lattice (k l) (j l)).span_eq_top).trans hf.symm) i

/-- A set of simultaneous tests suffices as soon as every intermediate
position on every ray occurs in some test. The degrees and the constraints
on all the other rays are arbitrary and may vary between tests. -/
theorem ext_of_jointPreimage_of_cover
    {E : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i)}
    {A : Type*} (k : A → ι → ℤ) (j : A → ∀ i, Fin (r i + 1))
    (hc : ∀ i l, l ≠ 0 → l ≠ Fin.last (r i) → ∃ u, j u i = l)
    (h : ∀ u, jointPreimage D f (k u) (j u) = jointPreimage E f (k u) (j u)) : D = E := by
  funext i
  apply ext_of_lattice_eq
  intro l h₀ hl
  obtain ⟨u, rfl⟩ := hc i l h₀ hl
  exact ⟨k u i, le_antisymm ((jointPreimage_le_iff D f E hz hf).mp (h u).le i)
    ((jointPreimage_le_iff E f D hz hf).mp (h u).ge i)⟩

/-- A family of flags is determined by the joint algebraic bounds
at degree zero, without relaxing the constraints at any other ray. -/
theorem ext_of_jointPreimage
    {E : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i)}
    (h : ∀ j, jointPreimage D f 0 j = jointPreimage E f 0 j) : D = E := by
  exact ext_of_jointPreimage_of_cover D hz hf (fun _ ↦ 0) id
    (fun i l _ _ ↦ Function.surjective_eval (β := fun j ↦ Fin (r j + 1)) i l) h

section

variable {S V : Type*} [CommRing S] [AddCommMonoid V] [Module S V]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module S (N i)]
    [∀ i, Module S⟦X⟧ (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)] [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    {p' : ι → Sˣ} {F' : ∀ i, N i ≃ₗ[S] N i}
    {r' m' : ι → ℕ} {a' : ι → ℤ}
    {t' : ∀ i, Fin (r' i) → S} {d' : ∀ i, Fin (r' i) → ℕ}
    {L' : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (N i)}
    (E : ∀ i, CyclicEndFlag (p' i) (F' i) (m' i) (a' i) (t' i) (d' i) (L' i))
    {g : V →ₗ[S] ∀ i, N i} {σ : R⟦X⟧ →+* S⟦X⟧} {b : ∀ i, M i →ₛₗ[σ] N i} {u : W → V}
    (h : ∀ w i, g (u w) i = b i (f w i))

include h

/-- Preservation of one joint bound detects preservation in every
factor. Only the expansion of the source needs to span. -/
theorem mapsTo_jointPreimage_iff (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))
    (l : ι → ℤ) (s : ∀ i, Fin (r' i + 1)) :
    Set.MapsTo u (jointPreimage D f k j) (jointPreimage E g l s) ↔
      ∀ i, Set.MapsTo (b i) ((D i).lattice (k i) (j i)) ((E i).lattice (l i) (s i)) := by
  have he (i : ι) := mapsTo_preimage_iff_of_commutes (a := u) (b := b i)
    (g := fun w ↦ g w i) (K := ((E i).lattice (l i) (s i)).toSubmodule)
    (span_image_jointPreimage D hz hf k j i) (fun w ↦ h w i)
  exact ⟨fun hu i ↦ (he i).mp fun _ hw ↦ (mem_jointPreimage E g).mp (hu hw) i,
    fun hb _ hw ↦ (mem_jointPreimage E g).mpr fun i ↦ (he i).mpr (hb i) hw⟩

/-- For intertwiners, the joint bounds at degree zero test every
integer translate at every ray. -/
theorem forall_mapsTo_jointPreimage_zero_iff
    {t' : ∀ i, Fin (r i) → S} {d' : ∀ i, Fin (r i) → ℕ}
    (E : ∀ i, CyclicEndFlag (p' i) (F' i) (m i) (a i) (t' i) (d' i) (L' i))
    (hZ : ∀ i x, b i ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b i x)
    (hF : ∀ i x, b i (F i x) = F' i (b i x)) :
    (∀ j, Set.MapsTo u (jointPreimage D f 0 j) (jointPreimage E g 0 j)) ↔
      ∀ i k j, Set.MapsTo (b i) ((D i).lattice k j) ((E i).lattice k j) := by
  simp only [mapsTo_jointPreimage_iff D hz hf E h, mapsTo_lattice_iff _ _ (hZ _) (hF _),
    forall_const]
  refine ⟨fun H i j ↦ ?_, fun H j i ↦ H i (j i)⟩
  obtain ⟨s, hs⟩ := Function.surjective_eval (β := fun l ↦ Fin (r l + 1)) i j
  change s i = j at hs
  exact hs ▸ H s i

end

end

variable {W : Type*} [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i}
    [Finite ι] (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {k : ι → ℤ} {j s : ∀ i, Fin (r i + 1)}

include hz hf in
/-- Every joint interval with nonnegative degree displacements and
nested flags in the stationary degrees is finite projective. Its rank
is the sum of the crossed multiplicities, including partial degrees.
An unchanged bound contributes zero. -/
theorem finite_projective_rankAtStalk_jointSubquotient (n : ι → ℕ)
    (hj : ∀ i, n i = 0 → (D i).lattice (k i) (s i) ≤ (D i).lattice (k i) (j i)) :
    let l := fun i ↦ k i + (n i : ℤ)
    let U := jointPreimage D f k j
    let V := jointPreimage D f l s
    V ≤ U ∧ Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        ∑ᶠ i, cyclicJetRank (d i) (n i) (j i) (s i) := by
  intro l U V
  have H (i : ι) := (D i).finite_projective_rankAtStalk_lattice_subquotient
    (k i) (n i) (j i) (s i) (hj i)
  have h (i : ι) : (D i).lattice (l i) (s i) ≤ (D i).lattice (k i) (j i) := (H i).1
  let T i := (step(i,k,j)).Subquotient step(i,l,s)
  let e : U.Subquotient V ≃ₗ[R] ∀ i, T i :=
    LinearMap.piSubquotientEquivOfSpanEqTop hz hf
      (fun i ↦ ((D i).lattice (l i) (s i)).span_eq_top) (S := fun i ↦ step(i,k,j)) h
  have (i : ι) : Module.Finite R (T i) := (H i).2.1
  have (i : ι) : Projective R (T i) := (H i).2.2.1
  refine ⟨jointPreimage_mono D f D h, Module.Finite.equiv e.symm,
    Projective.of_equiv e.symm, fun x ↦ ?_⟩
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_pi]
  exact finsum_congr fun i ↦ (H i).2.2.2 x

end QPainleve.ToricQConnection.CyclicEndFlag
