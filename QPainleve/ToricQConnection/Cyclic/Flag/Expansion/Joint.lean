/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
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

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    (f : W →ₗ[R] ∀ i, M i)

local notation "lat(" i "," k "," j ")" => ProjectiveLattice.toSubmodule
  (lattice (D i) (k i) (j i))
local notation "step(" i "," k "," j ")" => Submodule.restrictScalars R lat(i,k,j)

/-- Impose a possibly different degree and flag position on each ray. -/
def jointPreimage (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) : Submodule R W :=
  (Submodule.pi Set.univ (fun i ↦ step(i,k,j))).comap f

theorem jointPreimage_def (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) :
    jointPreimage D f k j = (Submodule.pi Set.univ (fun i ↦ step(i,k,j))).comap f := by
  rw [jointPreimage]

@[simp] theorem mem_jointPreimage {k : ι → ℤ} {j : ∀ i, Fin (r i + 1)} {w : W} :
    w ∈ jointPreimage D f k j ↔ ∀ i, f w i ∈ (D i).lattice (k i) (j i) := by
  simp [jointPreimage, Submodule.mem_comap, Submodule.mem_pi]

/-- Pointwise inclusion suffices for arbitrary families and arbitrary expansions. -/
theorem jointPreimage_mono {k l : ι → ℤ} {j s : ∀ i, Fin (r i + 1)}
    (h : ∀ i, (D i).lattice (l i) (s i) ≤ (D i).lattice (k i) (j i)) :
    jointPreimage D f l s ≤ jointPreimage D f k j :=
  fun _ hw ↦ (mem_jointPreimage D f).mpr fun i ↦ h i ((mem_jointPreimage D f).mp hw i)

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

/-- A family of flags is determined by the joint algebraic bounds
at degree zero, without relaxing the constraints at any other ray. -/
theorem ext_of_jointPreimage
    {E : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i)}
    (h : ∀ j, jointPreimage D f 0 j = jointPreimage E f 0 j) : D = E := by
  funext i
  apply CyclicEndFlag.ext
  funext b
  apply ProjectiveLattice.toSubmodule_injective
  obtain ⟨j, hj⟩ := Function.surjective_eval (β := fun l ↦ Fin (r l + 1)) i b
  change j i = b at hj
  have he := congrArg (fun U : Submodule R W ↦ span R⟦X⟧ ((fun w ↦ f w i) '' (U : Set W))) (h j)
  simpa only [span_image_jointPreimage _ hz hf, Pi.zero_apply, lattice_zero, hj] using he

section

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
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

variable {k l : ι → ℤ} {j s : ∀ i, Fin (r i + 1)}

/-- Inclusion of joint bounds is equivalent to inclusion at each ray. -/
theorem jointPreimage_le_iff :
    jointPreimage D f l s ≤ jointPreimage D f k j ↔
      ∀ i, (D i).lattice (l i) (s i) ≤ (D i).lattice (k i) (j i) := by
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_jointPreimage]
  exact f.forall_mem_subset_iff hz (L := fun i ↦ lat(i,l,s)) (K := fun i ↦ lat(i,k,j))
    ((Submodule.span_pi_eq_top fun i ↦ ((D i).lattice (l i) (s i)).span_eq_top).trans hf.symm)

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
  refine ⟨jointPreimage_mono D f h, Module.Finite.equiv e.symm,
    Projective.of_equiv e.symm, fun x ↦ ?_⟩
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_pi]
  exact finsum_congr fun i ↦ (H i).2.2.2 x

end QPainleve.ToricQConnection.CyclicEndFlag
