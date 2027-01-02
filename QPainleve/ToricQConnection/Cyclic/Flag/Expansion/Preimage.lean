/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Order.Filter.NegativeStep
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
import QPainleve.RingTheory.Pure.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# The filtration induced by expansion at a single cyclic factor

Every stage is indexed in the local parameter. The pullbacks exhaust the
source, and the common intersection is precisely the kernel of expansion.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommMonoid W] [Module R W]

variable (D : CyclicEndFlag p F m a t d L)

local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "lat(" k "," j ")" => ProjectiveLattice.toSubmodule (lattice D k j)

variable (f : W →ₗ[R] M)

/-- Preimage of a step in the cyclic refinement under a Laurent expansion. -/
def expansionStep (k : ℤ) (j : Fin (r + 1)) : Submodule R W :=
  (lat(k,j).restrictScalars R).comap f

theorem expansionStep_eq_comap (k : ℤ) (j : Fin (r + 1)) :
    D.expansionStep f k j = (lat(k,j).restrictScalars R).comap f := by rfl

@[simp] theorem mem_expansionStep {k : ℤ} {j : Fin (r + 1)} {w : W} :
    w ∈ D.expansionStep f k j ↔ f w ∈ D.lattice k j := by rfl

theorem expansionStep_monotone (k : ℤ) : Monotone (D.expansionStep f k) :=
  fun _ _ h _ hw ↦ D.lattice_right_monotone k h hw

theorem expansionStep_antitone (j : Fin (r + 1)) : Antitone fun k ↦ D.expansionStep f k j :=
  fun _ _ h _ hw ↦ D.lattice_left_antitone j h hw

theorem expansionStep_first (k : ℤ) :
    D.expansionStep f k 0 = D.expansionStep f (k + 1) (Fin.last r) := by
  rw [expansionStep, expansionStep, lattice_first]

-- When the flag is empty, the last index is zero and this rewrite would repeat.
@[simp] theorem expansionStep_first_of_neZero [NeZero r] (k : ℤ) :
    D.expansionStep f k 0 = D.expansionStep f (k + 1) (Fin.last r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  exact D.expansionStep_first f k

/-- The last step is the preimage of the full ray bound in any cyclic parameter. -/
theorem expansionStep_last {u v : ℤ} (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) :
    D.expansionStep f k (Fin.last r) =
      ((coordinate R M ^ u * F ^ v) ^ k • L.toSubmodule.restrictScalars R).comap f := by
  rw [expansionStep_eq_comap, D.restrictScalars_lattice hb, D.stage_last]

/-- All refinements are exhaustive, even for an arbitrary expansion. -/
@[simp↓] theorem iSup_expansionStep (j : Fin (r + 1)) :
    ⨆ k : ℤ, D.expansionStep f k j = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨i, hi⟩ := (fg_span_singleton (R := R⟦X⟧) (f w)).exists_le_zpow_smul
    (val_unitX.trans PowerSeries.coe_X.symm) (Q := lat(0,j)) (by
      rw [(D.lattice 0 j).span_eq_top]; exact Set.subset_univ _)
  apply le_iSup (fun k ↦ D.expansionStep f k j) (0 + m * i)
  change f w ∈ lat(0 + m * i,j)
  rw [lattice_add_mul_period]
  exact hi (mem_span_singleton_self _)

@[simp↓] theorem iUnion_expansionStep (j : Fin (r + 1)) :
    ⋃ k : ℤ, (D.expansionStep f k j : Set W) = Set.univ := by
  rw [← Submodule.coe_iSup_of_directed _ (D.expansionStep_antitone f j).directed_le,
    D.iSup_expansionStep f j, Submodule.top_coe]

/-- Deep cuts detect exactly the kernel of the individual projection. -/
@[simp↓] theorem iInf_expansionStep (j : Fin (r + 1)) :
    ⨅ k : ℤ, D.expansionStep f k j = LinearMap.ker f := by
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    lat(0,j)
  ext w
  rw [mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    apply (mem_bot R⟦X⟧).mp
    rw [← iInf_zpow_smul_eq_bot («z» := z)
      (val_unitX.trans PowerSeries.coe_X.symm) hc.toIsHausdorff]
    exact (mem_iInf _).mpr fun i ↦ by
      rw [← D.lattice_add_mul_period 0 i j]
      exact h (0 + m * i)
  · intro h k
    rw [mem_expansionStep, h]
    exact (D.lattice k j).toSubmodule.zero_mem

section

variable {f} {U : Type*} [AddCommMonoid U] [Module R U]
    {T : W →ₗ[R] U} {g : U →ₗ[R] M}

/-- Intertwining with an ordered monomial shifts the preimage stage by
the monomial's degree, with no injectivity or surjectivity assumption on `T`. -/
theorem comap_expansionStep_of_intertwine {i j : ℤ}
    (h : ∀ w, g (T w) = (coordinate R M ^ i * F ^ j) • f w) (n : ℤ) (l : Fin (r + 1)) :
    (D.expansionStep g (n + (m * i + a * j)) l).comap T = D.expansionStep f n l := by
  ext w
  rw [mem_comap, expansionStep_eq_comap, expansionStep_eq_comap, mem_comap, mem_comap, h,
    ← D.translate_eq n l i j, mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

/-- A surjective intertwiner translates each expansion stage by the degree
of its monomial. -/
theorem map_expansionStep_of_intertwine {i j : ℤ}
    (h : ∀ w, g (T w) = (coordinate R M ^ i * F ^ j) • f w)
    (n : ℤ) (l : Fin (r + 1)) (hT : Function.Surjective T) :
    (D.expansionStep f n l).map T = D.expansionStep g (n + (m * i + a * j)) l := by
  rw [← D.comap_expansionStep_of_intertwine h n l, map_comap_eq_of_surjective hT]

/-- Comparison under a coordinate monomial, with no injectivity or
surjectivity assumption on the map of sections. -/
theorem comap_expansionStep {b : ℤ}
    (h : ∀ x, g (T x) = (unitX : R⸨X⸩ˣ) ^ b • f x) (n : ℤ) (j : Fin (r + 1)) :
    (D.expansionStep g (n + m * b) j).comap T = D.expansionStep f n j := by
  simpa only [mul_zero, add_zero] using
    D.comap_expansionStep_of_intertwine (i := b) (j := 0)
      (fun x ↦ by
        simpa only [zpow_zero, mul_one, LinearEquiv.smul_def, coordinate_zpow_apply] using h x) n j

/-- A surjective comparison translates the row by the corresponding
multiple of its own period. -/
theorem map_expansionStep {b : ℤ}
    (h : ∀ x, g (T x) = (unitX : R⸨X⸩ˣ) ^ b • f x)
    (n : ℤ) (j : Fin (r + 1)) (hT : Function.Surjective T) :
    (D.expansionStep f n j).map T = D.expansionStep g (n + m * b) j := by
  simpa only [mul_zero, add_zero] using
    D.map_expansionStep_of_intertwine (i := b) (j := 0)
      (fun x ↦ by
        simpa only [zpow_zero, mul_one, LinearEquiv.smul_def, coordinate_zpow_apply] using h x)
      n j hT

end

variable {f}

/-- An intertwining equivalence translates each stage by the degree of its monomial. -/
theorem smul_expansionStep_of_intertwine (g : W ≃ₗ[R] W) (i j : ℤ)
    (hg : ∀ w, f (g • w) = (coordinate R M ^ i * F ^ j) • f w) (k : ℤ) (l : Fin (r + 1)) :
    g • D.expansionStep f k l = D.expansionStep f (k + (m * i + a * j)) l :=
  D.map_expansionStep_of_intertwine (T := g.toLinearMap) hg k l g.surjective

section

open QPainleve.IntegralTorus

private theorem characterAction_smul_expansionStep {q : Rˣ} {B : Operators q (Module.End R W)}
    {s : ℤ} (hp : p ^ s = q)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    B.characterAction (i, j) • D.expansionStep f k l =
      D.expansionStep f (k + (m * (s * i) + a * j)) l := by
  obtain ⟨hX, hY⟩ := (Operators.mem_intertwiners_ofRescale_iff D.semilinear hp B f).mp hf
  rw [Operators.characterAction_smul]
  apply D.smul_expansionStep_of_intertwine (i := s * i) (j := j)
  intro w
  rw [MulAction.apply_ordered_smul hX hY, zpow_mul]

variable {q : Rˣ} {B : Operators q (Module.End R W)} {s : ℤ}
    {M' : Type*} [AddCommGroup M'] [Module R M'] [Module R⟦X⟧ M'] [Module R⸨X⸩ M']
    [IsScalarTower R R⟦X⟧ M'] [IsScalarTower R⟦X⟧ R⸨X⸩ M']
    {F' : M' ≃ₗ[R] M'} {t' : Fin r → R} {d' : Fin r → ℕ}
    {L' : ProjectiveLattice R⟦X⟧ R⸨X⸩ M'}
    {W' : Type*} [AddCommMonoid W'] [Module R W']
    {f' : W' →ₗ[R] M'} {B' : Operators q (Module.End R W')}

/-- An intertwiner taking one expansion step bijectively onto the
corresponding step does so at the same flag position in every degree
differing by a character degree. -/
theorem bijOn_expansionStep_of_bijOn_expansionStep
    (D' : CyclicEndFlag p F' m a t' d' L') (hp : p ^ s = q)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (hf' : f' ∈ B'.intertwiners (Operators.ofRescale D'.semilinear hp))
    {u : W →ₗ[R] W'} (hu : u ∈ B.intertwiners B') {n : ℤ} {l : Fin (r + 1)}
    (hb : Set.BijOn u (D.expansionStep f n l) (D'.expansionStep f' n l))
    {k : ℤ} (hk : k - n ∈ Set.range (degree ((m : ℤ) * s, a))) :
    Set.BijOn u (D.expansionStep f k l) (D'.expansionStep f' k l) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hk
  have he : n + (m * (s * x) + a * y) = k := by
    rw [degree_apply] at hxy
    linarith
  have hc (w : W) : B'.characterAction (x, y) (u w) = u (B.characterAction (x, y) w) := by
    rw [Operators.characterAction_apply, Operators.characterAction_apply]
    exact ((B.mem_intertwiners_iff_semiconj_lift B' u).mp hu _ w).symm
  rw [← he, ← D.characterAction_smul_expansionStep hp hf n l x y,
    ← D'.characterAction_smul_expansionStep hp hf' n l x y]
  apply (Set.bijOn_comp_iff (B.characterAction (x, y)).injective.injOn).mp
  exact (((B'.characterAction (x, y)).injective.bijOn_image).comp hb).congr fun w _ ↦ hc w

/-- Bijectivity of an intertwiner on a single expansion step implies
bijectivity on the entire source module whenever the character degree
map is nonzero. -/
theorem bijective_of_bijOn_expansionStep
    (D' : CyclicEndFlag p F' m a t' d' L')
    (hsa : s ≠ 0 ∨ a ≠ 0) (hp : p ^ s = q)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (hf' : f' ∈ B'.intertwiners (Operators.ofRescale D'.semilinear hp))
    {u : W →ₗ[R] W'} (hu : u ∈ B.intertwiners B') {n : ℤ} {l : Fin (r + 1)}
    (hb : Set.BijOn u (D.expansionStep f n l) (D'.expansionStep f' n l)) :
    Function.Bijective u := by
  have ⟨g, hg⟩ : ∃ g : ℤ × ℤ, degree ((m : ℤ) * s, a) g < 0 := by
    have hv : ∃ g : ℤ × ℤ, degree ((m : ℤ) * s, a) g ≠ 0 := by
      rcases hsa with hs | ha
      · exact ⟨(1, 0), by
          simpa [degree_apply] using mul_ne_zero (Int.natCast_ne_zero.mpr D.m_pos.ne') hs⟩
      · exact ⟨(0, 1), by simpa [degree_apply] using ha⟩
    obtain ⟨g, hne⟩ := hv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨g, hlt⟩
    · exact ⟨-g, by rwa [map_neg, neg_lt_zero]⟩
  let w : ℤ := degree ((m : ℤ) * s, a) g
  have ha : Antitone fun k ↦ (D.expansionStep f k l : Set W) :=
    fun _ _ h ↦ D.expansionStep_antitone f l h
  have ha' : Antitone fun k ↦ (D'.expansionStep f' k l : Set W') :=
    fun _ _ h ↦ D'.expansionStep_antitone f' l h
  have hm := ha.monotone_add_nsmul hg.le n
  have h := Set.bijOn_iUnion_of_directed
    (s := fun t : ℕ ↦ (D.expansionStep f (n + t • w) l : Set W)) hm.directed_le
    (fun t ↦ D.bijOn_expansionStep_of_bijOn_expansionStep D' hp hf hf' hu hb
      ⟨(t : ℤ) • g, by rw [map_zsmul]; simp [w]⟩)
  unfold Set.iUnion at h
  rw [ha.iSup_add_nsmul hg n, ha'.iSup_add_nsmul hg n, Set.iSup_eq_iUnion, Set.iSup_eq_iUnion,
    D.iUnion_expansionStep f l, D'.iUnion_expansionStep f' l, Set.bijOn_univ] at h
  exact h

end

/-- Every intermediate lattice is recovered by taking the power series span
of expansions that meet its bound. -/
theorem span_image_expansionStep (hz : z • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (k : ℤ) (j : Fin (r + 1)) :
    span R⟦X⟧ (f '' (D.expansionStep f k j : Set W)) = lat(k,j) := by
  apply f.span_image_preimage_eq_of_span_eq hz
  rw [(D.lattice k j).span_eq_top, hsp]

/-- A spanning expansion detects the flag from one cut for each intermediate
step. The cuts need not occur at the same degree. -/
theorem eq_iff_expansionStep_eq (E : CyclicEndFlag p F m a t d L)
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤) (n : Fin (r + 1) → ℤ) :
    D = E ↔ ∀ j, j ≠ 0 → j ≠ Fin.last r →
      D.expansionStep f (n j) j = E.expansionStep f (n j) j := by
  refine ⟨by rintro rfl; exact fun _ _ _ ↦ rfl, fun H ↦ ?_⟩
  apply D.ext_of_lattice_eq
  intro j h₀ hj
  refine ⟨n j, ProjectiveLattice.toSubmodule_injective ?_⟩
  rw [← D.span_image_expansionStep hz hf, ← E.span_image_expansionStep hz hf, H j h₀ hj]

/-- If an equivalence records all expansion steps at one degree, its inverse
recovers the lattices there by taking the span of each recorded step. -/
theorem lattice_symm_of_expansionStep (hz : z • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (k : ℤ)
    {H : Type*} (e : CyclicEndFlag p F m a t d L ≃ H)
    (read : H → Fin (r + 1) → Submodule R W)
    (he : ∀ D, read (e D) = D.expansionStep f k) (C : H) (j : Fin (r + 1)) :
    ((e.symm C).lattice k j).toSubmodule = span R⟦X⟧ (f '' (read C j : Set W)) := by
  have h := (e.symm C).span_image_expansionStep hz hsp k j
  rw [← he, e.apply_symm_apply] at h
  exact h.symm

variable {V : Type*} [AddCommGroup V] [Module R V] {g : V →ₗ[R] M}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range g = Set.range g)
    (hf : span R⸨X⸩ (Set.range g) = ⊤)

include hz hf

/-- All principal parts, also at intermediate flag positions, form
a projective coefficient module. -/
theorem projective_quotient_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    Module.Projective R (V ⧸ D.expansionStep g k j) := by
  rw [expansionStep_eq_comap]
  exact LinearMap.projective_quotient_comap_restrictScalars hz hf (D.lattice k j).span_eq_top

/-- The submodule cut out by any single flag bound stays embedded
after tensoring with an arbitrary module. -/
theorem isPure_expansionStep (k : ℤ) (j : Fin (r + 1)) :
    (D.expansionStep g k j).subtype.IsPure := by
  have := D.projective_quotient_expansionStep hz hf k j
  exact Submodule.isPure_subtype_restrictScalars_of_flat_quotient (R := R) (D.expansionStep g k j)

end QPainleve.ToricQConnection.CyclicEndFlag
