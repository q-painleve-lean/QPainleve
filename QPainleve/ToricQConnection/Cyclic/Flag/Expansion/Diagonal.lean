/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Approximation
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.OppositeShifts
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.LinearAlgebra.Pi.Subtype
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic

/-!
# Uniform approximation for cuts of opposite cyclic ends

A single period on the negative side gives a finite module of principal
parts. Lift its generators with a common bound at zero. The opposite
coordinate shifts then lift all principal parts with that same bound.
No surjectivity assumption on a two-ended diagonal is needed.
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
    {W : Type*} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop)

local notation "I₀" => Subtype e
local notation "I₁" => {i // ¬e i}
local notation "π₀" => LinearMap.pi (φ := fun i : I₀ ↦ M i.val) (fun i ↦ f i.val)
local notation "π₁" => LinearMap.pi (φ := fun i : I₁ ↦ M i.val) (fun i ↦ f i.val)
local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "P(" i "," n "," j ")" => expansionStep (D i) (f i) n j
local notation "row(" s ")" => fun i n ↦ P(i,n,s i)
local notation "Δ(" l "," s ")" => filtrationDiagonal (row(s)) l

variable {T : W ≃ₗ[R] W}
    (h₀ : ∀ i, e i → ∀ x, f i (T x) = (unitX : R⸨X⸩ˣ) • f i x)
    (h₁ : ∀ i, ¬e i → ∀ x, f i (T x) = (unitX : R⸨X⸩ˣ)⁻¹ • f i x)
    (hp : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (hs : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (hm : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)

omit [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [Finite ι] in
include h₁ in
private theorem unitX_smul_range_negative : z • Set.range (π₁) = Set.range (π₁) := by
  have h : ∀ x, π₁ (T x) = z⁻¹ • π₁ x := fun x ↦
    funext fun i ↦ h₁ _ i.property x
  simpa only [zpow_neg_one, inv_inv] using MulAction.zpow_smul_range T.surjective h (-1)

include h₀ h₁ hm in
/-- Relaxing the degrees at zero makes the two modules of admissible
sections cover the torus. One bound works for every flag position and
every weaker cut, without a spanning assumption at zero. -/
theorem exists_sup_intersectionStep_expansionStep_eq_top (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ s : ∀ i, Fin (r i + 1),
      intersectionStep (fun (i : I₀) k ↦ P(i.val,k,s i.val)) (fun i ↦ l i.val) ⊔
        intersectionStep (fun (i : I₁) k ↦ P(i.val,k,s i.val)) (fun i ↦ l i.val) = ⊤ := by
  let s : ∀ i, Fin (r i + 1) := fun _ ↦ 0
  let b (i : I₁) := -(m i.val : ℤ)
  have hb (i : I₁) : b i < 0 := neg_neg_of_pos (Int.natCast_pos.mpr (D i.val).m_pos)
  refine Exists.imp ?_ (exists_sup_intersectionStep_eq_top_of_finite
    (F := fun (i : I₀) k ↦ P(i.val,k,s i.val))
    (G := fun (i : I₁) k ↦ P(i.val,k,s i.val))
    (fun i ↦ (D i.val).expansionStep_antitone _ _)
    (fun i ↦ (D i.val).iSup_expansionStep _ _)
    (fun i ↦ (D i.val).expansionStep_antitone _ _)
    (fun i ↦ (D i.val).iSup_expansionStep _ _) (T := T) hb ?_ ?_
    (fun i ↦ c i.val) (fun i ↦ c i.val) ?_)
  · intro n hn l h g j
    apply top_unique
    rw [← hn]
    refine sup_le_sup (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact (mem_intersectionStep _).mpr fun i ↦
        (D i.val).expansionStep_monotone _ _ (Fin.zero_le (j i.val))
          ((D i.val).expansionStep_antitone _ _ (h i.val i.property)
            ((mem_intersectionStep _).mp hx i))
    · exact (mem_intersectionStep _).mpr fun i ↦
        (D i.val).expansionStep_monotone _ _ (Fin.zero_le (j i.val))
          ((D i.val).expansionStep_antitone _ _ (g i.val i.property)
            ((mem_intersectionStep _).mp hx i))
  · intro i k
    rw [map_expansionStep (D i.val) (T := T.toLinearMap) (f := f i.val) (g := f i.val)
      (b := 1) (by rw [zpow_one]; exact h₀ i.val i.property) k (s i.val) T.surjective]
    exact (D i.val).expansionStep_antitone _ _ (by simp)
  · intro i k
    simpa only [mul_neg_one, b] using
      map_expansionStep (D i.val) (T := T.toLinearMap) (f := f i.val) (g := f i.val)
        (b := -1)
        (by rw [zpow_neg_one]; exact h₁ i.val i.property) k (s i.val) T.surjective
  · rw [intersectionStep_expansionStep, intersectionStep_expansionStep]
    have H := finite_projective_rankAtStalk_jointSubquotient (fun i : I₁ ↦ D i.val)
      (f := π₁) (unitX_smul_range_negative e h₁) hm (k := fun i ↦ c i.val + b i)
      (j := fun i ↦ s i.val) (s := fun i ↦ s i.val)
      (fun i ↦ m i.val) (fun _ _ ↦ le_rfl)
    dsimp only at H
    rw [show (fun i : I₁ ↦ c i.val + b i + (m i.val : ℤ)) = (fun i ↦ c i.val) by
      funext i
      simp [b, add_assoc]] at H
    exact H.2.1

include hp hs in
/-- With split Laurent spans at both ends, simultaneous lifting at a fixed
cut is equivalent to covering the module by the two intersections.
Each joint range need only be stable under its own local parameter.
Neither joint expansion has to span the full product. -/
theorem surjective_filtrationDiagonal_expansionStep_iff
    (hz : z • Set.range (π₀) = Set.range (π₀))
    (hw : z • Set.range (π₁) = Set.range (π₁))
    (l : ι → ℤ) (s : ∀ i, Fin (r i + 1)) :
    Function.Surjective Δ(l,s) ↔
      intersectionStep (fun (i : I₀) k ↦ P(i.val,k,s i.val)) (fun i ↦ l i.val) ⊔
        intersectionStep (fun (i : I₁) k ↦ P(i.val,k,s i.val)) (fun i ↦ l i.val) = ⊤ := by
  have hu := surjective_pi_mkQ_expansionStep (fun i : I₀ ↦ D i.val)
    (f := fun i ↦ f i.val) hz hp
    (fun i ↦ l i.val) (fun i ↦ s i.val)
  have hv := surjective_pi_mkQ_expansionStep (fun i : I₁ ↦ D i.val)
    (f := fun i ↦ f i.val) hw hs
    (fun i ↦ l i.val) (fun i ↦ s i.val)
  rw [filtrationDiagonal_def, LinearMap.surjective_pi_iff_subtype _ e, and_iff_right hu]
  refine (LinearMap.surjective_domRestrict_iff hv).trans ?_
  rw [codisjoint_iff, LinearMap.ker_pi, LinearMap.ker_pi]
  simp only [ker_mkQ, intersectionStep_def]

include h₀ h₁ hp hm in
/-- The same bound works for every flag position and every weaker cut.
At infinity even the original degrees are allowed. -/
theorem exists_forall_surjective_filtrationDiagonal_expansionStep (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ s : ∀ i, Fin (r i + 1), Function.Surjective Δ(l,s) := by
  obtain ⟨n, hu⟩ := exists_sup_intersectionStep_expansionStep_eq_top D e h₀ h₁ hm c
  have hs : span R⸨X⸩ (Set.range (π₁)) =
      Submodule.pi Set.univ (fun i ↦ (span R⸨X⸩ (Set.range (π₁))).map (LinearMap.proj i)) := by
    rw [hm]
    symm
    apply top_unique
    intro x _
    exact mem_pi.mpr fun _ _ ↦ ⟨x, mem_top, rfl⟩
  have hz : z • Set.range (π₀) = Set.range (π₀) := by
    have h : ∀ x, π₀ (T x) = z • π₀ x := fun x ↦ funext fun i ↦ h₀ _ i.property x
    simpa only [zpow_one] using MulAction.zpow_smul_range T.surjective h 1
  exact ⟨n, fun l h g s ↦ (surjective_filtrationDiagonal_expansionStep_iff D e hp hs hz
    (unitX_smul_range_negative e h₁) l s).mpr (hu l h g s)⟩

include h₀ h₁ hp hm in
/-- One bound at zero suffices for surjectivity and base change of the
intersection at every flag position. The cuts can vary independently,
and the degrees at infinity may stay fixed. -/
theorem exists_forall_surjective_filtrationDiagonal_baseChange_expansionStep (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ (s : ∀ i, Fin (r i + 1)) (S : Type*) [Ring S] [Algebra R S],
      let Q := fun i k ↦ (P(i,k,s i)).baseChange S
      Function.Surjective (filtrationDiagonal Q l) ∧
        (intersectionStep (row(s)) l).baseChange S = intersectionStep Q l := by
  obtain ⟨n, hn⟩ := exists_forall_surjective_filtrationDiagonal_expansionStep D e h₀ h₁ hp hm c
  refine ⟨n, ?_⟩
  intro l h g s S _ _ Q
  have hs := hn l h g s
  rw [filtrationDiagonal_def] at hs ⊢
  rw [intersectionStep_def, intersectionStep_def]
  exact ⟨surjective_pi_mkQ_baseChange S _ hs, baseChange_iInf_of_surjective_pi_mkQ S _ hs⟩

include h₀ h₁ hp hm in
/-- After arbitrary scalar extension, the diagonal at a sufficiently
relaxed cut is still onto and its kernel is the extended intersection.
The bound is chosen before the algebra and all flag positions. -/
theorem eventually_surjective_filtrationDiagonal_baseChange_expansionStep
    (c : ι → ℤ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : ∀ i, Fin (r i + 1)) (S : Type*) [Ring S] [Algebra R S],
      let l := fun i ↦ c i - n
      let Q := fun i k ↦ (P(i,k,s i)).baseChange S
      Function.Surjective (filtrationDiagonal Q l) ∧
        (intersectionStep (row(s)) l).baseChange S = intersectionStep Q l := by
  obtain ⟨n, hn⟩ :=
    exists_forall_surjective_filtrationDiagonal_baseChange_expansionStep D e h₀ h₁ hp hm c
  filter_upwards [Filter.eventually_ge_atTop n] with k hk
  exact hn _ (fun i _ ↦ sub_le_sub_left (Int.ofNat_le.mpr hk) _)
    (fun i _ ↦ sub_le_self _ (Int.natCast_nonneg k))

end QPainleve.ToricQConnection.CyclicEndFlag
