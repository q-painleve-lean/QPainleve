/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Order.Filter.NegativeStep

/-!
# Character action on the filtration of one ray

Only the two generator identities are needed. Neither a faithful
projection to the factor nor a density hypothesis is required for
the shift law.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open LinearEquiv LinearMap.GeneralLinearGroup QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m r : ℕ} {a : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable [AddCommMonoid W] [Module R W] {q : Rˣ}
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

local notation "z" => coordinate R M
local notation "X" => toLinearEquiv B.X
local notation "Y" => toLinearEquiv B.F

variable (D : CyclicEndFlag p F m a t d L)

/-- Each normalized character translates the full ordered ray
filtration by the degree of the ordered monomial in the local coordinate and shift. -/
theorem map_character_expansionStep {e : ℤ}
    (hX : ∀ w, f (X • w) = (z ^ e) • f w)
    (hY : ∀ w, f (Y • w) = F • f w)
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (D.expansionStep f k l).map (B.lift (Z q (i, j))) =
      D.expansionStep f (k + (m * (e * i) + a * j)) l := by
  rw [← B.characterAction_toLinearMap]
  change B.characterAction (i, j) • D.expansionStep f k l = _
  rw [B.characterAction_smul]
  apply D.smul_expansionStep_of_intertwine (i := e * i) (j := j)
  intro w
  rw [MulAction.apply_ordered_smul hX hY, zpow_mul]

section

variable {s : ℤ}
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
  obtain ⟨hX, hY⟩ := (Operators.mem_intertwiners_ofRescale_iff D.semilinear hp B f).mp hf
  obtain ⟨hX', hY'⟩ := (Operators.mem_intertwiners_ofRescale_iff D'.semilinear hp B' f').mp hf'
  have hL : (B.characterAction (x, y) : W → W) '' (D.expansionStep f n l : Set W) =
      (D.expansionStep f k l : Set W) := by
    rw [← he, ← D.map_character_expansionStep hX hY n l x y, ← B.characterAction_toLinearMap]
    rfl
  have hL' : (B'.characterAction (x, y) : W' → W') '' (D'.expansionStep f' n l : Set W') =
      (D'.expansionStep f' k l : Set W') := by
    rw [← he, ← D'.map_character_expansionStep hX' hY' n l x y, ← B'.characterAction_toLinearMap]
    rfl
  have hc (w : W) : B'.characterAction (x, y) (u w) = u (B.characterAction (x, y) w) := by
    rw [Operators.characterAction_apply, Operators.characterAction_apply]
    exact ((B.mem_intertwiners_iff_semiconj_lift B' u).mp hu _ w).symm
  rw [← hL, ← hL']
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

end QPainleve.ToricQConnection.CyclicEndFlag
