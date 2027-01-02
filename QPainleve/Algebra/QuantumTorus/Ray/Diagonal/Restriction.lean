/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.QuantumTorus.Intertwiner.Diagonal
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.Algebra.Module.Filtration.Diagonal.Translates
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import QPainleve.Order.Int

/-!
# Detecting filtered torus intertwiners on one intersection

The shifting character need not be primitive for detection. For extension
we take a pair of torus coordinates and require one extra margin so that
the coordinate relation can also be tested inside the chosen intersection.
-/

public section

open scoped Pointwise
open Module Submodule Function LinearMap.GeneralLinearGroup
open Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι L : Type*} [Finite ι] [AddCommGroup L] [Free ℤ L] {o : Orientation ℤ L (Fin 2)}
    {h : finrank ℤ L = 2} {R M N : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R N}
    {v : ι → L} {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    {c d : ι → ℤ} (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (ht : ∀ i, IsRayEquivariant a (v i) (P i)) (hs : Surjective (filtrationDiagonal P d))

include ha he ht hs

/-- A single cut detects preservation of every row with arbitrary offsets.
The target can have nonexhaustive rows and arbitrary graded pieces, and the
source grades need not be finitely generated. -/
theorem mapsTo_intersectionStep_iff_of_surjective
    (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (ha' : ∀ i, Antitone (Q i)) (ht' : ∀ i, IsRayEquivariant b (v i) (Q i))
    {x : Dual ℤ L} (hb : ∀ i, x (v i) ≠ 0) (hd : c ⊔ (c + x ∘ v) ≤ d)
    {g : M →ₗ[R] N} (hg : ∀ z, Semiconj g (a z) (b z)) (c' : ι → ℤ) :
    Set.MapsTo g (intersectionStep P c) (intersectionStep Q c') ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  classical
  constructor
  · intro H
    let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd x)).unit
    let T := generalLinearEquiv R M (Units.map a.toMonoidHom u)
    let G := generalLinearEquiv R N (Units.map b.toMonoidHom u)
    have hT : ∀ i n, (P i n).map T.toLinearMap = P i (n + x (v i)) :=
      fun i ↦ (isRayEquivariant_def _ _ _).mp (ht i) x
    have hG : ∀ i n, (Q i n).map G.toLinearMap = Q i (n + x (v i)) :=
      fun i ↦ (isRayEquivariant_def _ _ _).mp (ht' i) x
    obtain ⟨Hpos, Hneg⟩ := mapsTo_halfSpaces_of_mapsTo_intersectionStep
      ha hT hb hd hs he ha' hG (show Semiconj g T G from hg _) H
    have half (y : Dual ℤ L)
        (Hy : Set.MapsTo g {z | ∀ j, 0 < y (v j) → z ∈ P j (c j)}
          {z | ∀ j, 0 < y (v j) → z ∈ Q j (c' j)})
        (i : ι) (hi : 0 < y (v i)) (n : ℤ) :
        Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
      apply ((ht i).mapsTo_add_iff (ht' i) hg (hu i) _ _ n).mpr
      intro z hz
      let I := {j // 0 < y (v j)}
      let β : Dual ℤ L := o.intersectionForm (v i)
      have hβi : β (v i) = 0 := o.intersectionForm_self (v i)
      have hβne : ∀ j : I, j.val ≠ i → β (v j.val) ≠ 0 := by
        intro j hji h0
        obtain ⟨s, hs₁⟩ := o.exists_intersectionForm_eq_one h (hu i)
        have hcram := o.intersectionForm_smul_eq_sub s (v i) (v j.val)
        have hswap : o.intersectionForm (v j.val) (v i) = 0 := by
          rw [o.intersectionForm_swap, h0, neg_zero]
        rw [hs₁, one_smul, hswap, zero_smul, zero_sub] at hcram
        obtain ⟨φ, hφ⟩ := isPrimitive_def.mp (hu j.val)
        have hunit : -o.intersectionForm (v j.val) s * φ (v i) = 1 := by
          calc -o.intersectionForm (v j.val) s * φ (v i)
              = φ (-(o.intersectionForm (v j.val) s • v i)) := by simp
            _ = φ (v j.val) := by rw [← hcram]
            _ = 1 := hφ
        have hpm : -o.intersectionForm (v j.val) s = 1 ∨
            -o.intersectionForm (v j.val) s = -1 :=
          (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit).imp And.left And.left
        rcases hpm with h1 | hm1
        · have hvij : v j.val = v i := by rw [hcram, ← neg_smul, h1, one_smul]
          exact hji (hv hvij)
        · have hvij : v j.val = -(v i) := by rw [hcram, ← neg_smul, hm1, neg_one_smul]
          have hjpos := j.property
          rw [hvij, map_neg] at hjpos
          omega
      obtain ⟨l, hl⟩ := exists_mem_intersectionStep_of_iSup_eq_top
        (P := fun j : I ↦ P j.val) (fun j ↦ ha j.val) (fun j ↦ he j.val) z
      let babs : I → ℕ := fun j ↦ (β (v j.val)).natAbs
      obtain ⟨k, hk⟩ := Int.exists_forall_sub_mul_le (l := fun j : I ↦ c j.val)
        (c := fun j : I ↦ if j.val = i then c i else l j) (b := babs) (fun j h0 ↦ by
          by_cases hji : j.val = i
          · simp [hji]
          · exact ((Int.natAbs_eq_zero.not.mpr (hβne j hji)) h0).elim)
      let r : I → ℤ := fun j ↦
        if j.val = i then c i
        else max (l j) (max (c j.val - (k : ℤ) * β (v j.val))
          (c j.val + (k : ℤ) * β (v j.val)))
      have hsurj := surjective_pi_mkQ_of_positive_character hs (e := fun j : I ↦ j.val)
        Subtype.val_injective (w := fun j : I ↦ v j.val) (fun j ↦ ht j.val)
        (fun j ↦ ha j.val) y (fun j ↦ j.property) r
      rw [surjective_pi_mkQ_iff_exists_sub_mem] at hsurj
      obtain ⟨w, hw⟩ := hsurj (fun j : I ↦ if 0 < β (v j.val) then z else 0)
      have hstep (s : ℤ) (v₀ : M)
          (hv₀ : ∀ j : I, v₀ ∈ P j.val (c j.val - s * β (v j.val))) :
          g v₀ ∈ Q i (c' i) := by
        let m := s • β
        have hmvi : m (v i) = 0 := by simp [m, hβi]
        have hmem : a (of (ofAdd m)) v₀ ∈ {u | ∀ j, 0 < y (v j) → u ∈ P j (c j)} := by
          intro j hj
          have h1 := ((ht j).smul_mem_iff m (c j - s * β (v j)) v₀).mpr (hv₀ ⟨j, hj⟩)
          simpa only [m, LinearMap.smul_apply, smul_eq_mul, sub_add_cancel,
            Module.End.smul_def] using h1
        have hgmem := Hy hmem i hi
        rw [hg _ v₀] at hgmem
        have h2 := ((ht' i).smul_mem_iff m (c' i) (g v₀)).mp (by simpa [hmvi] using hgmem)
        exact h2
      have hgw : g w ∈ Q i (c' i) := by
        refine hstep k w fun j ↦ ?_
        by_cases hji : j.val = i
        · subst hji
          have hjw := hw j
          simp only [hβi, lt_irrefl, ↓reduceIte, zero_sub, neg_mem_iff, r] at hjw
          simpa only [hβi, mul_zero, sub_zero] using hjw
        · by_cases hpos : 0 < β (v j.val)
          · have hzj : z ∈ P j.val (l j) := (mem_intersectionStep _).mp hl j
            have hjw := hw j
            simp only [hpos, ↓reduceIte] at hjw
            have hrl : l j ≤ r j := by simp only [r, hji, ↓reduceIte]; exact le_max_left _ _
            have hzw : z - w ∈ P j.val (l j) := ha j.val hrl hjw
            have hwlj : w ∈ P j.val (l j) := by
              simpa using (P j.val (l j)).sub_mem hzj hzw
            have hle : c j.val - (k : ℤ) * β (v j.val) ≤ l j := by
              have hkj := hk k le_rfl j
              simp only [hji, ↓reduceIte, babs, Int.natCast_natAbs, abs_of_pos hpos] at hkj
              exact hkj
            exact ha j.val hle hwlj
          · have hjw := hw j
            simp only [hpos, ↓reduceIte, zero_sub, neg_mem_iff] at hjw
            have hrc : c j.val - (k : ℤ) * β (v j.val) ≤ r j := by
              simp only [r, hji, ↓reduceIte]
              exact (le_max_left _ _).trans (le_max_right _ _)
            exact ha j.val hrc hjw
      have hgzw : g (z - w) ∈ Q i (c' i) := by
        refine hstep (-(k : ℤ)) (z - w) fun j ↦ ?_
        by_cases hji : j.val = i
        · subst hji
          have hjw := hw j
          simp only [hβi, lt_irrefl, ↓reduceIte, zero_sub, neg_mem_iff, r] at hjw
          simpa only [hβi, mul_zero, sub_zero] using (P j.val (c j.val)).sub_mem hz hjw
        · by_cases hpos : 0 < β (v j.val)
          · have hjw := hw j
            simp only [hpos, ↓reduceIte] at hjw
            have hrc : c j.val - (-(k : ℤ)) * β (v j.val) ≤ r j := by
              simp only [r, hji, ↓reduceIte, neg_mul, sub_neg_eq_add]
              exact (le_max_right _ _).trans (le_max_right _ _)
            exact ha j.val hrc hjw
          · have hneg : β (v j.val) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hβne j hji)
            have hzj : z ∈ P j.val (l j) := (mem_intersectionStep _).mp hl j
            have hjw := hw j
            simp only [hpos, ↓reduceIte, zero_sub, neg_mem_iff] at hjw
            have hrl : l j ≤ r j := by simp only [r, hji, ↓reduceIte]; exact le_max_left _ _
            have hzwlj : z - w ∈ P j.val (l j) := (P j.val (l j)).sub_mem hzj (ha j.val hrl hjw)
            have hle : c j.val - (-(k : ℤ)) * β (v j.val) ≤ l j := by
              have hkj := hk k le_rfl j
              simp only [hji, ↓reduceIte, babs, Int.natCast_natAbs, abs_of_neg hneg] at hkj
              linarith
            exact ha j.val hle hzwlj
      have hsum : g z = g (z - w) + g w := by rw [map_sub, sub_add_cancel]
      rw [hsum]
      exact (Q i (c' i)).add_mem hgzw hgw
    intro i n
    rcases (hb i).lt_or_gt with hlt | hgt
    · exact half (-x) (by simpa only [LinearMap.neg_apply, neg_pos] using Hneg) i
        (by simpa using hlt) n
    · exact half x Hpos i hgt n
  · intro H z hz
    refine (mem_intersectionStep _).mpr fun i ↦ ?_
    have h := H i 0
    rw [add_zero, add_zero] at h
    exact h (intersectionStep_le P i hz)

variable {w : L} {m : Dual ℤ L} (hm : m w = 1)

local notation "p" => rayOperatorEquiv o h q hm a
local notation "β" => o.intersectionForm w
local notation "U" => intersectionStep P c

/-- Extension in a pair of coordinates. The two overlaps are tested
inside the given cut, without choosing any splitting of the rows. -/
theorem existsUnique_intertwiner_of_intersectionStep_iff
    (b : OrientedTorus o h q →ₐ[R] Module.End R N)
    (hb : ∀ i, β (v i) ≠ 0)
    {e : ι → ℤ} (hc : c ≤ e) (hx : c ≤ e + m ∘ v) (hd : e ⊔ (e + β ∘ v) ≤ d)
    (f : U →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ ∀ z, Semiconj g (a z) (b z)) ↔
      (∀ x y : U, (p).X • x.val = y.val → f y = (rayOperatorEquiv o h q hm b).X • f x) ∧
        ∀ x y : U, (p).F • x.val = y.val → f y = (rayOperatorEquiv o h q hm b).F • f x := by
  have hX : (intersectionStep P e).map (p).X.val ≤ U := by
    have hT : ∀ i n, (P i n).map (toLinearEquiv (p).X).toLinearMap = P i (n + m (v i)) :=
      fun i ↦ (ht i).X_smul a hm
    exact (map_intersectionStep hT e).le.trans (antitone_intersectionStep P ha hx)
  have H := (p).existsUnique_semiconj_lift_of_surjective_filtrationDiagonal_iff
    (rayOperatorEquiv o h q hm b) ha he (fun i ↦ (ht i).F_smul a hm) hb hs hc hd hX f
  simp_rw [Operators.semiconj_lift_iff, semiconj_rayOperatorEquiv_iff] at H
  exact H

end QPainleve.IntegralTorus
