/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Algebra.Module.Filtration.Intersection.Basic
import QPainleve.Algebra.Module.Filtration.Simultaneous.Lattice
import QPainleve.LinearAlgebra.Orientation.Primitive
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import QPainleve.Order.Int

/-!
# Detecting maps of equivariant filtrations in a half-space

A torus intertwiner respects a simultaneous cut precisely when it
respects the corresponding single-row bounds at every translate.
Only the source needs exhaustive rows and simultaneous lifting (or
finite initial grades). The cuts in the source and target can be different.
-/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M M' : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] [AddCommMonoid M'] [Module R M']
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'}
    {g : M →ₗ[R] M'} (hg : ∀ z, Semiconj g (a z) (b z))

include hg

variable {ι : Type*} {v : ι → N} {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R M'}

/-- Simultaneous lifting on the selected rays of an open half-space suffices
for the half-space test to detect every row inclusion. Neither finiteness of
source grades nor monotonicity of the target rows is needed. -/
theorem mapsTo_halfSpace_iff_of_surjective_pi_mkQ (x : Dual ℤ N) [Finite {i // 0 < x (v i)}]
    (hinj : Set.InjOn v {i | 0 < x (v i)})
    (hu : ∀ i, 0 < x (v i) → IsPrimitive (v i))
    (he : ∀ i, 0 < x (v i) → IsRayEquivariant a (v i) (P i))
    (he' : ∀ i, 0 < x (v i) → IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, 0 < x (v i) → Antitone (P i))
    (hex : ∀ i, 0 < x (v i) → ⨆ n, P i n = ⊤)
    (hs : ∀ r : {i // 0 < x (v i)} → ℤ,
      Surjective (LinearMap.pi fun j ↦ (P j.val (r j)).mkQ))
    (c d : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
      {z | ∀ i, 0 < x (v i) → z ∈ Q i (d i)} ↔
      ∀ i, 0 < x (v i) → ∀ n : ℤ, Set.MapsTo g (P i (c i + n)) (Q i (d i + n)) := by
  classical
  constructor
  · intro H i hi n
    apply ((he i hi).mapsTo_add_iff (he' i hi) hg (hu i hi) _ _ n).mpr
    intro z hz
    let I := {j // 0 < x (v j)}
    let β : Dual ℤ N := o.intersectionForm (v i)
    have hβi : β (v i) = 0 := o.intersectionForm_self (v i)
    have hβne : ∀ j : I, j.val ≠ i → β (v j.val) ≠ 0 := by
      intro j hji h0
      rcases o.eq_or_eq_neg_of_intersectionForm_eq_zero h (hu i hi) (hu j.val j.property) h0 with
        hvij | hvij
      · exact hji (hinj j.property hi hvij.symm)
      · have hjpos := j.property
        rw [hvij, map_neg] at hi
        omega
    obtain ⟨l, hl⟩ := exists_mem_intersectionStep_of_iSup_eq_top
      (P := fun j : I ↦ P j.val) (fun j ↦ ha j.val j.property) (fun j ↦ hex j.val j.property) z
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
    have hsurj := hs r
    rw [surjective_pi_mkQ_iff_exists_sub_mem] at hsurj
    obtain ⟨w, hw⟩ := hsurj (fun j : I ↦ if 0 < β (v j.val) then z else 0)
    have hstep (s : ℤ) (v₀ : M)
        (hv₀ : ∀ j : I, v₀ ∈ P j.val (c j.val - s * β (v j.val))) :
        g v₀ ∈ Q i (d i) := by
      let m := s • β
      have hmvi : m (v i) = 0 := by simp [m, hβi]
      have hmem : a (of (ofAdd m)) v₀ ∈ {u | ∀ j, 0 < x (v j) → u ∈ P j (c j)} := by
        intro j hj
        have h1 := ((he j hj).smul_mem_iff m (c j - s * β (v j)) v₀).mpr (hv₀ ⟨j, hj⟩)
        simpa only [m, LinearMap.smul_apply, smul_eq_mul, sub_add_cancel,
          Module.End.smul_def] using h1
      have hgmem := H hmem i hi
      rw [hg _ v₀] at hgmem
      exact ((he' i hi).smul_mem_iff m (d i) (g v₀)).mp (by simpa [hmvi] using hgmem)
    have hgw : g w ∈ Q i (d i) := by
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
          have hzw : z - w ∈ P j.val (l j) := ha j.val j.property hrl hjw
          have hwlj : w ∈ P j.val (l j) := by
            simpa using (P j.val (l j)).sub_mem hzj hzw
          have hle : c j.val - (k : ℤ) * β (v j.val) ≤ l j := by
            have hkj := hk k le_rfl j
            simp only [hji, ↓reduceIte, babs, Int.natCast_natAbs, abs_of_pos hpos] at hkj
            exact hkj
          exact ha j.val j.property hle hwlj
        · have hjw := hw j
          simp only [hpos, ↓reduceIte, zero_sub, neg_mem_iff] at hjw
          have hrc : c j.val - (k : ℤ) * β (v j.val) ≤ r j := by
            simp only [r, hji, ↓reduceIte]
            exact (le_max_left _ _).trans (le_max_right _ _)
          exact ha j.val j.property hrc hjw
    have hgzw : g (z - w) ∈ Q i (d i) := by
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
          exact ha j.val j.property hrc hjw
        · have hneg : β (v j.val) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hβne j hji)
          have hzj : z ∈ P j.val (l j) := (mem_intersectionStep _).mp hl j
          have hjw := hw j
          simp only [hpos, ↓reduceIte, zero_sub, neg_mem_iff] at hjw
          have hrl : l j ≤ r j := by simp only [r, hji, ↓reduceIte]; exact le_max_left _ _
          have hzwlj : z - w ∈ P j.val (l j) :=
            (P j.val (l j)).sub_mem hzj (ha j.val j.property hrl hjw)
          have hle : c j.val - (-(k : ℤ)) * β (v j.val) ≤ l j := by
            have hkj := hk k le_rfl j
            simp only [hji, ↓reduceIte, babs, Int.natCast_natAbs, abs_of_neg hneg] at hkj
            linarith
          exact ha j.val j.property hle hzwlj
    have hsum : g z = g (z - w) + g w := by rw [← map_add, sub_add_cancel]
    rw [hsum]
    exact (Q i (d i)).add_mem hgzw hgw
  · intro H z hz i hi
    have h := H i hi 0
    rw [add_zero, add_zero] at h
    exact h (hz i hi)

/-- Simultaneous lifting on both open half-spaces of a transverse character
suffices to detect all step inclusions with prescribed offsets. -/
theorem mapsTo_halfSpaces_iff_of_surjective_pi_mkQ [Finite ι] {x : Dual ℤ N}
    (hb : ∀ i, x (v i) ≠ 0) (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (he' : ∀ i, IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hpos : ∀ r : {i // 0 < x (v i)} → ℤ,
      Surjective (LinearMap.pi fun j ↦ (P j.val (r j)).mkQ))
    (hneg : ∀ r : {i // x (v i) < 0} → ℤ,
      Surjective (LinearMap.pi fun j ↦ (P j.val (r j)).mkQ))
    (c c' : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
        {z | ∀ i, 0 < x (v i) → z ∈ Q i (c' i)} ∧
      Set.MapsTo g {z | ∀ i, x (v i) < 0 → z ∈ P i (c i)}
        {z | ∀ i, x (v i) < 0 → z ∈ Q i (c' i)} ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  have hpos' := mapsTo_halfSpace_iff_of_surjective_pi_mkQ hg x hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ he i) (fun i _ ↦ he' i)
    (fun i _ ↦ ha i) (fun i _ ↦ hex i) hpos c c'
  have hneg' := mapsTo_halfSpace_iff_of_surjective_pi_mkQ hg (-x) hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ he i) (fun i _ ↦ he' i)
    (fun i _ ↦ ha i) (fun i _ ↦ hex i) (fun r y ↦ by
      obtain ⟨m, hm⟩ := hneg
        (fun j ↦ r ⟨j.val, by simpa only [LinearMap.neg_apply, neg_pos] using j.property⟩)
        (fun j ↦ y ⟨j.val, by simpa only [LinearMap.neg_apply, neg_pos] using j.property⟩)
      exact ⟨m, funext fun j ↦
        congrFun hm ⟨j.val, by simpa only [LinearMap.neg_apply, neg_pos] using j.property⟩⟩) c c'
  simp only [LinearMap.neg_apply, neg_pos] at hneg'
  rw [hpos', hneg']
  exact ⟨fun h i ↦ (hb i).lt_or_gt.elim (h.2 i) (h.1 i),
    fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩⟩

omit hg in
private theorem surjective_pi_mkQ_of_finite_grades {κ : Type*} [Finite κ]
    {e : κ → ι} (hinj : Injective (v ∘ e))
    (hu : ∀ j, IsPrimitive (v (e j)))
    (he : ∀ j, IsRayEquivariant a (v (e j)) (P (e j)))
    (ha : ∀ j, Antitone (P (e j))) (hex : ∀ j, ⨆ n, P (e j) n = ⊤)
    (hf : ∀ j, Module.Finite R ((P (e j) 0).Subquotient (P (e j) 1)))
    (x : Dual ℤ N) (hx : ∀ j, 0 < x (v (e j))) (r : κ → ℤ) :
    Surjective (LinearMap.pi fun j ↦ (P (e j) (r j)).mkQ) := by
  classical
  let := Fintype.ofFinite κ
  refine (surjective_pi_mkQ_iff_exists_sub_mem _).mpr fun z ↦ ?_
  obtain ⟨y, hy⟩ := exists_simultaneous_approximation_of_halfSpace
    (F := fun j : κ ↦ P (e j)) (v := fun j : κ ↦ v (e j)) Finset.univ
    (fun m ↦ (exists_ray_shift (v := fun j : κ ↦ v (e j)) (F := fun j : κ ↦ P (e j))
      he m).imp fun _ h j _ ↦ h.1 j)
    (fun j _ ↦ ha j) (fun j _ ↦ hex j) (fun j _ ↦ hf j)
    hinj.injOn (fun j _ ↦ isPrimitive_def.mp (hu j)) (x := x) (fun j _ ↦ hx j) r z
  exact ⟨y, fun j ↦ hy j (Finset.mem_univ _)⟩

/-- The half-space test is independent of the number, monotonicity, and ranks
of the target grades. Distinctness and primitivity are needed only on the
selected rays. -/
theorem mapsTo_halfSpace_iff (x : Dual ℤ N) [Finite {i // 0 < x (v i)}]
    (hinj : Set.InjOn v {i | 0 < x (v i)})
    (hu : ∀ i, 0 < x (v i) → IsPrimitive (v i))
    (he : ∀ i, 0 < x (v i) → IsRayEquivariant a (v i) (P i))
    (he' : ∀ i, 0 < x (v i) → IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, 0 < x (v i) → Antitone (P i))
    (hex : ∀ i, 0 < x (v i) → ⨆ n, P i n = ⊤)
    (hf : ∀ i, 0 < x (v i) → Module.Finite R ((P i 0).Subquotient (P i 1)))
    (c d : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
      {z | ∀ i, 0 < x (v i) → z ∈ Q i (d i)} ↔
      ∀ i, 0 < x (v i) → ∀ n : ℤ, Set.MapsTo g (P i (c i + n)) (Q i (d i + n)) :=
  mapsTo_halfSpace_iff_of_surjective_pi_mkQ hg x hinj hu he he' ha hex
    (surjective_pi_mkQ_of_finite_grades (e := Subtype.val)
      (fun _ _ e ↦ Subtype.ext (hinj (Subtype.property _) (Subtype.property _) e))
      (fun j ↦ hu j.val j.property) (fun j ↦ he j.val j.property)
      (fun j ↦ ha j.val j.property) (fun j ↦ hex j.val j.property)
      (fun j ↦ hf j.val j.property) x fun j ↦ j.property) c d

/-- For a transverse character, the two simultaneous half-space tests
together detect all step inclusions with prescribed offsets. -/
theorem mapsTo_halfSpaces_iff [Finite ι] {x : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (he' : ∀ i, IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, Antitone (P i))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (c c' : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
        {z | ∀ i, 0 < x (v i) → z ∈ Q i (c' i)} ∧
      Set.MapsTo g {z | ∀ i, x (v i) < 0 → z ∈ P i (c i)}
        {z | ∀ i, x (v i) < 0 → z ∈ Q i (c' i)} ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) :=
  mapsTo_halfSpaces_iff_of_surjective_pi_mkQ hg hb hv hu he he' ha hex
    (surjective_pi_mkQ_of_finite_grades (e := Subtype.val) (hv.comp Subtype.val_injective)
      (fun j ↦ hu j.val) (fun j ↦ he j.val) (fun j ↦ ha j.val) (fun j ↦ hex j.val)
      (fun j ↦ hf j.val) x fun j ↦ j.property)
    (surjective_pi_mkQ_of_finite_grades (e := Subtype.val) (hv.comp Subtype.val_injective)
      (fun j ↦ hu j.val) (fun j ↦ he j.val) (fun j ↦ ha j.val) (fun j ↦ hex j.val)
      (fun j ↦ hf j.val) (-x) fun j ↦ by
        simpa only [LinearMap.neg_apply, neg_pos] using j.property) c c'

end QPainleve.IntegralTorus
