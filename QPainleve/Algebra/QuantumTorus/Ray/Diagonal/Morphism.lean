/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import QPainleve.Algebra.Module.Filtration.Simultaneous.Detection
import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Detecting maps of equivariant filtrations in a half-space

A torus intertwiner respects a simultaneous cut precisely when it
respects the corresponding single-row bounds at every translate.
Only the source needs exhaustive rows and finite grades. The cuts
in the source and target can be different.
-/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M M' : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'}
    {g : M →ₗ[R] M'} (hg : ∀ z, Semiconj g (a z) (b z))

include hg

variable {ι : Type*} {v : ι → N} {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R M'}

/-- The half-space test is independent of the number and ranks of
the target grades. Distinctness and primitivity are needed only on
the selected rays. -/
theorem mapsTo_halfSpace_iff (x : Dual ℤ N) [Finite {i // 0 < x (v i)}]
    (hinj : Set.InjOn v {i | 0 < x (v i)})
    (hu : ∀ i, 0 < x (v i) → IsPrimitive (v i))
    (he : ∀ i, 0 < x (v i) → IsRayEquivariant a (v i) (P i))
    (he' : ∀ i, 0 < x (v i) → IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, 0 < x (v i) → Antitone (P i)) (ha' : ∀ i, 0 < x (v i) → Antitone (Q i))
    (hex : ∀ i, 0 < x (v i) → ⨆ n, P i n = ⊤)
    (hf : ∀ i, 0 < x (v i) → Module.Finite R ((P i 0).Subquotient (P i 1)))
    (c d : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
      {z | ∀ i, 0 < x (v i) → z ∈ Q i (d i)} ↔
      ∀ i, 0 < x (v i) → ∀ n : ℤ, Set.MapsTo g (P i (c i + n)) (Q i (d i + n)) := by
  classical
  constructor
  · intro H i hi n
    apply ((he i hi).mapsTo_add_iff (he' i hi) hg (hu i hi) _ _ n).mpr
    let I := {j // 0 < x (v j)}
    let := Fintype.ofFinite I
    let w : I → N := fun j ↦ v j
    let F (j : I) := P j.val
    let G (k : ℤ) := (Q i k).comap g
    have hu' (j : I) := isPrimitive_def.mp (hu j j.property)
    have ht (m : Dual ℤ N) := exists_ray_shift (v := w) (F := F)
      (fun j ↦ he j j.property) m
    have hfin (j : I) (k : ℤ) : Module.Finite R ((F j k).Subquotient (F j (k + 1))) := by
      have := hf j j.property
      exact finite_grade_of_lattice_shifts (fun m ↦ (ht m).imp fun _ h ↦ h.1 j) (hu' j) k
    have heG : ⨆ k, G k = ⊤ := by
      have cover := iSup_intersectionStep_add_nsmul (F := F)
        (b := fun j ↦ -x (w j)) (fun j ↦ ha j j.property)
        (fun j ↦ neg_neg_iff_pos.mpr j.property) (fun j ↦ c j)
      rw [show (⨅ j, ⨆ k, F j k) = ⊤ from iInf_eq_top.mpr fun j ↦ hex j j.property] at cover
      refine top_le_iff.mp (cover.ge.trans (iSup_le fun k ↦ ?_))
      let m := k • x
      refine le_iSup_of_le (d i - m (v i)) fun z hz ↦ ?_
      change g z ∈ Q i _
      rw [← (he' i hi).smul_mem_iff m _ _, sub_add_cancel]
      change b _ (g z) ∈ _
      rw [← hg _ z]
      apply H _ i hi
      intro j hj
      have hmem := (mem_intersectionStep F).mp hz ⟨j, hj⟩
      simpa only [Pi.add_apply, Pi.smul_apply, smul_neg, w, F, m, LinearMap.smul_apply,
        neg_add_cancel_right, Module.End.smul_def] using ((he j hj).smul_mem_iff m _ z).mpr hmem
    have hmono : Antitone G := fun _ _ h ↦ comap_mono (ha' i hi h)
    change F ⟨i, hi⟩ (c i) ≤ G (d i)
    refine (iInf_le_iff_le_of_halfSpace (P := F) (v := w) Finset.univ
      (Finset.mem_univ (⟨i, hi⟩ : I))
      (fun _ _ _ _ e ↦ Subtype.ext (hinj (Subtype.property _) (Subtype.property _) e))
      (fun j _ ↦ hu' j) x (fun j _ ↦ j.property)
      (fun j _ ↦ ha j j.property) (fun j _ _ ↦ hex j j.property) hmono heG
      (fun j ↦ c j) (d i) (fun j _ _ k _ ↦ hfin j k) ?_).mp ?_
    · intro m
      refine ⟨a (of (ofAdd m)), fun j _ ↦ (isRayEquivariant_def _ _ _).mp (he j j.property) m,
        fun k ↦ map_le_iff_le_comap.mpr ?_⟩
      intro z hz
      change g (a _ z) ∈ Q i _
      rw [hg _ z]
      exact ((he' i hi).smul_mem_iff m k _).mpr hz
    · intro z hz
      exact H (fun j hj ↦ ((mem_iInf _).mp ((mem_iInf _).mp hz ⟨j, hj⟩) (Finset.mem_univ _))) i hi
  · intro H z hz i hi
    have h := H i hi 0
    rw [add_zero, add_zero] at h
    exact h (hz i hi)

/-- For a transverse character, the two simultaneous half-space tests
together detect all step inclusions with prescribed offsets. -/
theorem mapsTo_halfSpaces_iff [Finite ι] {x : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (he' : ∀ i, IsRayEquivariant b (v i) (Q i))
    (ha : ∀ i, Antitone (P i)) (ha' : ∀ i, Antitone (Q i))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (c c' : ι → ℤ) :
    Set.MapsTo g {z | ∀ i, 0 < x (v i) → z ∈ P i (c i)}
        {z | ∀ i, 0 < x (v i) → z ∈ Q i (c' i)} ∧
      Set.MapsTo g {z | ∀ i, x (v i) < 0 → z ∈ P i (c i)}
        {z | ∀ i, x (v i) < 0 → z ∈ Q i (c' i)} ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  have aux (l : Dual ℤ N) := mapsTo_halfSpace_iff hg l hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ he i) (fun i _ ↦ he' i)
    (fun i _ ↦ ha i) (fun i _ ↦ ha' i) (fun i _ ↦ hex i)
    (fun i _ ↦ hf i) c c'
  have hn := aux (-x)
  simp only [LinearMap.neg_apply, neg_pos] at hn
  rw [aux x, hn]
  exact ⟨fun h i ↦ (hb i).lt_or_gt.elim (h.2 i) (h.1 i),
    fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩⟩

end QPainleve.IntegralTorus
