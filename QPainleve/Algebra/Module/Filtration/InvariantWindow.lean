/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Coefficient
public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.LinearAlgebra.End.CoefficientSeparation
import Mathlib.Data.Int.Interval

/-!
# Recovering intermediate invariant lattices from finite coefficients

For a family of filtrations consider a submodule between two simultaneous
bounds. If all visible grades have separated scalars then every invariant
submodule in this interval is cut out by independent submodules of the grades.
The scalars are required to be separated only where a coefficient is tested.
-/

public noncomputable section

open Submodule LinearMap

namespace Module.End

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {D : Module.End R M} {c : ι → ℤ → R}
    {l r : ι → ℤ} (ha : ∀ i, Antitone (F i)) (hx : ∀ i, ⨆ n, F i n = ⊤)
    (hd : ∀ i, ∀ n < r i, ∀ x ∈ F i n, D x - c i n • x ∈ F i (n + 1))
    (hs : ∀ i, ∀ n ∈ Set.Ico (l i) (r i), ∀ k < n, IsUnit (c i n - c i k))

/-- The coefficient of a vector at a chosen label and degree of a finite window.
Other labels put no bounds on the vector. -/
def windowCoeff (p : Σ i, Set.Ico (l i) (r i)) :
    M →ₗ[R] (F p.1 p.2).Subquotient (F p.1 (p.2 + 1)) :=
  filtrationCoeff (ha p.1) (hx p.1)
    (fun k hk ↦ hd p.1 k (hk.trans_lt p.2.property.2)) (hs p.1 p.2 p.2.property)

theorem windowCoeff_def (p : Σ i, Set.Ico (l i) (r i)) :
    windowCoeff ha hx hd hs p = filtrationCoeff (ha p.1) (hx p.1)
      (fun k hk ↦ hd p.1 k (hk.trans_lt p.2.property.2)) (hs p.1 p.2 p.2.property) := by rfl

@[simp] theorem windowCoeff_apply_end (p : Σ i, Set.Ico (l i) (r i)) (x : M) :
    windowCoeff ha hx hd hs p (D x) = c p.1 p.2 • windowCoeff ha hx hd hs p x := by
  rw [windowCoeff_def, filtrationCoeff_apply_end]

@[simp] theorem windowCoeff_apply_coe (p : Σ i, Set.Ico (l i) (r i)) (x : F p.1 p.2) :
    windowCoeff ha hx hd hs p x.val = Submodule.Quotient.mk x := by
  rw [windowCoeff_def, filtrationCoeff_apply_coe]

/-- Vanishing of every visible coefficient cuts out the tighter simultaneous bounds
inside the looser ones. -/
theorem mem_intersectionStep_iff_forall_windowCoeff_eq_zero {x : M}
    (h : x ∈ intersectionStep F l) :
    x ∈ intersectionStep F r ↔ ∀ p, windowCoeff ha hx hd hs p x = 0 := by
  rw [mem_intersectionStep, Sigma.forall]
  refine forall_congr' fun i ↦ ?_
  rw [mem_iff_forall_filtrationCoeff_eq_zero (ha i) (hx i) (hd i) (hs i)
    (intersectionStep_le F i h)]
  exact ⟨fun h j ↦ h j j.property, fun h j h' ↦ h ⟨j, h'⟩⟩

variable [Finite (Σ i, Set.Ico (l i) (r i))] {P : Submodule R M}
    (hD : ∀ x ∈ P, D x ∈ P)
    (hsep : ∀ p q : Σ i, Set.Ico (l i) (r i), q ≠ p → IsUnit (c p.1 p.2 - c q.1 q.2))

include hD hsep

/-- All the individually attainable coefficients of an invariant submodule can
be attained simultaneously. No spectral assumption is made between distinct
labels at degrees outside the selected window. -/
theorem map_pi_windowCoeff :
    P.map (LinearMap.pi (windowCoeff ha hx hd hs)) =
      Submodule.pi Set.univ (fun p ↦ P.map (windowCoeff ha hx hd hs p)) := by
  exact map_pi_eq_pi_of_separated (D := fun _ : Unit ↦ D)
    (c := fun _ p ↦ c p.1 p.2) (fun _ ↦ hD)
    (fun _ p x _ ↦ windowCoeff_apply_end ha hx hd hs p x) (fun p q h ↦ ⟨(), hsep p q h⟩)

/-- An invariant lattice between the two simultaneous bounds is recovered from
the individual coefficient images. This permits testing lattice membership
without any compatibility conditions between the chosen lifts. -/
theorem mem_iff_forall_windowCoeff_mem_map
    (hl : P ≤ intersectionStep F l) (hr : intersectionStep F r ≤ P) (x : M) :
    x ∈ P ↔ x ∈ intersectionStep F l ∧
      ∀ p, windowCoeff ha hx hd hs p x ∈ P.map (windowCoeff ha hx hd hs p) := by
  refine mem_iff_forall_mem_map_of_separated (D := fun _ : Unit ↦ D)
    (c := fun _ p ↦ c p.1 p.2) (fun _ ↦ hD)
    (fun _ p x _ ↦ windowCoeff_apply_end ha hx hd hs p x) (fun p q h ↦ ⟨(), hsep p q h⟩) hl ?_ x
  rintro y ⟨hy, hy'⟩
  exact hr ((mem_intersectionStep_iff_forall_windowCoeff_eq_zero ha hx hd hs hy').mpr
    fun p ↦ LinearMap.mem_ker.mp ((mem_iInf _).mp hy p))

omit hD
variable (hl : l ≤ r) (hst : ∀ x ∈ intersectionStep F l, D x ∈ intersectionStep F l)

include hl hst

/-- Classify the invariant intermediate lattices by arbitrary submodules of
the individual coefficient images of the lower step. This also applies when
some grades have only a proper image or the base ring has nilpotents. -/
def invariantWindowOrderIso :
    {P : Submodule R M // P ≤ intersectionStep F l ∧ intersectionStep F r ≤ P ∧
      ∀ x ∈ P, D x ∈ P} ≃o
    ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p)) := by
  let e : {P : Submodule R M // P ≤ intersectionStep F l ∧ intersectionStep F r ≤ P ∧
      ∀ x ∈ P, D x ∈ P} ≃
      ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p)) := {
    toFun P p := ⟨P.val.map (windowCoeff ha hx hd hs p), Submodule.map_mono P.property.1⟩
    invFun A := ⟨intersectionStep F l ⊓ ⨅ p, (A p).val.comap (windowCoeff ha hx hd hs p), by
      refine ⟨inf_le_left, ?_, ?_⟩
      · intro x hr
        have hm := antitone_intersectionStep F ha hl hr
        refine ⟨hm, (Submodule.mem_iInf _).mpr fun p ↦ ?_⟩
        rw [mem_comap, (mem_intersectionStep_iff_forall_windowCoeff_eq_zero ha hx hd hs hm).mp hr p]
        exact zero_mem _
      · rintro x ⟨hx, hx'⟩
        refine ⟨hst _ hx, (Submodule.mem_iInf _).mpr fun p ↦ ?_⟩
        rw [mem_comap, windowCoeff_apply_end]
        exact (A p).val.smul_mem _ ((Submodule.mem_iInf _).mp hx' p)⟩
    left_inv P := by
      apply Subtype.ext
      ext x
      simp only [mem_inf, mem_iInf, mem_comap]
      exact (mem_iff_forall_windowCoeff_mem_map ha hx hd hs P.property.2.2 hsep
        P.property.1 P.property.2.1 x).symm
    right_inv A := by
      classical
      let E := LinearMap.pi (windowCoeff ha hx hd hs)
      let B := Submodule.pi Set.univ (fun p ↦ (A p).val)
      have hB : B ≤ (intersectionStep F l).map E := by
        unfold E
        rw [map_pi_windowCoeff ha hx hd hs hst hsep]
        exact Submodule.pi_mono fun p _ ↦ (A p).property
      have hb : B.comap E = ⨅ p, (A p).val.comap (windowCoeff ha hx hd hs p) := by
        simp only [B, E, ← iInf_comap_proj, comap_iInf, ← Submodule.comap_comp, proj_pi]
      funext p
      apply Subtype.ext
      change (intersectionStep F l ⊓ ⨅ q, (A q).val.comap (windowCoeff ha hx hd hs q)).map
        ((LinearMap.proj p).comp E) = (A p).val
      rw [← hb, Submodule.map_comp,
        ← Submodule.map_inf_eq_map_inf_comap, inf_eq_right.mpr hB]
      refine le_antisymm (map_le_iff_le_comap.mpr ?_) ?_
      · exact fun _ hy ↦ hy p (Set.mem_univ _)
      have hm := Submodule.map_mono (f := LinearMap.proj p)
        (map_le_iff_le_comap.mpr (le_comap_single_pi (I := Set.univ) (i := p)
          (fun q ↦ (A q).val)))
      rwa [← Submodule.map_comp, proj_comp_single_same, Submodule.map_id] at hm
  }
  exact e.toOrderIso (fun _ _ h _ ↦ Submodule.map_mono h) fun _ _ h ↦
    inf_le_inf_left _ (iInf_mono fun p ↦ Submodule.comap_mono (h p))

/-- The forward classification reads each window coefficient on the submodule. -/
@[simp] theorem invariantWindowOrderIso_apply
    (P : {P : Submodule R M // P ≤ intersectionStep F l ∧ intersectionStep F r ≤ P ∧
      ∀ x ∈ P, D x ∈ P}) (p : Σ i, Set.Ico (l i) (r i)) :
    (invariantWindowOrderIso ha hx hd hs hsep hl hst P p).val =
      P.val.map (windowCoeff ha hx hd hs p) := by
  rfl

/-- The submodule recovered from the prescribed coefficient images. -/
@[simp] theorem invariantWindowOrderIso_symm_apply
    (A : ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p))) :
    ((invariantWindowOrderIso ha hx hd hs hsep hl hst).symm A).val =
      intersectionStep F l ⊓ ⨅ p, (A p).val.comap (windowCoeff ha hx hd hs p) := by rfl

/-- The inverse classification imposes precisely the requested coefficient
conditions inside the lower step. -/
theorem mem_invariantWindowOrderIso_symm
    (A : ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p))) (x : M) :
    x ∈ ((invariantWindowOrderIso ha hx hd hs hsep hl hst).symm A).val ↔
      x ∈ intersectionStep F l ∧ ∀ p, windowCoeff ha hx hd hs p x ∈ (A p).val := by
  rw [invariantWindowOrderIso_symm_apply]
  simp only [mem_inf, mem_iInf, mem_comap]

end Module.End
