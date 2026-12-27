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
import Mathlib.Data.Fintype.Sigma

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

@[simp] theorem windowCoeff_apply_end (p : Σ i, Set.Ico (l i) (r i)) (x : M) :
    windowCoeff ha hx hd hs p (D x) = c p.1 p.2 • windowCoeff ha hx hd hs p x := by
  rw [windowCoeff, filtrationCoeff_apply_end]

@[simp] theorem windowCoeff_apply_coe (p : Σ i, Set.Ico (l i) (r i)) (x : F p.1 p.2) :
    windowCoeff ha hx hd hs p x.val = Submodule.Quotient.mk x := by
  rw [windowCoeff, filtrationCoeff_apply_coe]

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

variable [Finite ι] {P : Submodule R M}
    (hD : ∀ x ∈ P, D x ∈ P)
    (hsep : ∀ p q : Σ i, Set.Ico (l i) (r i), q ≠ p → IsUnit (c p.1 p.2 - c q.1 q.2))

include hD hsep

/-- All the individually attainable coefficients of an invariant submodule can
be attained simultaneously. No spectral assumption is made between distinct
labels at degrees outside the selected window. -/
theorem map_pi_windowCoeff :
    P.map (LinearMap.pi (windowCoeff ha hx hd hs)) =
      Submodule.pi Set.univ (fun p ↦ P.map (windowCoeff ha hx hd hs p)) := by
  let _ := Fintype.ofFinite ι
  let _ (i : ι) := (Set.finite_Ico (l i) (r i)).fintype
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
  refine ⟨fun h ↦ ⟨hl h, fun p ↦ ⟨x, h, rfl⟩⟩, ?_⟩
  rintro ⟨h, hf⟩
  have hm : LinearMap.pi (windowCoeff ha hx hd hs) x ∈
      P.map (LinearMap.pi (windowCoeff ha hx hd hs)) := by
    rw [map_pi_windowCoeff ha hx hd hs hD hsep]
    exact fun p _ ↦ hf p
  obtain ⟨y, hy, he⟩ := hm
  have ht := (mem_intersectionStep_iff_forall_windowCoeff_eq_zero ha hx hd hs
    ((intersectionStep F l).sub_mem h (hl hy))).mpr fun p ↦ by
      rw [map_sub, sub_eq_zero]
      exact (congrFun he p).symm
  exact (sub_add_cancel x y) ▸ P.add_mem (hr ht) hy

omit hD
variable (hl : l ≤ r) (hst : ∀ x ∈ intersectionStep F l, D x ∈ intersectionStep F l)

include hl hst

/-- Classify the invariant intermediate lattices by arbitrary submodules of
the individual coefficient images of the lower step. This also applies when
some grades have only a proper image or the base ring has nilpotents. -/
def invariantWindowOrderIso :
    {P : Submodule R M // P ≤ intersectionStep F l ∧ intersectionStep F r ≤ P ∧
      ∀ x ∈ P, D x ∈ P} ≃o
    ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p)) where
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
    funext p
    apply Subtype.ext
    apply le_antisymm
    · exact map_le_iff_le_comap.mpr (inf_le_right.trans (iInf_le _ p))
    intro v hv
    let y := (Pi.single p v :
      ∀ q : Σ i, Set.Ico (l i) (r i), (F q.1 q.2).Subquotient (F q.1 (q.2 + 1)))
    have hy (q) : y q ∈ (A q).val := by
      by_cases h : q = p
      · subst q
        simpa [y] using hv
      simp [y, Pi.single_eq_of_ne h]
    have hm : y ∈ (intersectionStep F l).map (LinearMap.pi (windowCoeff ha hx hd hs)) := by
      rw [map_pi_windowCoeff ha hx hd hs hst hsep]
      exact fun q _ ↦ (A q).property (hy q)
    obtain ⟨x, hx', he⟩ := hm
    refine ⟨x, ⟨hx', (Submodule.mem_iInf _).mpr fun q ↦ ?_⟩, ?_⟩
    · rw [mem_comap, ← LinearMap.pi_apply (windowCoeff ha hx hd hs), he]
      exact hy q
    simpa [y, LinearMap.pi_apply] using congrFun he p
  map_rel_iff' := by
    intro P Q
    constructor
    · intro h x hx'
      refine (mem_iff_forall_windowCoeff_mem_map ha hx hd hs Q.property.2.2 hsep
        Q.property.1 Q.property.2.1 x).mpr ⟨P.property.1 hx', ?_⟩
      exact fun p ↦ h p (show windowCoeff ha hx hd hs p x ∈ P.val.map _ from ⟨x, hx', rfl⟩)
    exact fun h _ ↦ Submodule.map_mono h

/-- The forward classification reads each window coefficient on the submodule. -/
@[simp] theorem invariantWindowOrderIso_apply
    (P : {P : Submodule R M // P ≤ intersectionStep F l ∧ intersectionStep F r ≤ P ∧
      ∀ x ∈ P, D x ∈ P}) (p : Σ i, Set.Ico (l i) (r i)) :
    (invariantWindowOrderIso ha hx hd hs hsep hl hst P p).val =
      P.val.map (windowCoeff ha hx hd hs p) := by
  rfl

/-- The inverse classification imposes precisely the requested coefficient
conditions inside the lower step. -/
@[simp] theorem mem_invariantWindowOrderIso_symm
    (A : ∀ p, Set.Iic ((intersectionStep F l).map (windowCoeff ha hx hd hs p))) (x : M) :
    x ∈ ((invariantWindowOrderIso ha hx hd hs hsep hl hst).symm A).val ↔
      x ∈ intersectionStep F l ∧ ∀ p, windowCoeff ha hx hd hs p x ∈ (A p).val := by
  change x ∈ intersectionStep F l ⊓ ⨅ p, (A p).val.comap (windowCoeff ha hx hd hs p) ↔ _
  simp only [mem_inf, mem_iInf, mem_comap]

end Module.End
