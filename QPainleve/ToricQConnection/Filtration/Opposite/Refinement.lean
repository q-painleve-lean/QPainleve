/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Sum
public import QPainleve.ToricQConnection.Filtration.Opposite.Torsion
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection

/-! # The common lower step and refinements of the two vertical rows -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

variable [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hi : 0 < (filtrationDiagonal P 0).index)

include hv ha he hs hi

/-- At opposite cuts, intersecting a flag on one row with the other row
retains every stage with its specified multiplicity and scalar action. -/
theorem isScalarFlag_inf_opposite {u : N} {r s : ℤ} (hle : r + s ≤ 1)
    {n : ℕ} {c : Fin n → K} {d : Fin n → ℕ} {G : Fin (n + 1) → Submodule K M}
    {L : Submodule K M} {m : Dual ℤ N} (hm : m u = 0)
    (hg : IsScalarFlag (a (of (ofAdd m))) c d (F u r) L G) :
    IsScalarFlag (a (of (ofAdd m))) c d (F u r ⊓ F (-u) s) (L ⊓ F (-u) s)
      (fun i ↦ G i ⊓ F (-u) s) := by
  refine hg.inf ?_ (by rw [sup_opposite_eq_top hv ha he hs hi u hle]; exact le_top)
  rw [← map_le_iff_le_comap, (isRayEquivariant_extend he (-u)).map_eq,
    map_neg, hm, neg_zero, add_zero]

variable [Finite ι] {x : Dual ℤ N} {w : N}

/-- Any refinement between an endpoint and the common lower step
still has full sum and intersection free of polynomial torsion.
The lower bounds control the sum and the upper bounds control torsion. -/
theorem opposite_refinement (hw : x w = 1)
    (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ n, P i n = ⊤)
    (hp : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤)
    {j r s : ℤ} (hle : r + s ≤ 1) {L D : Submodule K M}
    (hl : L ∈ Set.Icc (F (o.transverse h x) r) (F (o.transverse h x) j))
    (hd : D ∈ Set.Icc (F (-o.transverse h x) s) (F (-o.transverse h x) (-j))) :
    L ⊔ D = ⊤ ∧ ∀ z ∈ L ⊓ D, ∀ p : Polynomial K, p ≠ 0 →
      Polynomial.aeval (a (of (ofAdd x))) p z = 0 → z = 0 := by
  constructor
  · exact top_unique ((sup_opposite_eq_top hv ha he hs hi (o.transverse h x) hle).ge.trans
      (sup_le_sup hl.1 hd.1))
  · intro z hz p hne hz'
    have hdis := disjoint_inf_opposite_locallyFiniteSubmodule hv ha he hs hw hprim hex hp j
    apply Submodule.disjoint_def.mp hdis z ((inf_le_inf hl.2 hd.2) hz)
    rw [End.mem_locallyFiniteSubmodule,
      End.finite_span_range_iterate_iff_exists_aeval_apply_eq_zero]
    exact ⟨p, hne, hz'⟩

end QPainleve.IntegralTorus
