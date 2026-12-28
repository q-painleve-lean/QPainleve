/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Sum
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection

/-! # The common lower step and refinements of the two vertical rows -/

public section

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
  rw [← map_le_iff_le_comap]
  refine ((isRayEquivariant_def _ _ _).mp (isRayEquivariant_extend he (-u)) m s).le.trans ?_
  rw [map_neg, hm, neg_zero, add_zero]

end QPainleve.IntegralTorus
