/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.FilteredPerturbation

/-!
# Correction of approximate gauges

For a twisted conjugation T the equation for the gauge 1 + v is
v - T v = e + e * T v. The inverse of the unperturbed difference need only
recover the source filtration from the target filtration.
-/

public section

namespace TauCeti.IsCompleteFiltration

variable {R A : Type*} [Ring R] [Ring A] [Module R A] [SMulCommClass R A A]
  {F G : ℕ → Submodule R A} {T : Module.End R A} {e : A}

/-- The twisted difference remains bijective after multiplying the twist by
a perturbation of one which raises the target filtration. -/
theorem bijOn_twisted_difference (hF : IsCompleteFiltration F)
    (ha : Antitone G)
    (hs : ∀ y, (∀ n, y ∈ G n) → y = 0) (hle : ∀ n, F n ≤ G n)
    (hT : ∀ n, Set.BijOn (fun x ↦ x - T x) (F n) (G n))
    (he : ∀ n, ∀ x ∈ G n, e * x ∈ G (n + 1)) :
    Set.BijOn (fun x ↦ x - (1 + e) * T x) (F 0) (G 0) := by
  have hb := hF.bijOn_sub_of_bijOn (f := 1 - T) (g := (LinearMap.mulLeft R e).comp T)
    ha hs hT fun n x hx ↦ he n (T x) (by
      simpa using (G n).sub_mem (hle n hx) ((hT n).mapsTo hx))
  exact hb.congr fun x _ ↦ by simp [add_mul, sub_sub]

/-- An approximate gauge of error e has a unique correction in the source
filtration. The corrected factor is a unit if the source filtration is
multiplicative with a gain of one step. -/
theorem existsUnique_gauge_correction [IsScalarTower R A A]
    (hF : IsCompleteFiltration F) (ha : Antitone G)
    (hs : ∀ y, (∀ n, y ∈ G n) → y = 0)
    (hle : ∀ n, F n ≤ G n) (hm : ∀ n, ∀ x ∈ F 0, ∀ y ∈ F n,
      x * y ∈ F (n + 1) ∧ y * x ∈ F (n + 1))
    (hT : ∀ n, Set.BijOn (fun x ↦ x - T x) (F n) (G n))
    (he : e ∈ G 0) (hmul : ∀ n, ∀ x ∈ G n, e * x ∈ G (n + 1)) :
    ∃! v, v ∈ F 0 ∧ IsUnit (1 + v) ∧ 1 + v = (1 + e) * (1 + T v) := by
  have hb := hF.bijOn_twisted_difference ha hs hle hT hmul
  have hi (v : A) : v - (1 + e) * T v = e ↔ 1 + v = (1 + e) * (1 + T v) := by
    rw [mul_add, mul_one, add_assoc, add_right_inj, sub_eq_iff_eq_add]
  obtain ⟨v, hv, heq⟩ := hb.surjOn he
  refine ⟨v, ⟨hv, hF.isUnit_one_add_of_mul_mem hv (fun n y hy ↦ (hm n v hv y hy).1)
    (fun n y hy ↦ (hm n v hv y hy).2), (hi v).mp heq⟩, ?_⟩
  rintro w ⟨hw, _, hw'⟩
  exact hb.injOn hw hv (((hi w).mpr hw').trans heq.symm)

end TauCeti.IsCompleteFiltration
