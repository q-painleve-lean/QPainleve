/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The ray filtration cut out by a cyclic end flag

Every intermediate stage gives a decreasing exhaustive chain on the
source of an expansion. The intersection is exactly the kernel of this
one projection. A spanning expansion stable under the local coordinate
recovers every lattice by taking the power series span and gives pure
inclusions of the preimages.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m r : ℕ} {a : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local instance : IsScalarTower R R⸨X⸩ M := .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

variable (D : CyclicEndFlag p F m a t d L)

section

variable [AddCommMonoid W] [Module R W] (f : W →ₗ[R] M)

/-- Pull back a translated flag stage along the expansion. Taking the
last stage gives the integer ray filtration. -/
def rayStep (k : ℤ) (j : Fin (r + 1)) : Submodule R W :=
  ((D.lattice k j).toSubmodule.restrictScalars R).comap f

theorem rayStep_def (k : ℤ) (j : Fin (r + 1)) :
    D.rayStep f k j = ((D.lattice k j).toSubmodule.restrictScalars R).comap f := by
  rw [rayStep]

@[simp] theorem mem_rayStep {k : ℤ} {j : Fin (r + 1)} {w : W} :
    w ∈ D.rayStep f k j ↔ f w ∈ D.lattice k j := by
  rw [rayStep]
  rfl

theorem rayStep_first (k : ℤ) :
    D.rayStep f k 0 = D.rayStep f (k + 1) (Fin.last r) := by
  rw [rayStep, rayStep, lattice_first]

-- When the flag is empty, the last index is zero and this rewrite would repeat.
@[simp] theorem rayStep_first_of_neZero [NeZero r] (k : ℤ) :
    D.rayStep f k 0 = D.rayStep f (k + 1) (Fin.last r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  exact D.rayStep_first f k

theorem rayStep_right_monotone (k : ℤ) : Monotone (D.rayStep f k) := by
  intro i j hij w hw
  exact (D.mem_rayStep f).mpr (D.lattice_right_monotone k hij ((D.mem_rayStep f).mp hw))

theorem rayStep_left_antitone (j : Fin (r + 1)) : Antitone fun k ↦ D.rayStep f k j := by
  intro k l hkl w hw
  exact (D.mem_rayStep f).mpr (D.lattice_left_antitone j hkl ((D.mem_rayStep f).mp hw))

/-- Exhaustivity uses only fullness of the formal lattice. -/
theorem iSup_rayStep (j : Fin (r + 1)) : ⨆ k, D.rayStep f k j = ⊤ := by
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨n, hn⟩ := (fg_span_singleton (R := R⟦X⟧) (f w)).exists_le_zpow_smul
    (Q := (D.stage j).toSubmodule) (z := unitX) (r := PowerSeries.X)
    (val_unitX.trans PowerSeries.coe_X.symm)
    (by rw [(D.stage j).span_eq_top]; exact Set.subset_univ _)
  apply le_iSup (fun k ↦ D.rayStep f k j) (0 + m * n)
  change f w ∈ (D.lattice (0 + m * n) j).toSubmodule
  rw [lattice_add_mul_period, lattice_zero]
  exact hn (mem_span_singleton_self _)

/-- A single projection can have a kernel. Testing all degrees
detects precisely that kernel. -/
theorem iInf_rayStep (j : Fin (r + 1)) : ⨅ k, D.rayStep f k j = LinearMap.ker f := by
  have hs := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    (D.stage j).toSubmodule
  ext w
  rw [mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h k ↦ (D.mem_rayStep f).mpr (h.symm ▸
    (D.lattice k j).toSubmodule.zero_mem)⟩
  have he := iInf_zpow_smul_eq_bot (z := (unitX : R⸨X⸩ˣ))
    (val_unitX.trans PowerSeries.coe_X.symm) hs.toIsHausdorff
  rw [← Submodule.mem_bot (R := R⟦X⟧), ← he, mem_iInf]
  intro n
  rw [← D.lattice_zero j, ← D.lattice_add_mul_period 0 n j]
  exact h (0 + m * n)

variable {f} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

include hz hf in
/-- The preimage at one flag position recovers its translated lattice. -/
theorem span_image_rayStep (k : ℤ) (j : Fin (r + 1)) :
    span R⟦X⟧ (f '' D.rayStep f k j) = (D.lattice k j).toSubmodule := by
  rw [rayStep]
  exact f.span_image_preimage_eq_of_span_eq hz ((D.lattice k j).span_eq_top.trans hf.symm)

end

variable [AddCommGroup W] [Module R W] {f : W →ₗ[R] M}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

include hz hf

/-- All principal parts, also at intermediate flag positions, form
a projective coefficient module. -/
theorem projective_quotient_rayStep (k : ℤ) (j : Fin (r + 1)) :
    Module.Projective R (W ⧸ D.rayStep f k j) := by
  let P := (D.lattice k j).toSubmodule
  have : Module.Projective R (M ⧸ P.restrictScalars R) :=
    projective_quotient_restrictScalars (D.lattice k j).span_eq_top
  rw [rayStep]
  exact Module.Projective.of_equiv (f.quotientComapEquivOfSupEqTop _
    (LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hf
      (D.lattice k j).span_eq_top)).symm

/-- The submodule cut out by any single flag bound stays embedded
after tensoring with an arbitrary module. -/
theorem isPure_rayStep (k : ℤ) (j : Fin (r + 1)) : (D.rayStep f k j).subtype.IsPure := by
  have := D.projective_quotient_rayStep hz hf k j
  exact LinearMap.isPure_of_exact_of_flat (D.rayStep f k j).subtype_injective
    (LinearMap.exact_subtype_mkQ _) (D.rayStep f k j).mkQ_surjective

end QPainleve.ToricQConnection.CyclicEndFlag
