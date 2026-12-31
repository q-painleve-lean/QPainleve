/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Jet.Recovery
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-! # Recovering the extended steps from the original jets -/

public section

open Polynomial Module
open scoped TensorProduct

namespace Submodule

/-- Even for a nonflat extension the image of the original restricted step
determines the extended step. The polynomial witness can be taken over the
original ring, and the intersection need not be recomputed after extension. -/
theorem HasPolynomialDenominators.mem_baseChange_iff_exists_aeval_mem
    {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    {H : Submodule R M} {T : End R M} {F : ℤ → Submodule R M}
    (h : H.HasPolynomialDenominators T) (hh : H ≤ H.comap T)
    (ha : Antitone F) (hex : ⨆ j, F j = ⊤) (ht : ∀ j, (F j).map T ≤ F (j + 1))
    (x : A ⊗[R] M) (n : ℤ) :
    x ∈ (F n).baseChange A ↔ ∃ p : R[X], IsUnit (p.eval 0) ∧
      (aeval T p).baseChange A x ∈ (F n ⊓ H).baseChange A := by
  constructor
  · have hs : F n ⊓ H ≤ (F n ⊓ H).comap T :=
      fun _ hy ↦ ⟨ha (by omega : n ≤ n + 1) (ht n (mem_map_of_mem hy.1)), hh hy.2⟩
    exact fun hx ↦ exists_aeval_mem_baseChange hs
      (fun y ↦ (h.mem_iff_exists_aeval_mem_inf ha hex ht y n).mp) hx
  · rintro ⟨p, hp, hm⟩
    let G (j : ℤ) := ((F j).baseChange A).restrictScalars R
    let φ : End A (A ⊗[R] M) →ₐ[R] End R (A ⊗[R] M) :=
      Algebra.lsmul R R _
    have hg : Antitone G := fun _ _ hij ↦ restrictScalars_mono R (baseChange_mono A (ha hij))
    have he : ⨆ j, G j = ⊤ := by
      rw [← restrictScalars_iSup, ← baseChange_iSup, hex, baseChange_top, restrictScalars_top]
    have hu (j : ℤ) : (G j).map (φ (T.baseChange A)) ≤ G (j + 1) := by
      have hφ (D) : φ D = D.restrictScalars R := LinearMap.ext fun _ ↦ rfl
      rw [hφ]
      simpa only [baseChange_map, restrictScalars_map] using
        restrictScalars_mono R (baseChange_mono A (ht j))
    apply (Module.End.aeval_mem_iff_of_isUnit_eval_zero hg he hu hp x n).mp
    rw [aeval_algHom_apply, ← Module.End.baseChange_aeval]
    exact baseChange_mono A inf_le_left hm

end Submodule
