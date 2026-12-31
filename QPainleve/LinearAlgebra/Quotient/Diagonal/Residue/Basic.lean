/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Elimination
import QPainleve.LinearAlgebra.Exact.Composition
import QPainleve.LinearAlgebra.Quotient.Subquotient.Residue
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Comparing simultaneous residue systems without a containment of the sources

After solving two distinguished rows on a submodule `S`, compare the remaining
system with the diagonal on a second submodule `H` meeting `S` in the same
intersection. The individual residue images must coincide, but neither submodule needs to
contain the other.
-/

public section

open LinearMap Module Function

namespace Submodule

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (P : ι → Submodule R M) (S H : Submodule R M) {a b : ι}
    (hs : S ⊓ (P a ⊓ P b) = S ⊓ H)
    (hr : ∀ i, i ≠ a → i ≠ b → S.map (P i).mkQ = H.map (P i).mkQ)

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "A" => (fun i : ι ↦ Submodule.comap (Submodule.subtype S) (P i))
local notation "C" => (fun i : T ↦ Submodule.comap (Submodule.subtype H) (P (Subtype.val i)))
local notation "D" => LinearMap.pi (fun i : ι ↦ mkQ (A i))
local notation "G" => LinearMap.pi (fun i : T ↦ mkQ (A (Subtype.val i)))
local notation "F" => LinearMap.pi (fun i : T ↦ mkQ (C i))
local notation "L" => A a ⊓ A b
local notation "B" => A a ⊔ A b

include hs hr

/-- After eliminating the selected rows, the comparison has an isomorphism
on targets and an injection with image the intersection of `S` and `H`. -/
theorem exists_pair_comparison_of_map_mkQ_eq :
    ∃ (j : ↥(L) →ₗ[R] H) (e : (∀ i : T, S ⧸ A i.val) ≃ₗ[R] (∀ i : T, H ⧸ C i)),
      Injective j ∧ LinearMap.range j = S.comap H.subtype ∧
        e.toLinearMap.comp ((G).comp (L).subtype) = (F).comp j := by
  have hm (x : ↥(L)) : (S.subtype.comp (L).subtype) x ∈ H :=
    (hs.le ⟨x.val.property, x.property⟩).2
  let j : ↥(L) →ₗ[R] H := (S.subtype.comp (L).subtype).codRestrict H hm
  have hj : Injective j := (LinearMap.injective_codRestrict_iff _).mpr
    (S.injective_subtype.comp (L).injective_subtype)
  have hrj : LinearMap.range j = S.comap H.subtype := by
    dsimp only [j]
    rw [LinearMap.range_codRestrict, LinearMap.range_comp, range_subtype,
      ← comap_inf, map_comap_subtype, hs, comap_inf, comap_subtype_self, inf_top_eq]
  have he (i : T) := hr i.val (fun h ↦ i.prop (.inl h)) (fun h ↦ i.prop (.inr h))
  refine ⟨j, LinearEquiv.piCongrRight (fun i ↦ Subquotient.equivOfMapMkQEq (he i)), hj, hrj, ?_⟩
  exact LinearMap.ext fun x ↦ funext fun i ↦
    (Subquotient.equivOfMapMkQEq_mk_eq_mk_iff (he i) x.val (j x)).mpr rfl

/-- If the comparison diagonal has finite kernel, the original cokernel
is finite exactly when the two losses and the comparison cokernel are finite. -/
theorem finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq [IsNoetherianRing R]
    (hab : a ≠ b) [Module.Finite R (ker (F))] :
    Module.Finite R ((∀ i, S ⧸ A i) ⧸ LinearMap.range (D)) ↔
      Module.Finite R (S ⧸ (B)) ∧ Module.Finite R (H ⧸ S.comap H.subtype) ∧
        Module.Finite R ((∀ i : T, H ⧸ C i) ⧸ LinearMap.range (F)) := by
  obtain ⟨j, e, -, hj, he⟩ := exists_pair_comparison_of_map_mkQ_eq P S H hs hr
  rw [finite_quotient_range_pi_mkQ_iff_of_pair A hab, ← hj,
    Module.Finite.equiv_iff (cokerEquivOfComp (g := (F).comp j) (LinearEquiv.refl R _) e he),
    finite_quotient_range_comp_iff]

end Submodule
