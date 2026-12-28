/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Recovery
public import QPainleve.LinearAlgebra.Eigenspace.Independent
public import QPainleve.LinearAlgebra.Eigenspace.Range
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.IndependentSum
import TauCeti.Order.SupIndep

/-! # Ordered scalar flags as families of primary flags -/

public section

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    {a : ι → R} {b : Fin n → ι}
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) (hn : ∀ i, IsNilpotent (c i - a (b i)))

variable (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

private theorem first_le_comap_of_scalar (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (hn : 0 < n) : Q ≤ Q.comap T := by
  rw [← h₀]
  let i : Fin n := ⟨0, hn⟩
  exact T.le_comap_of_scalar le_rfl (c i) fun x hx ↦
    hs i x (hm (Fin.castSucc_le_succ i) hx)

include hu hn hQ

/-- If the lower endpoint splits into primary parts, so does each
stage. A nonempty flag already preserves the bottom by its first step. -/
theorem iSup_inf_maxGenEigenspace (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (k : Fin (n + 1)) : (⨆ j, F k ⊓ T.maxGenEigenspace (a j)) = F k := by
  have he := eq_sup_iSup_inf_maxGenEigenspace h₀ hm hs k (fun i _ ↦ hn i)
    (fun _ _ _ _ h ↦ hu h)
    (fun i _ ↦ le_map_sup_of_iSup_inf_maxGenEigenspace (b i) (fun _ h ↦ hu h)
      (first_le_comap_of_scalar h₀ hm hs (Nat.zero_lt_of_lt i.isLt)) hQ)
  have hl : Q ≤ ⨆ j, F k ⊓ T.maxGenEigenspace (a j) :=
    hQ.ge.trans (iSup_mono fun j ↦ inf_le_inf_right _ (h₀ ▸ hm (Fin.zero_le k)))
  exact (sup_eq_right.mpr hl).symm.trans he.symm

omit hu in
/-- A split bottom suffices to restrict a scalar flag to a primary
component. A length-zero flag has just its common endpoint. -/
theorem IsScalarFlag.primary_of_split [DecidableEq ι] (H : IsScalarFlag T c d Q P F) (j : ι)
    (hs : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j))
      (fun k ↦ F k ⊓ T.maxGenEigenspace (a j)) := by
  cases n with
  | zero =>
    refine ⟨by rw [H.first], by rw [H.last], fun _ _ h ↦ inf_le_inf_right _ (H.monotone h),
      ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n =>
    exact H.primary hn j (fun _ h ↦ hs _ h)
      (le_map_sup_of_iSup_inf_maxGenEigenspace j hs
        (first_le_comap_of_scalar H.first H.monotone H.scalar (Nat.succ_pos n)) hQ)

variable [DecidableEq ι] (hP : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P)

/-- Ordered flags split into independent flags on the primary parts.
All flags use the original index set, with rank zero when the label
belongs to another component. The inverse takes the sum at each stage. -/
def scalarFlagPrimaryEquiv (d : Fin n → ℕ) :
    {F // IsScalarFlag T c d Q P F} ≃
      ∀ j, {G // IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
        (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j)) G} where
  toFun F j := ⟨_, F.property.primary_of_split hn hQ j (fun _ h ↦ hu h)⟩
  invFun G := ⟨fun k ↦ ⨆ j, (G j).val k, by
    have H := IsScalarFlag.iSup (fun j ↦ (G j).property)
      ((T.iSupIndep_maxGenEigenspace_of_isUnit_sub hu).mono fun _ ↦ inf_le_right)
    rwa [hQ, hP] at H⟩
  left_inv F := Subtype.ext (funext
    (iSup_inf_maxGenEigenspace hu hn hQ F.property.first F.property.monotone F.property.scalar))
  right_inv G := by
    funext j
    refine Subtype.ext (funext fun k ↦ ?_)
    exact (T.iSupIndep_maxGenEigenspace_of_isUnit_sub hu).iSup_inf_eq_of_le
      (f := fun i ↦ (G i).val k) (fun i ↦ ((G i).property.mem_Icc k).2.trans inf_le_right) j

include hP

@[simp] theorem scalarFlagPrimaryEquiv_apply (L : {F // IsScalarFlag T c d Q P F})
    (j : ι) (k : Fin (n + 1)) :
    (scalarFlagPrimaryEquiv hu hn hQ hP d L j).val k =
      L.val k ⊓ T.maxGenEigenspace (a j) := by rfl

@[simp] theorem scalarFlagPrimaryEquiv_symm_apply
    (G : ∀ j, {G // IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j)) G}) (k : Fin (n + 1)) :
    ((scalarFlagPrimaryEquiv hu hn hQ hP d).symm G).val k = ⨆ j, (G j).val k := by rfl

end Submodule
