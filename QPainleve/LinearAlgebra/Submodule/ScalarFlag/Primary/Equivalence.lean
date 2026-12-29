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
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j))
    (hn : ∀ i, d i ≠ 0 → IsNilpotent (c i - a (b i)))

/-- At the bottom of a nonempty scalar filtration, a splitting into generalized
eigenspaces gives lifting at any centre separated from the others by units.
Each component may have its own exponent. -/
theorem _root_.Monotone.first_le_map_sup_of_split (hm : Monotone F) (h₀ : F 0 = Q)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    {m : ι → ℕ∞} (hQ : (⨆ i, Q ⊓ T.genEigenspace (a i) (m i)) = Q)
    (j : ι) (hsep : ∀ i, i ≠ j → IsUnit (a i - a j)) (hn : 0 < n) :
    Q ≤ Q.map (T - a j • (1 : Module.End R M)) ⊔ T.genEigenspace (a j) (m j) :=
  Q.le_map_sup_of_iSup_inf_genEigenspace j hsep (Q.first_le_comap_of_scalar h₀ hm hs hn) hQ

variable (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include hu hn hQ

omit hu hn in
/-- If the lower endpoint splits into primary parts, each stage does too
as soon as the centres used through that stage are separated from the rest. -/
theorem _root_.QPainleve.iSup_inf_maxGenEigenspace (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (k : Fin (n + 1))
    (hn : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc → IsNilpotent (c i - a (b i)))
    (hsep : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc →
      ∀ j, j ≠ b i → IsUnit (a j - a (b i))) :
    (⨆ j, F k ⊓ T.maxGenEigenspace (a j)) = F k := by
  have he := hm.eq_sup_iSup_inf_maxGenEigenspace h₀ hs k hn
    (fun i hi hne _ _ _ h ↦ hsep i hi hne _ h)
    (fun i hi hne ↦ hm.first_le_map_sup_of_split h₀ hs (m := fun _ ↦ ⊤) hQ (b i)
      (hsep i hi hne) (Nat.zero_lt_of_lt i.isLt))
  have hl : Q ≤ ⨆ j, F k ⊓ T.maxGenEigenspace (a j) :=
    hQ.ge.trans (iSup_mono fun j ↦ inf_le_inf_right _ (h₀ ▸ hm (Fin.zero_le k)))
  exact (sup_eq_right.mpr hl).symm.trans he.symm

omit hu hn in
/-- A split bottom suffices to restrict a scalar flag to a primary
component. A length-zero flag has just its common endpoint. -/
theorem IsScalarFlag.primary_of_split (H : IsScalarFlag T c d Q P F) (j : ι)
    (hs : ∀ i, i ≠ j → IsUnit (a i - a j)) (p : Fin n → Prop) [DecidablePred p]
    (hn : ∀ i, d i ≠ 0 → p i → IsNilpotent (c i - a j))
    (hu : ∀ i, d i ≠ 0 → ¬ p i → IsUnit (c i - a j)) :
    IsScalarFlag T c (fun i ↦ if p i then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j))
      (fun k ↦ F k ⊓ T.maxGenEigenspace (a j)) := by
  refine H.inf_maxGenEigenspace p ?_ hn hu
  rintro ⟨i, -⟩
  exact H.monotone.first_le_map_sup_of_split H.first H.scalar (m := fun _ ↦ ⊤) hQ j hs
    (Nat.zero_lt_of_lt i.isLt)

variable [DecidableEq ι] (hP : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P)

/-- Ordered flags split into independent flags on the primary parts.
All flags use the original index set, with rank zero when the label
belongs to another component. Stationary steps of rank zero may carry
arbitrary scalars. The inverse takes the sum at each stage. -/
def _root_.Pairwise.scalarFlagPrimaryEquiv :
    {F // IsScalarFlag T c d Q P F} ≃
      ∀ j, {G // IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
        (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j)) G} where
  toFun F j := ⟨_, F.property.primary_of_split hQ j (fun _ h ↦ hu h) (fun i ↦ b i = j)
    (fun i hi h ↦ h ▸ hn i hi) (fun i hi h ↦ (hn i hi).isUnit_sub_of_isUnit_sub (hu h))⟩
  invFun G := ⟨fun k ↦ ⨆ j, (G j).val k, by
    have H := IsScalarFlag.iSup (fun j ↦ (G j).property)
      (fun i _ ↦ by
        rw [inf_comm]
        exact (inf_le_inf_left _ (((G (b i)).property.mem_Icc i.succ).2.trans inf_le_right)).trans
          ((T.iSupIndep_genEigenspace_of_isUnit_sub (fun _ ↦ ⊤) hu).iSup_inf_eq_of_le
            (f := fun j ↦ (G j).val i.castSucc)
            (fun j ↦ ((G j).property.mem_Icc i.castSucc).2.trans inf_le_right) (b i)).le)
    rwa [hQ, hP] at H⟩
  left_inv F := Subtype.ext (funext fun k ↦
    QPainleve.iSup_inf_maxGenEigenspace hQ F.property.first F.property.monotone F.property.scalar k
      (fun i _ hi ↦ hn i (mt F.property.eq_of_rank_eq_zero hi)) (fun _ _ _ _ h ↦ hu h))
  right_inv G := by
    funext j
    refine Subtype.ext (funext fun k ↦ ?_)
    exact (T.iSupIndep_genEigenspace_of_isUnit_sub (fun _ ↦ ⊤) hu).iSup_inf_eq_of_le
      (f := fun i ↦ (G i).val k) (fun i ↦ ((G i).property.mem_Icc k).2.trans inf_le_right) j

include hP

@[simp] theorem _root_.Pairwise.scalarFlagPrimaryEquiv_apply (L : {F // IsScalarFlag T c d Q P F})
    (j : ι) (k : Fin (n + 1)) :
    (hu.scalarFlagPrimaryEquiv hn hQ hP L j).val k =
      L.val k ⊓ T.maxGenEigenspace (a j) := by rfl

@[simp] theorem _root_.Pairwise.scalarFlagPrimaryEquiv_symm_apply
    (G : ∀ j, {G // IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j)) G}) (k : Fin (n + 1)) :
    ((hu.scalarFlagPrimaryEquiv hn hQ hP).symm G).val k = ⨆ j, (G j).val k := by rfl

end Submodule
