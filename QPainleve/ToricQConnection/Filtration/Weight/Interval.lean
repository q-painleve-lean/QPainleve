/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.TensorImage

/-!
# Weight modules act on filtration intervals

Use the full bilinear image on both steps. Purity of the numerator
suffices for injectivity, without trivializing any weight module.
-/

public noncomputable section

open Submodule TensorProduct

namespace QPainleve.ToricQConnection.HasWeightFiltration

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}
    (H : HasWeightFiltration.{w} a wgt β p d q P)

include H in
/-- Each section acts with the prescribed degree at each label. -/
theorem le_comap_action {l : Λ} (b : L l) (i : ι) (n : ℤ) :
    P i n ≤ (P i (n + wgt l i)).comap (a l b) :=
  fun _ hx ↦ map₂_le.mp (H.homogeneous l i n).le b trivial _ hx

include H in
/-- Exhaustiveness at one label and the full image condition already give
surjectivity on the ambient module. -/
theorem surjective_lift [Nonempty ι] (l : Λ) : Function.Surjective (TensorProduct.lift (a l)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro x
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed _ (H.antitone i).directed_le).mp
    (show x ∈ ⨆ n, P i n by rw [H.exhaustive]; trivial)
  have he := H.homogeneous l i (n - wgt l i)
  rw [sub_add_cancel, ← range_lift_comp_lTensor_subtype] at he
  rw [← he] at hn
  obtain ⟨y, rfl⟩ := hn
  exact ⟨_, rfl⟩

include H in
/-- A projective weight acts bijectively on the tensor product if the
opposite weight realizes all contractions. Surjectivity onto the dual
suffices for the pairing, with no chosen basis or inverse generator. -/
theorem bijective_lift_of_pairing [Nonempty ι] (l l' : Λ) [Module.Projective R (L l)]
    (B : L l' →ₗ[R] L l →ₗ[R] R) (hB : Function.Surjective B)
    (hm : ∀ b' b x, a l' b' (a l b x) = B b' b • x) :
    Function.Bijective (TensorProduct.lift (a l)) := by
  refine ⟨injective_lift_of_forall_dual _ ?_, H.surjective_lift l⟩
  intro φ
  obtain ⟨b', rfl⟩ := hB φ
  exact ⟨a l' b', hm b'⟩

variable (l : Λ) (hi : Function.Injective (TensorProduct.lift (a l))) (i : ι)

/-- The action of the entire weight module identifies the tensor product of
an interval with the translated interval. Its length is arbitrary. -/
def intervalEquiv (s : ℤ) {r : ℤ} (hr : 0 ≤ r) :
    L l ⊗[R] (P i s).Subquotient (P i (s + r)) ≃ₗ[R]
      (P i (s + wgt l i)).Subquotient (P i (s + wgt l i + r)) := by
  letI : AddCommGroup (L l) := Module.addCommMonoidToAddCommGroup R
  exact Subquotient.tensorImageEquiv (a l)
    (hi.comp ((H.injective i s).lTensor_injective _)) (H.homogeneous l i s)
    (by rw [H.homogeneous, add_right_comm s r]) (H.antitone i (le_add_of_nonneg_right hr))

/-- On a pure tensor the equivalence acts by the corresponding section. -/
theorem intervalEquiv_tmul (s : ℤ) {r : ℤ} (hr : 0 ≤ r) (b : L l)
    (x : (P i s).Subquotient (P i (s + r))) :
    H.intervalEquiv l hi i s hr (b ⊗ₜ[R] x) =
      Subquotient.map (a l b) (H.le_comap_action b i s)
        (show P i (s + r) ≤ (P i (s + wgt l i + r)).comap (a l b) by
          rw [add_right_comm s (wgt l i) r]
          exact H.le_comap_action b i _) x := by
  let : AddCommGroup (L l) := Module.addCommMonoidToAddCommGroup R
  rw [intervalEquiv, Subquotient.tensorImageEquiv_tmul]

@[simp] theorem intervalEquiv_tmul_mk (s : ℤ) {r : ℤ} (hr : 0 ≤ r) (b : L l) (x : P i s) :
    H.intervalEquiv l hi i s hr (b ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨a l b x, H.le_comap_action b i s x.property⟩ : P i (s + wgt l i)) := by
  rw [intervalEquiv_tmul, Subquotient.map_mk]

end QPainleve.ToricQConnection.HasWeightFiltration
