/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Submodule.PolynomialDenominators
import QPainleve.Algebra.Module.Filtration.Denominator.UnitConstant
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-! # Polynomial denominators for a character horizontal to a ray -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {u : N} {x : Dual ℤ N}

/-- A horizontal character admits polynomial denominators at every cut
of a specified primitive row with finite initial grade. -/
theorem IsRayEquivariant.hasPolynomialDenominators {G : ℤ → Submodule R M}
    (hg : IsRayEquivariant a u G) (hx : x u = 0)
    (ha : Antitone G) (hex : (⨆ j, G j) = ⊤)
    (hd : ∃ d : Dual ℤ N, d u = 1)
    (hf : Module.Finite R ((G 0).Subquotient (G 1))) (r : ℤ) :
    (G r).HasPolynomialDenominators (a (of (ofAdd x))) := by
  refine hasPolynomialDenominators_of_finite_grades ha hex (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hm : (G j).map (a (of (ofAdd x))) = G j :=
      ((isRayEquivariant_def _ _ _).mp hg x j).trans
        (by rw [hx, add_zero])
    exact ⟨hm.le, hm.ge.trans le_sup_left⟩
  · obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := G)
      (fun m ↦ (exists_ray_shift (v := fun _ : Unit ↦ u) (F := fun _ ↦ G)
        (fun _ ↦ hg) m).imp fun _ h ↦ h.1 ()) hd j
    exact Module.Finite.equiv e

variable {ι : Type*} {v : ι → N} {P : ι → ℤ → Submodule R M}

private theorem denominators_selected {z : N} (k : Option {i // v i = z})
    (hk : ∀ i, i ∈ k.map Subtype.val → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (m : Dual ℤ N) (hm : m z = 0) (t : ℤ) :
    let U := k.elim (⊤ : ℤ → Submodule R M) (fun i ↦ P i.val) t
    U.HasPolynomialDenominators (a (of (ofAdd m))) ∧ U ≤ U.comap (a (of (ofAdd m))) := by
  cases k with
  | none => exact ⟨hasPolynomialDenominators_top _, by simp⟩
  | some i =>
    obtain ⟨he, ha, he', hd', hf⟩ := hk i.val rfl
    have h : m (v i.val) = 0 := by rw [i.property, hm]
    refine ⟨he.hasPolynomialDenominators h ha he' hd' hf t, ?_⟩
    exact map_le_iff_le_comap.mp (((isRayEquivariant_def _ _ _).mp he m t).le.trans
      (by rw [h, add_zero]; exact le_rfl))

variable
    (pos : Option {i // v i = u}) (neg : Option {i // v i = -u})
    (hv : ∀ i, i ∈ pos.map Subtype.val ∨ i ∈ neg.map Subtype.val →
      IsRayEquivariant a (v i) (P i) ∧ Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))

local notation "F₊" => Option.elim pos (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "F₋" => Option.elim neg (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))

include hv in
/-- A horizontal character clears both selected cuts simultaneously.
An absent row contributes the whole module. -/
theorem hasPolynomialDenominators_inf_selected (hx : x u = 0) (r s : ℤ) :
    (F₊ r ⊓ F₋ s).HasPolynomialDenominators (a (of (ofAdd x))) := by
  obtain ⟨hp, hm⟩ := denominators_selected (a := a) (P := P) pos
    (fun i h ↦ hv i (.inl h)) x hx r
  exact hp.inf (denominators_selected (a := a) (P := P) neg
    (fun i h ↦ hv i (.inr h)) x (by simp [hx]) s).1 hm

/-- Finiteness of just the induced vertical grades gives denominators on
the invariant submodule for both selected cuts. -/
theorem hasPolynomialDenominators_inf_selected_comap
    {D : Submodule R M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (hvD : ∀ i, i ∈ pos.map Subtype.val ∨ i ∈ neg.map Subtype.val →
      IsRayEquivariant a (v i) (P i) ∧ Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R
        (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)))
    (hm : x u = 0) (r s : ℤ) :
    ((F₊ r ⊓ F₋ s).comap D.subtype).HasPolynomialDenominators
      ((a (of (ofAdd x))).restrict (hd _)) := by
  have ht := hasPolynomialDenominators_inf_selected (a := a.restrictEnd D hd)
    (P := fun i j ↦ (P i j).comap D.subtype) pos neg (fun i hi ↦ by
      obtain ⟨he, ha, hex, hp, hf⟩ := hvD i hi
      exact ⟨he.comap_subtype hd, fun _ _ h ↦ comap_mono (ha h),
        by rw [← comap_iSup_of_directed _ ha.directed_le, hex, comap_top], hp, hf⟩) hm r s
  erw [a.restrictEnd_apply D hd] at ht
  cases pos <;> cases neg <;> exact ht

end QPainleve.IntegralTorus
