/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

/-! # Derived morphisms from a closed point to a Cartier twist -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

namespace IdealSheafData

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {I : X.IdealSheafData} {p : X} (hp : IsClosed {p})

local notation "R" => (X.presheaf.stalk p)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))

variable [IsRegularLocalRing (X.presheaf.stalk p)] {n : ℕ}
  (hd : ringKrullDim (X.presheaf.stalk p) = ↑(n + 1 : ℕ))
  (hI : p ∈ I.support → ∃ x : X.presheaf.stalk p, IsSMulRegular (X.presheaf.stalk p) x ∧
    I.stalkIdeal p = Ideal.span {x})
  (N D : X.Modules) [N.IsQuasicoherent] [D.IsQuasicoherent]
  (hN : Nonempty (N.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p))
  (hD : Nonempty (D.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p))

local notation "M" => (D ⊗ (N ⊗ I.pushforwardSubscheme))
local notation "Q" => (Functor.obj F M)

include hp hd hI hN hD

/-- The two adjacent degrees for a Cartier equation. On the support
each is a copy of the residue field and away from it both vanish. -/
theorem hom_shift_skyscraperResidueField_cartier
    [Module.Finite k (IsLocalRing.ResidueField R)] :
    Module.Finite k (P ⟶ (Q)⟦(n : ℤ)⟧) ∧
    Module.finrank k (P ⟶ (Q)⟦(n : ℤ)⟧) = Module.finrank k (P ⟶ (Q)⟦(↑(n + 1 : ℕ) : ℤ)⟧) ∧
    ∀ j : ℤ, j ≠ n → j ≠ (↑(n + 1 : ℕ) : ℤ) → Subsingleton (P ⟶ (Q)⟦j⟧) := by
  obtain ⟨e⟩ := hD
  let t := tensorStalkEquivOfLeft p D (N ⊗ I.pushforwardSubscheme) e
  let E (i : ℕ) := (skyscraperResidueFieldHomShiftLinearEquiv k hp M i).trans
    (residueExtEquivOfStalkEquiv k p t i)
  have he := finrank_residueExt_eq_finrank_residueExt_succ_of_stalkIdeal_eq_span_singleton
    k hI hd N hN
  have H : Module.Finite k (residueExt k p (N ⊗ I.pushforwardSubscheme) n) ∧
      ∀ i : ℕ, i ≠ n → i ≠ n + 1 →
        Subsingleton (residueExt k p (N ⊗ I.pushforwardSubscheme) i) := by
    by_cases h : p ∈ I.support
    · obtain ⟨x, hx, he⟩ := hI h
      obtain ⟨⟨a⟩, -, hv⟩ :=
        nonempty_linearEquiv_residueExt_tensor_and_subsingleton_of_stalkIdeal_eq_span_singleton
          k N p hx he hd h hN
      exact ⟨Module.Finite.equiv a.symm, hv⟩
    · have hzero := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p N h
      have := hzero n
      exact ⟨inferInstance, fun i _ _ ↦ hzero i⟩
  have := H.1
  refine ⟨Module.Finite.equiv (E n).symm,
    (E n).finrank_eq.trans (he.trans (E _).finrank_eq.symm), ?_⟩
  intro j hj hj'
  obtain hneg | hpos := lt_or_ge j 0
  · have := TStructure.t.isGE_shift Q 0 j (-j)
    exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-j)).trans (TStructure.t.zero g 0 (-j)).symm⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
  have := H.2 i (by lia) (by lia)
  exact (E i).injective.subsingleton

end IdealSheafData

end AlgebraicGeometry.Scheme
