/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Derived morphisms from a closed point into a sheaf with a Cartier stalk -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {p : X} (hp : IsClosed {p})

local notation "R" => (X.presheaf.stalk p)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))

variable [IsRegularLocalRing (X.presheaf.stalk p)] {n : ℕ}
  (hd : ringKrullDim (X.presheaf.stalk p) = ↑(n + 1 : ℕ))
  {x : X.presheaf.stalk p} (hx : IsSMulRegular (X.presheaf.stalk p) x)
  (M : X.Modules) [M.IsQuasicoherent]

local notation "Q" => (Functor.obj F M)

include hp hd hx

/-- The two adjacent degrees for a Cartier equation. On the support
each is a copy of the residue field and away from it both vanish. -/
theorem
    finite_and_finrank_eq_and_subsingleton_hom_shift_of_stalkEquiv_quotSpanSingleton
    (e : M.presheaf.stalk p ≃ₗ[R] (R ⧸ Ideal.span {x}))
    [Module.Finite k (IsLocalRing.ResidueField R)] :
    Module.Finite k (P ⟶ (Q)⟦(n : ℤ)⟧) ∧
    Module.finrank k (P ⟶ (Q)⟦(n : ℤ)⟧) = Module.finrank k (P ⟶ (Q)⟦(↑(n + 1 : ℕ) : ℤ)⟧) ∧
    ∀ j : ℤ, j ≠ n → j ≠ (↑(n + 1 : ℕ) : ℤ) → Subsingleton (P ⟶ (Q)⟦j⟧) := by
  let E (i : ℕ) := skyscraperResidueFieldHomShiftLinearEquiv k hp M i
  have H : Module.Finite k (residueExt k p M n) ∧
      Module.finrank k (residueExt k p M n) = Module.finrank k (residueExt k p M (n + 1)) ∧
      ∀ i : ℕ, i ≠ n → i ≠ n + 1 → Subsingleton (residueExt k p M i) := by
    by_cases h : IsUnit x
    · have : Subsingleton (R ⧸ Ideal.span {x}) :=
        Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr h)
      let V := ModuleCat.of R (M.presheaf.stalk p)
      have : Subsingleton V := e.injective.subsingleton
      have hz (i : ℕ) : Subsingleton (residueExt k p M i) :=
        TauCeti.subsingleton_ext_of_isZero_right.{u} _ (ModuleCat.isZero_of_subsingleton V) i
      have := hz n
      have := hz (n + 1)
      have : Nontrivial k := (X.baseRingToStalk k p).domain_nontrivial
      exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton], fun i _ _ ↦ hz i⟩
    · obtain ⟨⟨a⟩, ⟨b⟩, hv⟩ :=
        nonempty_linearEquiv_residueExt_and_subsingleton_of_stalkEquiv_quotSpanSingleton
          k p M hx h e hd
      exact ⟨Module.Finite.equiv a.symm, a.finrank_eq.trans b.finrank_eq.symm, hv⟩
  have := H.1
  refine ⟨Module.Finite.equiv (E n).symm,
    (E n).finrank_eq.trans (H.2.1.trans (E _).finrank_eq.symm), ?_⟩
  intro j hj hj'
  obtain hneg | hpos := lt_or_ge j 0
  · have := TStructure.t.isGE_shift Q 0 j (-j)
    exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-j)).trans (TStructure.t.zero g 0 (-j)).symm⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
  have := H.2.2 i (by lia) (by lia)
  exact (E i).injective.subsingleton

end AlgebraicGeometry.Scheme.Modules
