/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Orbit
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-! # Relative projectivity of Laurent submodules inside two-row intersections -/

public section

open Module Function Submodule LaurentPolynomial

universe u

namespace LaurentPolynomial

variable {ι N : Type*} {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    {v : ι → N} {P : ι → ℤ → Submodule R M}

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "X" => Algebra.lsmul R R M (T 1 : R[T;T⁻¹])
local notation "B(" K ")" => Function.extend v
  (fun i j ↦ Submodule.baseChange K (P i j)) (fun _ ↦ ⊤)

/-- A fibrewise injection into any two-row intersection avoiding the
locally finite part of the coordinate suffices for Laurent projectivity.
The two bounds need not be complementary. -/
theorem projective_of_le_inf_extend_of_disjoint
    {L : Submodule R[T;T⁻¹] M} [FinitePresentation R[T;T⁻¹] L] [Flat R L]
    {D : Module.End R M} (hxl : ∀ y ∈ L, X y = D y)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Injective ((L.restrictScalars R).subtype.lTensor K))
    {u u' : N} {r s : ℤ} (hl : L.restrictScalars R ≤ F u r ⊓ F u' s)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Disjoint (B(K) u r ⊓ B(K) u' s) (Module.End.locallyFiniteSubmodule (D.baseChange K))) :
    Projective R[T;T⁻¹] L := by
  refine (projective_iff_disjoint_locallyFiniteSubmodule (A := R[T;T⁻¹])
    (Submonoid.powers (Polynomial.X : Polynomial R)) (L.subtype.restrictScalars R)
    D ?_ hi).mpr ⟨inferInstance, ?_⟩
  · intro y
    rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    exact (hxl _ y.property).symm
  · intro K _ _ _
    let G (i : ι) (n : ℤ) := (P i n).baseChange K
    have hb (z n) : (F z n).baseChange K = Function.extend v G (fun _ ↦ ⊤) z n := by
      simpa only [Function.comp_def, Pi.top_apply, baseChange_top] using!
        congrFun (Function.apply_extend
          (g := P) (fun row : ℤ → Submodule R M ↦ fun m ↦ (row m).baseChange K) v
          (fun _ ↦ ⊤) z) n
    apply (hd K).mono_left
    change (L.restrictScalars R).baseChange K ≤
      Function.extend v G (fun _ ↦ ⊤) u r ⊓ Function.extend v G (fun _ ↦ ⊤) u' s
    rw [← hb, ← hb]
    exact le_inf (baseChange_mono K (hl.trans inf_le_left))
      (baseChange_mono K (hl.trans inf_le_right))

end LaurentPolynomial
