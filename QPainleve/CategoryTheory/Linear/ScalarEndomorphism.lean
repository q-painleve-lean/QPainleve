/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Shift.Basic
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Scalar endomorphisms under linear functors and on a Hom line -/

public section

open CategoryTheory

namespace CategoryTheory

/-- A full linear functor preserves the scalar endomorphism condition. -/
theorem Functor.surjective_algebraMap_end {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {R : Type*} [CommSemiring R]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Linear R] [F.Full] {E : C}
    (h : Function.Surjective (algebraMap R (End E))) :
    Function.Surjective (algebraMap R (End (F.obj E))) := by
  intro f
  obtain ⟨g, hg⟩ := F.map_surjective f.asHom
  obtain ⟨r, hr⟩ := End.exists_smul_id_eq_of_surjective h g
  refine ⟨r, End.ext ?_⟩
  rw [End.algebraMap_asHom, ← hg, ← hr, F.map_smul, F.map_id]

variable {C : Type*} [Category* C] [Preadditive C]

/-- The endomorphism space is finite over the base if all endomorphisms are scalars. -/
theorem End.finite_of_surjective_algebraMap {R : Type*} [CommSemiring R] [Linear R C]
    {E : C} (h : Function.Surjective (algebraMap R (End E))) :
    Module.Finite R (E ⟶ E) :=
  (Module.Finite.equiv_iff (End.linearEquiv (R := R))).mp
    (Module.Finite.of_surjective (Algebra.linearMap R (End E)) h)

/-- Test precomposition against an object with scalar endomorphisms when the
target Hom space is a line. No basis of this line is fixed. -/
theorem Linear.bijective_precomp_iff_ne_zero_of_finrank_eq_one
    {k : Type*} [Field k] [Linear k C] {X Y E : C} (e : Y ≅ E)
    (h : Function.Surjective (algebraMap k (End E)))
    (hr : Module.finrank k (X ⟶ E) = 1) (f : X ⟶ Y) :
    Function.Bijective (fun g : Y ⟶ E ↦ f ≫ g) ↔ f ≠ 0 := by
  constructor
  · intro hb hf
    have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (X ⟶ E) by lia)
    obtain ⟨x, hx⟩ := exists_ne (0 : X ⟶ E)
    obtain ⟨g, rfl⟩ := hb.surjective x
    exact hx (by simp [hf])
  intro hf
  have hn : f ≫ e.hom ≠ 0 := fun he ↦ hf ((cancel_mono e.hom).mp (by simpa using he))
  have hs (g : Y ⟶ E) : ∃ c : k, c • e.hom = g := by
    obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective h (e.inv ≫ g)
    exact ⟨c, by simpa using congrArg (e.hom ≫ ·) hc⟩
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    exact congrArg (· • e.hom) (smul_left_injective k hn (a₁ := x) (a₂ := y)
      (by simpa using hab))
  · intro g
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp hr g
    exact ⟨c • e.hom, by simpa using hc⟩

open Opposite

/-- The dual Hom-line criterion for postcomposition, with any source
isomorphic to the object with scalar endomorphisms. -/
theorem Linear.bijective_postcomp_iff_ne_zero_of_finrank_eq_one
    {k : Type*} [Field k] [Linear k C] {X Y E : C} (e : Y ≅ E)
    (h : Function.Surjective (algebraMap k (End E)))
    (hr : Module.finrank k (E ⟶ X) = 1) (f : Y ⟶ X) :
    Function.Bijective (fun g : E ⟶ Y ↦ g ≫ f) ↔ f ≠ 0 := by
  have he : Function.Surjective (algebraMap k (End (op E))) := by
    intro a
    obtain ⟨r, hr⟩ := End.exists_smul_id_eq_of_surjective h a.asHom.unop
    refine ⟨r, End.ext ?_⟩
    rw [End.algebraMap_asHom]
    exact Quiver.Hom.unop_inj hr
  let u : (op X ⟶ op E) ≃ₗ[k] (E ⟶ X) :=
    { opEquiv _ _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← Function.Bijective.of_comp_iff _ (opEquiv (op Y) (op E)).bijective,
    ← Function.Bijective.of_comp_iff' u.symm.bijective]
  exact (Linear.bijective_precomp_iff_ne_zero_of_finrank_eq_one e.symm.op
    he (u.finrank_eq.trans hr) f.op).trans (not_congr Quiver.Hom.op_inj.eq_iff)

variable [HasShift C ℤ] {E F : C} {f : E ⟶ F}

/-- A nonzero map from an object with scalar endomorphisms generates a one-dimensional
Hom space. Concentration in degree zero gives the graded statement. -/
theorem Linear.bijective_postcomp_shift_of_finrank_eq_one {k : Type*} [Field k] [Linear k C]
    (hEnd : Function.Surjective (algebraMap k (End E)))
    (hE : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hF : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ F⟦n⟧))
    (hr : Module.finrank k (E ⟶ F) = 1) (hf : f ≠ 0) (n : ℤ) :
    Function.Bijective (fun g : E ⟶ E⟦n⟧ ↦ g ≫ f⟦n⟧') := by
  by_cases hn : n = 0
  · subst n
    have hb := (Linear.bijective_postcomp_iff_ne_zero_of_finrank_eq_one
      (Iso.refl E) hEnd hr f).mpr hf
    let e := shiftFunctorZero C ℤ
    rw [← Function.Bijective.of_comp_iff' ((e.app F).homToEquiv (Z := E)).bijective,
      ← Function.Bijective.of_comp_iff _ ((e.app E).symm.homToEquiv (Z := E)).bijective]
    convert! hb using 1
    funext g
    simp [e]
  · have := hE n hn
    have := hF n hn
    exact Function.bijective_of_subsingleton' _

end CategoryTheory
