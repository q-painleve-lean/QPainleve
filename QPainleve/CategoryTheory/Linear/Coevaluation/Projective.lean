/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Realizing projective coefficients by a retract of a finite biproduct

For a target E with scalar endomorphisms, a finite projective module of
morphisms to E determines a universal arrow to a summand of a finite sum
of copies of E. Only the proof of existence chooses generators.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [CommSemiring R] [Linear R C]
    {E X : C} {ι : Type*} [Finite ι] [HasBiproduct (fun _ : ι ↦ E)]

local notation "D" => fun _ : ι ↦ E
local notation "B" => ⨁ (D)

omit [Finite ι] in
/-- A family of generators gives a surjective precomposition map. -/
theorem surjective_leftComp_lift_of_span_eq_top (v : ι → (X ⟶ E))
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective (leftComp R E (biproduct.lift (f := D) v)) := by
  apply LinearMap.range_eq_top.mp
  rw [← top_le_iff, ← hv, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨biproduct.π (D) i, biproduct.lift_π _ i⟩

/-- Scalar endomorphisms imply that the projections generate all maps back to E. -/
theorem span_range_biproduct_π_eq_top
    (h : Function.Surjective (algebraMap R (End E))) :
    Submodule.span R (Set.range (biproduct.π (D) : ι → ((B) ⟶ E))) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  apply top_unique
  intro f _
  have he : f = ∑ i, biproduct.π (D) i ≫ biproduct.ι (D) i ≫ f := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨r, hr⟩ := End.exists_smul_id_eq_of_surjective h (biproduct.ι (D) i ≫ f)
  rw [← hr, comp_smul, Category.comp_id]
  exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_range_self i))

/-- Maps into a finite sum of copies of E can be specified by their
contravariant action on Hom into E. -/
theorem existsUnique_leftComp_eq_of_biproduct
    (h : Function.Surjective (algebraMap R (End E))) (u : ((B) ⟶ E) →ₗ[R] (X ⟶ E)) :
    ∃! f : X ⟶ (B), leftComp R E f = u := by
  refine ⟨biproduct.lift (fun i ↦ u (biproduct.π (D) i)), ?_, fun f hf ↦ ?_⟩
  · apply LinearMap.ext_on (span_range_biproduct_π_eq_top (ι := ι) h)
    rintro _ ⟨i, rfl⟩
    exact biproduct.lift_π _ i
  · apply biproduct.hom_ext
    intro i
    rw [biproduct.lift_π]
    exact DFunLike.congr_fun hf _

/-- Split the idempotent on a sum of E induced by a section on Hom modules. -/
theorem exists_retract_bijective_leftComp
    [IsIdempotentComplete C] (h : Function.Surjective (algebraMap R (End E)))
    (f : X ⟶ (B)) (s : (X ⟶ E) →ₗ[R] ((B) ⟶ E))
    (hs : leftComp R E f ∘ₗ s = LinearMap.id) :
    ∃ (Y : C) (_ : Retract Y (B)) (g : X ⟶ Y), Function.Bijective (leftComp R E g) := by
  obtain ⟨p, hp, hu⟩ :=
    existsUnique_leftComp_eq_of_biproduct h (s ∘ₗ leftComp R E f)
  have he (b : (B) ⟶ E) : p ≫ b = s (f ≫ b) := DFunLike.congr_fun hp b
  have hf (a : X ⟶ E) : f ≫ s a = a := DFunLike.congr_fun hs a
  have hfp : f ≫ p = f := by
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, he, hf]
  have hid : p ≫ p = p := by
    apply hu
    apply LinearMap.ext
    intro b
    change (p ≫ p) ≫ b = s (f ≫ b)
    rw [Category.assoc, he (p ≫ b), ← Category.assoc, hfp]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split _ _ hid
  refine ⟨Y, ⟨i, r, hir⟩, f ≫ r, ?_, ?_⟩
  · intro a b hab
    change (f ≫ r) ≫ a = (f ≫ r) ≫ b at hab
    have hc (z : Y ⟶ E) : s ((f ≫ r) ≫ z) = r ≫ z := by
      rw [Category.assoc, ← he, ← hri, Category.assoc, ← Category.assoc i, hir, Category.id_comp]
    have hn := congrArg s hab
    rw [hc, hc] at hn
    simpa [← Category.assoc, hir] using congrArg (i ≫ ·) hn
  · intro a
    refine ⟨i ≫ s a, ?_⟩
    change (f ≫ r) ≫ i ≫ s a = a
    rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc, hfp, hf]

/-- Every finite projective Hom module is realized by precomposition with
a map to a retract of a finite biproduct. The module need not be free. -/
theorem exists_bijective_leftComp_of_finite_projective
    [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (h : Function.Surjective (algebraMap R (End E)))
    [Module.Finite R (X ⟶ E)] [Module.Projective R (X ⟶ E)] :
    ∃ (Y : C) (n : ℕ) (_ : Retract Y (⨁ fun _ : Fin n ↦ E)) (g : X ⟶ Y),
      Function.Bijective (leftComp R E g) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := X ⟶ E)
  have hf := surjective_leftComp_lift_of_span_eq_top v hv
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id hf
  obtain ⟨Y, a, g, hg⟩ := exists_retract_bijective_leftComp h _ s hs
  exact ⟨Y, n, a, g, hg⟩

end CategoryTheory.Linear
