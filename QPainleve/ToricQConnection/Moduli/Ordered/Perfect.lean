/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Grade
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Flat
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Complex
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Derived

/-! # The diagonal complex of stable ordered modules over configurations

Primitivity propagates the ranks of the ordered flags to all integer
grades, even on a nontrivial configuration torsor. The local index
supplies finite bundle presentations without imposing surjectivity
on the degree-zero diagonal.
-/

public section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) (r : I → ℕ) [Fintype (Set.range v)]

variable (a : (∫ᶜ (configurationStack k o v d roots)) → ∀ ρ : Set.range v, {i // v i = ρ.val})
    (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val) (X : ∫ᶜ (configurationStack k o v d roots))
    (M : (rayDiagram k o v d roots s a).StableFibre
      (fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val)
      (fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (s ρ l).val) X)

include hv

/-- Flatness of the family, all integer and intermediate labels, and their
principal parts over the scheme of parameters. -/
theorem stableFibre_isFlatOver :
    M.obj.W.X.IsFlatOver (𝟙 X.base.left) ∧ ∀ l,
      IsFlatOver (Subobject.underlying.obj (M.obj.step l ())) (𝟙 X.base.left) ∧
      IsFlatOver (Limits.cokernel (M.obj.step l ()).arrow) (𝟙 X.base.left) := by
  refine (StableOrdered.forget.obj M).isFlatOver_of_localIndex M.property.index ?_
    (𝟙 ((baseScheme k o v d roots).obj X))
  intro ρ n
  exact isFlatOver_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp
    (rayDiagram_grade_rank k o v d roots s r a X (StableOrdered.forget.obj M)
      ρ (hv ρ) n)).choose

/-- On every quasi-compact test scheme, the diagonal complex is universally
quasi-isomorphic to a two-term complex of bundles of Euler rank one. -/
theorem stableFibre_exists_quasiIso_double_zero {T : Scheme} [CompactSpace T]
    (f : T ⟶ X.base.left) :
    ∃ (m : ℕ) (E F : T.Modules) (δ : E ⟶ F)
      (α : double δ ComplexShape.up_rel_zero_one ⟶
        ((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj
          (double (Subobject.quotientDiagonal (fun i ↦ filtration M.obj i 0))
            ComplexShape.up_rel_zero_one)),
      isVectorBundleOfRank T (m + 1) E ∧ isVectorBundleOfRank T m F ∧ QuasiIso α ∧
      ∀ {S : Scheme} (g : S ⟶ T),
        QuasiIso (((Modules.pullback g).mapHomologicalComplex (.up ℤ)).map α) := by
  obtain ⟨l, m, E, F, δ, α, hl, hm, hd, hα, hbc⟩ :=
    M.property.index.exists_quasiIso_double M.property.steps.antitone
      M.property.steps.iSup_eq_top (fun ρ ↦ rayDiagram_grade_rank k o v d roots s r a X
        (StableOrdered.forget.obj M) ρ (hv ρ)) 0 f
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hd
  exact ⟨m, E, F, δ, α, (show l = m + 1 by omega) ▸ hl, hm, hα, hbc⟩

/-- For arbitrary choices of the ray bounds the diagonal complex is perfect
and computes derived pullback without a further resolution. -/
theorem stableFibre_isPerfectComplex_and_isKFlat (c : Set.range v → ℤ) :
    let K := double (Subobject.quotientDiagonal (fun i ↦ filtration M.obj i (c i)))
      ComplexShape.up_rel_zero_one
    isPerfectComplex X.base.left K ∧ CochainComplex.IsKFlat K := by
  have hg := fun ρ ↦ rayDiagram_grade_rank k o v d roots s r a X
    (StableOrdered.forget.obj M) ρ (hv ρ)
  have hs := M.property.steps
  exact ⟨M.property.index.isPerfectComplex_double hs.antitone hs.iSup_eq_top hg c,
    M.property.index.isKFlat_double hs.antitone hs.iSup_eq_top c
      (fun i n _ ↦ isFlatOver_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp
        (hg i n)).choose)⟩

end QPainleve.ToricQConnection.configurationStack
