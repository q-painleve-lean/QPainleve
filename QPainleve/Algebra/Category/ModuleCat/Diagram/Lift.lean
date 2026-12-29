/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Stability
public import QPainleve.Algebra.Homology.ShortComplex.ModuleCat.Index
import QPainleve.Algebra.Category.ModuleCat.Diagram.Edge
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Realizing the diagonal on an invariant submodule

With finite ambient defects and finite cokernel on the chosen diagonal, the
largest lift gives an exact sequence with finite gluing defects. Every
edge through which all maps to the common vertex act has an injective
quotient edge. Finite defects on any such edge pass to both diagrams.
-/

public section

open CategoryTheory.Limits
open LinearMap Submodule

universe u

namespace CategoryTheory.Functor

variable {J K ι : Type*} [Category* J] [Field K] {w : J} {j : ι → J}
    (X : J ⥤ ModuleCat.{u} K) (p : ∀ i, j i ⟶ w)

local notation "P" => (fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i))))
local notation "G" Y:arg => (gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map Y (p i)))

/-- Realize an invariant subspace by a short exact sequence of diagrams.
The two gluing indices are the induced diagonal index and the residual
index. Both gluing defects are finite on each side. Along every edge
through which all maps to the common vertex act, the quotient edge is
injective, and finite edge defects give additivity of its index. -/
theorem exists_shortExact_of_invariant
    [hker : FiniteDimensional K (ker (G X))]
    [hcok : FiniteDimensional K ((ι → X.obj w) ⧸ range (G X))]
    (hq : ∀ i, Function.Injective (X.map (p i)).hom)
    (hp : ∀ i (a : j i ⟶ w), ∃ g : w ⟶ w, X.map a = X.map (p i) ≫ X.map g)
    (S : Submodule K (X.obj w))
    (hv : ∀ g : w ⟶ w, S ∈ Module.End.invtSubmodule (X.map g).hom)
    [FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))] :
    ∃ (Y Z : J ⥤ ModuleCat.{u} K) (i : Y ⟶ X) (π : X ⟶ Z) (h : i ≫ π = 0),
      (ShortComplex.mk i π h).ShortExact ∧ range (i.app w).hom = S ∧
      (∀ (U : J ⥤ ModuleCat.{u} K) (g : U ⟶ X),
        (∃ f : U ⟶ Y, f ≫ i = g) ↔ range (g.app w).hom ≤ S) ∧
      FiniteDimensional K (ker (G Y)) ∧ FiniteDimensional K ((ι → Y.obj w) ⧸ range (G Y)) ∧
      FiniteDimensional K (ker (G Z)) ∧ FiniteDimensional K ((ι → Z.obj w) ⧸ range (G Z)) ∧
      (G Y).index = diagonalIndex P S ∧ (G Z).index = (G X).index - diagonalIndex P S ∧
      ∀ (k l : J) (a : k ⟶ l), (∀ b : k ⟶ w, ∃ c : l ⟶ w, X.map b = X.map a ≫ X.map c) →
        range (i.app k).hom = (range (i.app l).hom).comap (X.map a).hom ∧
        Function.Injective (Z.map a).hom ∧
        (FiniteDimensional K (ker (X.map a).hom) →
          FiniteDimensional K (X.obj l ⧸ range (X.map a).hom) →
          FiniteDimensional K (ker (Y.map a).hom) ∧
          FiniteDimensional K (Y.obj l ⧸ range (Y.map a).hom) ∧
          FiniteDimensional K (Z.obj l ⧸ range (Z.map a).hom) ∧
          (X.map a).hom.index = (Y.map a).hom.index + (Z.map a).hom.index) := by
  obtain ⟨Y, i, hi, he, hs, -, hmax⟩ := (X.invariant_iff_exists_saturated_subdiagram S).mp hv
  have := (Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hq)).mp hker
  have := finiteDimensional_ker_pi_mkQ_comap P S.injective_subtype
  let T := ShortComplex.cokernelSequence i
  have ht : T.ShortExact := TauCeti.cokernelSequence_shortExact i
  let E := evaluation J (ModuleCat.{u} K)
  have hu (k : J) := ht.map_of_exact (E.obj k)
  have (k : J) : Mono (i.app k) := (hu k).mono_f
  have (l : ι) : Mono (X.map (p l)) := (ModuleCat.mono_iff_injective _).mpr (hq l)
  obtain ⟨hfin, hy⟩ :=
    X.finite_iff_and_index_gluingDifference_eq_diagonalIndex_of_saturated p i
      (fun l ↦ (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac (i.naturality (p l))))
      (fun l ↦ hs _ _ (p l) (hp l)) S he
  obtain ⟨hk, hc⟩ := hfin.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨-, hz, hf, ha⟩ :=
    ShortComplex.finiteDimensional_and_index_gluingDifference_of_shortExact
      (M := fun l ↦ E.obj (j l)) (W := E.obj w) (fun l ↦ E.map (p l))
      T (hu w) (fun l ↦ hu (j l)) hker hcok
  refine ⟨Y, _, i, _, cokernel.condition i, ht, he, hmax, hk, hc, hf.mp hc, hz, hy, ?_, ?_⟩
  · rw [← hy, eq_sub_iff_add_eq']
    exact (ha hc).symm
  · intro k l a hd
    have h := (ht.injective_map_iff_range_app_eq_comap a).mpr (hs k l a hd)
    have hf' : FiniteDimensional K (ker (T.X₃.map a).hom) := by
      rw [ker_eq_bot.mpr h]
      infer_instance
    exact ⟨hs k l a hd, h, fun hk' hc' ↦
      T.finiteDimensional_and_index_app_of_finiteDimensional_ker
        (E.map a) (hu l) (hu k) hk' hc' hf'⟩

end CategoryTheory.Functor
