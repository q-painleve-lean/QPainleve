/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Acyclic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

/-! # Exact functors on bounded above complexes in an adapted class -/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ S : ShortComplex C, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (hF : ∀ S : ShortComplex C, S.ShortExact → P S.X₂ → P S.X₃ → (S.map F).ShortExact)
    {K : CochainComplex C ℤ}

include hP in
/-- Cycles of a bounded above acyclic complex lie in any class containing
its terms and closed under kernels of epimorphisms. -/
theorem Acyclic.prop_cycles_of_isStrictlyLE (b : ℤ) [K.IsStrictlyLE b] (hK : K.Acyclic)
    (hKP : ∀ n, P (K.X n)) (n : ℤ) : P (K.cycles n) := by
  have hz (i : ℤ) (hi : b < i) : P (K.cycles i) := by
    have h := K.isZero_of_isStrictlyLE b i hi
    exact P.prop_of_iso (h.iso (h.of_mono (K.iCycles i))) (hKP i)
  induction n using Int.inductionOn' (b := b + 1) with
  | zero => exact hz _ (by lia)
  | succ i hi _ => exact hz _ (by lia)
  | pred i _ ih =>
    exact hP _ (K.shortExact_mk_iCycles_toCycles (i - 1) i (by simp) (hK _)) (hKP _) ih

include hP hF in
/-- An additive functor exact on a class closed under kernels of epimorphisms
preserves acyclicity of bounded above complexes in that class. -/
theorem Acyclic.map_of_shortExact_of_isStrictlyLE (b : ℤ) [K.IsStrictlyLE b] (hK : K.Acyclic)
    (hKP : ∀ n, P (K.X n)) : ((F.mapHomologicalComplex _).obj K).Acyclic := by
  intro n
  have hS (i j : ℤ) (h : i + 1 = j) :=
    hF _ (K.shortExact_mk_iCycles_toCycles i j (by simpa using h) (hK _))
      (hKP i) (hK.prop_cycles_of_isStrictlyLE P hP b hKP j)
  have : Epi (F.map (K.toCycles (n - 1) n)) := (hS (n - 1) n (by lia)).epi_g
  have : Mono (F.map (K.iCycles (n + 1))) := (hS (n + 1) (n + 1 + 1) rfl).mono_f
  exact mapHomologicalComplex_obj_exactAt_of_exact_map F K (CochainComplex.prev ℤ n)
    (CochainComplex.next ℤ n) (hS n (n + 1) rfl).exact

open CochainComplex

include hP hF in
/-- If the class is also closed under binary products, mapping cones give
preservation of quasi-isomorphisms between bounded above complexes in the class. -/
theorem _root_.CategoryTheory.Functor.quasiIso_map_of_shortExact_of_isStrictlyLE
    [P.IsClosedUnderBinaryProducts] {L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (a b : ℤ) [K.IsStrictlyLE a] [L.IsStrictlyLE b]
    (hK : ∀ i, P (K.X i)) (hL : ∀ i, P (L.X i)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  have := isStrictlyLE_mappingCone φ a b (max a b)
  have hc : ∀ i, P ((mappingCone φ).X i) := fun i ↦
    P.prop_of_iso (homotopyCofiber.XIsoBiprod φ i (i + 1) rfl).symm
      (P.prop_biprod_of_isClosedUnderBinaryProducts (hK _) (hL _))
  have h := (quasiIso_iff_acyclic_mappingCone φ).mp inferInstance
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (h.map_of_shortExact_of_isStrictlyLE F P hP hF (max a b) hc n).of_iso
    (mappingCone.mapHomologicalComplexIso φ F)

end HomologicalComplex
