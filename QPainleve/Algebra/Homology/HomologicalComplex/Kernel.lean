/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.ShortComplex.LeftHomology

/-!
# Comparing first kernels across extension by zero

A comparison to a complex indexed by the natural numbers is often given
after extension by zero to the integers. To compute degree zero after
applying a zero-preserving functor, only a quasi-isomorphism in that degree
after applying the functor is needed.
-/

public noncomputable section

open CategoryTheory Limits ComplexShape

namespace CochainComplex

variable {C D : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] [Category* D]
  [HasZeroMorphisms D] [CategoryTheory.CategoryWithHomology D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {P : CochainComplex C ℤ} {K : CochainComplex C ℕ}

/-- Compare first kernels when the incoming differential vanishes after applying
`F` and the comparison induces an isomorphism in degree zero there. -/
def kernelMapIsoOfQuasiIsoAtZero
    (f : P ⟶ K.extend embeddingUpNat)
    [QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map f) 0]
    (hP : F.map (P.d (-1) 0) = 0) :
    kernel (F.map (P.d 0 1)) ≅ kernel (F.map (K.d 0 1)) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let L : CochainComplex C ℤ := K.extend embeddingUpNat
  have hL : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have := (quasiIsoAt_iff' (G.map f) (-1) 0 1 (by simp) (by simp)).mp inferInstance
  let a := kernel.map (F.map (P.d 0 1)) (F.map (L.d 0 1)) (F.map (f.f 0))
    (F.map (f.f 1)) (by rw [← F.map_comp, ← f.comm, F.map_comp])
  have : IsIso a :=
    ShortComplex.isIso_kernel_map_of_quasiIso_of_f_eq_zero
      ((HomologicalComplex.shortComplexFunctor' D (.up ℤ) (-1) 0 1).map (G.map f))
      hP
      (by change F.map (L.d (-1) 0) = 0; rw [hL, F.map_zero])
  refine asIso a ≪≫ kernel.mapIso _ _
    (F.mapIso (K.extendXIso embeddingUpNat (embeddingUpNat_f 0)))
    (F.mapIso (K.extendXIso embeddingUpNat (embeddingUpNat_f 1))) ?_
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, ← F.map_comp]
  exact F.congr_map
    (K.extend_d_comp_extendXIso_hom embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1))

variable (f : P ⟶ K.extend embeddingUpNat)
  [QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map f) 0] (hP : F.map (P.d (-1) 0) = 0)

@[reassoc (attr := simp)]
theorem kernelMapIsoOfQuasiIsoAtZero_hom_ι :
    (kernelMapIsoOfQuasiIsoAtZero F f hP).hom ≫ kernel.ι _ =
      kernel.ι _ ≫ F.map (f.f 0 ≫ (K.extendXIso embeddingUpNat (embeddingUpNat_f 0)).hom) := by
  simp [kernelMapIsoOfQuasiIsoAtZero]

end CochainComplex
