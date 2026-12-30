/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.SingleHomology

/-! # K-projectivity of single complexes -/

public section

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] (P : C) [Projective P] (i : ℤ)

instance CochainComplex.isKProjective_singleFunctor_obj :
    ((CochainComplex.singleFunctor C i).obj P).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ i
