/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.RingTheory.AdicCompletion.Finite

/-! # Separated submodules of projectives over a localization -/

public section

open Module Submodule

namespace Submodule.FG

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {P : Submodule R M} (hP : P.FG)

include hP

/-- Inside a projective over an injective localization of a separated
ring, every finite submodule over the original ring is separated.
Clear the denominators of the generators after embedding into a free
module. Neither a domain nor a Noetherian ring is required. -/
theorem isHausdorff_of_projective_localization (I : Ideal R) [IsHausdorff I R]
    (T : Submonoid R) [IsLocalization T A] [FaithfulSMul R A] [Projective A M] :
    IsHausdorff I P := by
  obtain ⟨i, hi⟩ := projective_def.mp (inferInstance : Projective A M)
  let f := i.restrictScalars R
  let b := Finsupp.basisSingleOne (R := A) (ι := M)
  obtain ⟨r, hr, h⟩ := (hP.map f).exists_smul_mem_span_range_basis T b
  let Q := span R (Set.range b)
  have : Module.Free R Q :=
    Module.Free.of_basis (Basis.span (b.linearIndependent.restrict_scalars' R))
  have := IsHausdorff.of_free I Q
  let g : P →ₗ[R] Q := (r • (f.comp P.subtype)).codRestrict Q fun x ↦
    h _ ⟨x, x.property, rfl⟩
  refine IsHausdorff.of_injective I (N := Q) g fun x y hxy ↦ Subtype.ext (hi.injective ?_)
  apply (IsLocalization.map_units A (⟨r, hr⟩ : T)).smul_left_cancel.mp
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  exact congrArg Subtype.val hxy

end Submodule.FG
