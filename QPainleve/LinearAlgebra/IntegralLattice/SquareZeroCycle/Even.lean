/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient

/-!
# Evenness of the reduced orthogonal lattice of a square-zero cycle

If every vector in the cycle orthogonal complement `M^⊥` of a square-zero cycle `C` has even
self-pairing in the ambient integral lattice `L`, then the reduced orthogonal lattice
`R = M^⊥ / ℤδ` inside `L.isotropicQuotient C.nullClass` is even.

## Main declarations

* `TauCeti.IntegralLattice.SquareZeroCycle.isEven_restrict_isotropicQuotientOrthogonal`:
  evenness of `R = M^⊥ / ℤδ` from evenness of the self-pairing on `M^⊥`.
-/

public section

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-- If every vector in `C.cycleOrthogonal` has even self-pairing in `L`, then the reduced
orthogonal lattice `R = M^⊥ / ℤδ` inside `L.isotropicQuotient C.nullClass` is even. -/
theorem isEven_restrict_isotropicQuotientOrthogonal
    (heven : ∀ x ∈ C.cycleOrthogonal, Even (L.integralForm x x)) :
    ((L.isotropicQuotient C.nullClass).restrict C.isotropicQuotientOrthogonal).IsEven := by
  let E := L.isotropicQuotient C.nullClass
  let R := C.isotropicQuotientOrthogonal
  refine (isEven_iff_of_integralForm_equiv (E.restrict R)
    (E.integralForm.restrict R) (E.restrictCarrierEquiv R)
    (fun x ↦ E.integralForm_restrictCarrierEquiv R x x)).mpr fun y ↦ ?_
  have hy : y.val ∈ Submodule.map (L.isotropicQuotientMap C.nullClass)
      (C.cycleOrthogonal.submoduleOf (L.integralForm.orthogonal (ℤ ∙ C.nullClass))) :=
    C.isotropicQuotientOrthogonal_eq_map ▸ y.property
  rcases hy with ⟨⟨x, hxP⟩, hxK, hxy⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, ← hxy,
    L.integralForm_restrictRadicalQuotientMap]
  exact heven x hxK

end TauCeti.IntegralLattice.SquareZeroCycle
