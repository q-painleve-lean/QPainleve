/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Saturation

/-! # Invariant submodules under localization -/

public section

namespace Submodule

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {τ : S →+* S}
    {F : M → M} {G : N →ₛₗ[τ] N} (p : Submonoid R)
    [IsLocalization p S] [IsLocalizedModule p f] (he : Function.Semiconj f F G)

variable (hs : ∀ P : Submodule R M, Set.MapsTo F P P → (saturation p).IsClosed P)

/-- When every invariant submodule is saturated, localization and inverse image
identify the two orders of invariant submodules. -/
noncomputable def invariantLocalizedOrderIso :
    {P : Submodule R M // Set.MapsTo F P P} ≃o {V : Submodule S N // Set.MapsTo G V V} where
  toFun P := ⟨P.val.localized' S p f, by
    rw [localized'_eq_span]
    exact mapsTo_span (he.mapsTo_image P.prop)⟩
  invFun V := ⟨(V.val.restrictScalars R).comap f, he.mapsTo_preimage V.prop⟩
  left_inv P := Subtype.ext ((comap_localized' S p f P.val).trans
    ((saturation p).isClosed_iff.mp (hs P.val P.prop)))
  right_inv V := Subtype.ext ((localized'gi S p f).l_u_eq V.val)
  map_rel_iff' := by
    intro P Q
    change P.val.localized' S p f ≤ Q.val.localized' S p f ↔ P.val ≤ Q.val
    rw [(localized'gi S p f).gc]
    have hc : saturation p Q.val = Q.val := (saturation p).isClosed_iff.mp (hs _ Q.prop)
    simp only [comap_localized', hc]

@[simp]
theorem invariantLocalizedOrderIso_apply (P : {P : Submodule R M // Set.MapsTo F P P}) :
    (invariantLocalizedOrderIso p he hs P).val = P.val.localized' S p f := by rfl

@[simp]
theorem invariantLocalizedOrderIso_symm_apply (V : {V : Submodule S N // Set.MapsTo G V V}) :
    ((invariantLocalizedOrderIso p he hs).symm V).val =
      (V.val.restrictScalars R).comap f := by rfl

end Submodule
