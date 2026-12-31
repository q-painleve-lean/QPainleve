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

include p he in
/-- A semilinear action on a localization preserves and reflects membership
in a submodule exactly when its lift does so on the full preimage. -/
theorem comap_eq_iff_forall_mem_of_isLocalizedModule (V : Submodule S N) :
    V.comap G = V ↔ ∀ z, f (F z) ∈ V ↔ f z ∈ V := by
  rw [← (localized'gi S p f).u_injective.eq_iff, Submodule.ext_iff]
  change (∀ z, G (f z) ∈ V ↔ f z ∈ V) ↔ _
  simp only [he.eq]

variable (hs : ∀ P : Submodule R M, Set.MapsTo F P P → (saturation p).IsClosed P)

/-- When every invariant submodule is saturated, localization and inverse image
identify the two orders of invariant submodules. -/
noncomputable def invariantLocalizedOrderIso :
    {P : Submodule R M // Set.MapsTo F P P} ≃o {V : Submodule S N // Set.MapsTo G V V} where
  toFun P := ⟨(saturatedOrderIso S p f).symm ⟨P.val, hs _ P.property⟩, by
    rw [saturatedOrderIso_symm_apply, localized'_eq_span]
    exact mapsTo_span (he.mapsTo_image P.property)⟩
  invFun V := ⟨(saturatedOrderIso S p f V.val).val, by
    rw [coe_saturatedOrderIso_apply]
    exact he.mapsTo_preimage V.property⟩
  left_inv P := Subtype.ext (congrArg
    (fun Q : (saturation p : ClosureOperator (Submodule R M)).Closeds ↦ Q.val)
    ((saturatedOrderIso S p f).apply_symm_apply ⟨P.val, hs _ P.property⟩))
  right_inv V := Subtype.ext ((saturatedOrderIso S p f).symm_apply_apply V.val)
  map_rel_iff' {P Q} := (saturatedOrderIso S p f).symm.le_iff_le
    (x := ⟨P.val, hs _ P.property⟩) (y := ⟨Q.val, hs _ Q.property⟩)

@[simp]
theorem invariantLocalizedOrderIso_apply (P : {P : Submodule R M // Set.MapsTo F P P}) :
    (invariantLocalizedOrderIso p he hs P).val = P.val.localized' S p f :=
  saturatedOrderIso_symm_apply S p f ⟨P.val, hs _ P.property⟩

@[simp]
theorem invariantLocalizedOrderIso_symm_apply (V : {V : Submodule S N // Set.MapsTo G V V}) :
    ((invariantLocalizedOrderIso p he hs).symm V).val =
      (V.val.restrictScalars R).comap f :=
  coe_saturatedOrderIso_apply S p f V.val

end Submodule
