/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation

/-! # Saturation under a semilinear endomorphism -/

public section

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {σ : R →+* R} {F : M →ₛₗ[σ] M} {s : Submonoid R} {P : Submodule R M}

/-- If the scalar endomorphism contracts no proper ideal meeting the denominators
into itself, a submodule fixed under inverse image is saturated as soon as its
saturation is finitely generated. Indeed the ideal of common denominators
is itself preserved by contraction. -/
theorem isClosed_saturation_of_comap_eq (hs : ∀ r ∈ s, ∃ t ∈ s, σ r ∣ t)
    (hi : ∀ I : Ideal R, I.comap σ ≤ I → (∃ r ∈ s, r ∈ I) → I = ⊤)
    (hp : P.comap F = P) (hfg : (saturation s P).FG) : (saturation s).IsClosed P := by
  have hm : Set.MapsTo F P P := show P ≤ P.comap F from hp.ge
  obtain ⟨r, hr, h⟩ := hfg.exists_smul_mem_of_le_saturation (M := s) le_rfl
  rw [(saturation s).isClosed_iff]
  refine le_antisymm ?_ ((saturation s).le_closure P)
  rw [← colon_eq_top_iff_le]
  apply hi _ _ ⟨r, hr, mem_colon.mpr h⟩
  intro a ha
  refine mem_colon.mpr fun x hx ↦ ?_
  have hx' := map_mem_saturation_of_dvd F (P := P) (P₂ := P) (fun _ h ↦ hm h) hs hx
  have he := mem_colon.mp (Ideal.mem_comap.mp ha) (F x) hx'
  rw [← map_smulₛₗ, ← mem_comap, hp] at he
  exact he

end Submodule
