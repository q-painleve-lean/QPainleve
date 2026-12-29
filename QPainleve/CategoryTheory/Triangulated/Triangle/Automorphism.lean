/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.CategoryTheory.Triangulated.Triangle.Map

/-! # Automorphisms of a triangle and of its vertices -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- Action on the first and third vertices. -/
def outerAut (T : Triangle C) : Aut T →* Aut T.obj₁ × Aut T.obj₃ :=
  (π₁.mapAut T).prod (π₃.mapAut T)

@[simp] theorem outerAut_apply {T : Triangle C} (u : Aut T) :
    outerAut T u = (π₁.mapAut T u, π₃.mapAut T u) := by rfl

theorem mem_ker_outerAut_iff {T : Triangle C} (u : Aut T) :
    u ∈ (outerAut T).ker ↔
      u.asIso.hom.hom₁ = 𝟙 T.obj₁ ∧ u.asIso.hom.hom₃ = 𝟙 T.obj₃ := by
  rw [MonoidHom.mem_ker, outerAut_apply, ← Prod.mk_one_one, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨congrArg (fun v ↦ v.asIso.hom) h.1, congrArg (fun v ↦ v.asIso.hom) h.2⟩,
    fun h ↦ ⟨Aut.ext (Iso.ext h.1), Aut.ext (Iso.ext h.2)⟩⟩

variable [Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C] {T U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)

include hT hU in
/-- An isomorphism of connecting arrows lifts to an isomorphism of triangles. -/
theorem exists_iso_iff_comm₃ (a : T.obj₁ ≅ U.obj₁) (b : T.obj₃ ≅ U.obj₃) :
    (∃ e : T ≅ U, e.hom.hom₁ = a.hom ∧ e.hom.hom₃ = b.hom) ↔
      T.mor₃ ≫ a.hom⟦1⟧' = b.hom ≫ U.mor₃ := by
  constructor
  · rintro ⟨e, he, hf⟩
    rw [← he, ← hf, e.hom.comm₃]
  · intro h
    exact ⟨isoTriangleOfIso₁₃ _ _ hT hU a b h, by simp⟩

include hT in
/-- The image on the two ends is exactly the stabilizer of the connecting map. -/
theorem mem_range_outerAut_iff (p : Aut T.obj₁ × Aut T.obj₃) :
    p ∈ (outerAut T).range ↔ T.mor₃ ≫ p.1.asIso.hom⟦1⟧' = p.2.asIso.hom ≫ T.mor₃ := by
  rw [← exists_iso_iff_comm₃ hT hT p.1.asIso p.2.asIso]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.asIso, rfl, rfl⟩
  · rintro ⟨u, h₁, h₃⟩
    exact ⟨Aut.of u, Prod.ext (Aut.ext (Iso.ext h₁)) (Aut.ext (Iso.ext h₃))⟩

variable (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, g = 0)
    (hz : ∀ g : T.obj₁ ⟶ T.obj₃, g = 0)

/-- Under the two reverse vanishings every automorphism of the middle
term extends uniquely to the triangle. -/
def middleAutEquiv : Aut T ≃* Aut T.obj₂ :=
  MulEquiv.ofBijective (π₂.mapAut T) (by
    constructor
    · intro a b hab
      exact Aut.ext (Iso.ext (triangle_map_ext hT hT ho (congrArg (fun v ↦ v.asIso.hom) hab)))
    · intro a
      obtain ⟨f, hf, _⟩ := existsUnique_triangle_map hT hT ho a.asIso.hom (hz _)
      obtain ⟨g, hg, _⟩ := existsUnique_triangle_map hT hT ho a.asIso.inv (hz _)
      have hfg : f ≫ g = 𝟙 T := triangle_map_ext hT hT ho (by simp [hf, hg])
      have hgf : g ≫ f = 𝟙 T := triangle_map_ext hT hT ho (by simp [hf, hg])
      exact ⟨Aut.of ⟨f, g, hfg, hgf⟩, Aut.ext (Iso.ext hf)⟩)

@[simp] theorem middleAutEquiv_apply (u : Aut T) :
    middleAutEquiv hT ho hz u = π₂.mapAut T u := by rfl

@[simp] theorem middleAutEquiv_symm_hom₂ (u : Aut T.obj₂) :
    ((middleAutEquiv hT ho hz).symm u).asIso.hom.hom₂ = u.asIso.hom := by
  have h := (middleAutEquiv hT ho hz).apply_symm_apply u
  rw [middleAutEquiv_apply] at h
  exact congrArg (fun v ↦ v.asIso.hom) h

end CategoryTheory.Pretriangulated.Triangle
