/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Scalar

/-! # The unique member of a pencil through a rational point -/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {x : X} {M : X.Modules}

/-- In a pencil `s - c • b`, exactly one member passes through a rational point
off the zero locus of `b`. This uses neither properness nor a dimension
hypothesis on the space of global sections. -/
theorem existsUnique_mem_support_imageIdealSheaf_sub_smul
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [M.IsQuasicoherent] (e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk x)
    (s b : M ⟶ Modules.unit X) (hx : Function.Bijective (algebraMap R (X.residueField x)))
    (hb : x ∉ b.imageIdealSheaf.support) :
    ∃! c : R, x ∈ (s - c • b).imageIdealSheaf.support := by
  let := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  let d := (unitStalkLinearEquiv x).symm
  let v (f : M ⟶ Modules.unit X) : X.residueField x :=
    IsLocalRing.residue (X.presheaf.stalk x) (d (f.stalkₗ x (e 1)))
  have hb' : v b ≠ 0 := mt (b.mem_support_imageIdealSheaf_iff_residue_eq_zero e).mpr hb
  have he (c : R) : x ∈ (s - c • b).imageIdealSheaf.support ↔
      algebraMap R (X.residueField x) c = v s / v b := by
    rw [mem_support_imageIdealSheaf_iff_residue_eq_zero _ e, eq_div_iff hb']
    rw [stalkₗ_sub, stalkₗ_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      _root_.map_smul, smul_eq_mul, map_sub, map_mul, sub_eq_zero, eq_comm]
    rfl
  obtain ⟨c, hc⟩ := hx.surjective (v s / v b)
  exact ⟨c, (he c).mpr hc, fun y hy ↦ hx.injective (((he y).mp hy).trans hc.symm)⟩

variable {R : Type*}

/-- The common zero scheme of two sections is unchanged by subtracting
a multiple of one from the other. The source may have arbitrary rank. -/
theorem imageIdealSheaf_sub_smul_sup [Semiring R] [Linear R X.Modules] [M.IsQuasicoherent]
    (s b : M ⟶ Modules.unit X) (c : R) :
    (s - c • b).imageIdealSheaf ⊔ b.imageIdealSheaf =
      s.imageIdealSheaf ⊔ b.imageIdealSheaf := by
  apply eq_of_forall_ge_iff
  intro I
  simp only [sup_le_iff, imageIdealSheaf_le_iff]
  constructor
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨⟨f + c • g, ?_⟩, g, hg⟩
    erw [Preadditive.add_comp, Linear.smul_comp, hf, hg]
    exact sub_add_cancel s (c • b)
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨⟨f - c • g, ?_⟩, g, hg⟩
    erw [Preadditive.sub_comp, Linear.smul_comp, hf, hg]

/-- Members of a pencil with parameters differing by a unit intersect
scheme-theoretically in the base locus. -/
theorem imageIdealSheaf_sub_smul_sup_sub_smul [Ring R] [Linear R X.Modules]
    [M.IsQuasicoherent]
    (s b : M ⟶ Modules.unit X) {c d : R} (h : IsUnit (d - c)) :
    (s - c • b).imageIdealSheaf ⊔ (s - d • b).imageIdealSheaf =
      s.imageIdealSheaf ⊔ b.imageIdealSheaf := by
  rw [← imageIdealSheaf_sub_smul_sup s b d]
  apply eq_of_forall_ge_iff
  intro I
  rw [sup_comm (s - d • b).imageIdealSheaf]
  simp only [sup_le_iff, imageIdealSheaf_le_iff]
  constructor
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨⟨(↑(h.unit⁻¹) : R) • (f - g), ?_⟩, g, hg⟩
    erw [Linear.smul_comp, Preadditive.sub_comp, hf, hg]
    change (↑(h.unit⁻¹) : R) • ((s - c • b) - (s - d • b)) = b
    rw [sub_sub_sub_cancel_left,
      ← sub_smul, smul_smul, h.val_inv_mul, one_smul]
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨⟨g + (d - c) • f, ?_⟩, g, hg⟩
    erw [Preadditive.add_comp, Linear.smul_comp, hf, hg]
    change s - d • b + (d - c) • b = s - c • b
    rw [sub_smul, sub_add_sub_cancel]

end AlgebraicGeometry.Scheme.Modules.Hom
