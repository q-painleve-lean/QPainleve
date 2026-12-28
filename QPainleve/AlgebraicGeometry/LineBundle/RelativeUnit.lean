/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import QPainleve.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Relative units of two identifications with a line bundle

For two identifications `a` and `b`, the relative unit is the coefficient
of `b` in the trivialization given by `a`. Its order matters for inverse
sections, where the reciprocal unit acts.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {P Q : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Q]
    (a b c : P ≅ Q)

/-- The unit by which the second identification differs from the first. -/
def relativeUnit : Γ(X, ⊤)ˣ :=
  (unitsGlobalSectionsMulEquivAut Q).symm (Aut.of (a.symm ≪≫ b))

@[reassoc (attr := simp)]
theorem comp_globalSectionsSmul_relativeUnit :
    a.hom ≫ globalSectionsSmul Q ↑(relativeUnit a b) = b.hom :=
  by
    rw [relativeUnit, globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
    exact (a.hom_inv_id_assoc b.hom)

/-- Characterization by the two maps, without choosing local frames. -/
theorem relativeUnit_eq_iff (u : Γ(X, ⊤)ˣ) :
    relativeUnit a b = u ↔ a.hom ≫ globalSectionsSmul Q ↑u = b.hom := by
  refine ⟨fun h ↦ h ▸ comp_globalSectionsSmul_relativeUnit a b, fun h ↦ ?_⟩
  apply Units.ext
  apply globalSectionsSmul_injective Q
  rw [← cancel_epi a.hom, comp_globalSectionsSmul_relativeUnit, h]

@[simp] theorem relativeUnit_eq_one_iff : relativeUnit a b = 1 ↔ a = b := by
  rw [relativeUnit_eq_iff, Units.val_one, globalSectionsSmul_one, Category.comp_id]
  exact ⟨fun h ↦ Iso.ext h, fun h ↦ h ▸ rfl⟩

@[simp] theorem relativeUnit_self : relativeUnit a a = 1 :=
  (relativeUnit_eq_one_iff a a).mpr rfl

/-- Replacing the intermediate identification cancels from the product. -/
@[simp] theorem relativeUnit_mul : relativeUnit a b * relativeUnit b c = relativeUnit a c := by
  symm
  rw [relativeUnit_eq_iff, mul_comm, Units.val_mul, globalSectionsSmul_mul,
    comp_globalSectionsSmul_relativeUnit_assoc, comp_globalSectionsSmul_relativeUnit]

@[simp] theorem relativeUnit_inv : (relativeUnit a b)⁻¹ = relativeUnit b a :=
  inv_eq_of_mul_eq_one_right (by rw [relativeUnit_mul, relativeUnit_self])

/-- Inverse sections carry the reciprocal coefficient. -/
@[reassoc (attr := simp)]
theorem globalSectionsSmul_relativeUnit_comp_inv :
    globalSectionsSmul Q ↑(relativeUnit a b) ≫ b.inv = a.inv := by
  rw [← relativeUnit_inv b a]
  exact (inv_eq_of_hom_eq_comp_globalSectionsSmul b a _
    (comp_globalSectionsSmul_relativeUnit b a).symm).symm

/-- Simultaneous changes of source and target have no effect on a ratio. -/
theorem relativeUnit_congr {P' Q' : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Q']
    (s : P' ≅ P) (t : Q ≅ Q') :
    relativeUnit (s ≪≫ a ≪≫ t) (s ≪≫ b ≪≫ t) = relativeUnit a b := by
  rw [relativeUnit_eq_iff]
  simp only [Iso.trans_hom, Category.assoc, ← globalSectionsSmul_naturality,
    comp_globalSectionsSmul_relativeUnit_assoc]

@[simp] theorem relativeUnit_precomp {P' : X.Modules} (s : P' ≅ P) :
    relativeUnit (s ≪≫ a) (s ≪≫ b) = relativeUnit a b := by
  simpa only [Iso.trans_refl] using relativeUnit_congr a b s (Iso.refl Q)

@[simp] theorem relativeUnit_postcomp {Q' : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Q'] (t : Q ≅ Q') :
    relativeUnit (a ≪≫ t) (b ≪≫ t) = relativeUnit a b := by
  simpa only [Iso.refl_trans] using relativeUnit_congr a b (Iso.refl P) t

/-- Compute the ratio in any common frame. The first coefficient is
the denominator even though the inverse sections use the opposite ratio. -/
theorem relativeUnit_eq_div (s : Q ≅ P) (u v : Γ(X, ⊤)ˣ)
    (hu : s.hom ≫ a.hom = globalSectionsSmul Q ↑u)
    (hv : s.hom ≫ b.hom = globalSectionsSmul Q ↑v) :
    relativeUnit a b = v / u := by
  rw [relativeUnit_eq_iff, ← cancel_epi s.hom, ← Category.assoc, hu, hv,
    ← globalSectionsSmul_mul, ← Units.val_mul, div_mul_cancel]

/-- Pullback carries the old relative coefficient to the new one. -/
@[simp] theorem relativeUnit_pullback (f : Y ⟶ X) :
    relativeUnit ((pullback f).mapIso a) ((pullback f).mapIso b) =
      Units.map f.appTop.hom.toMonoidHom (relativeUnit a b) := by
  rw [relativeUnit_eq_iff, Functor.mapIso_hom, Functor.mapIso_hom]
  change _ ≫ globalSectionsSmul _ (f.appTop ↑(relativeUnit a b)) = _
  rw [← pullback_map_globalSectionsSmul, ← Functor.map_comp, comp_globalSectionsSmul_relativeUnit]

end AlgebraicGeometry.Scheme.Modules
