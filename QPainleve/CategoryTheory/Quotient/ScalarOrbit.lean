/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
import TauCeti.CategoryTheory.EpiMono
public import QPainleve.CategoryTheory.Functor.MapIso
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Quotienting morphisms by a group of natural automorphisms -/

public noncomputable section

open CategoryTheory CategoryTheory.Quotient

namespace MonoidHom

variable {C D G : Type*} [Category* C] [Category* D] [Group G]
    (s : G →* Aut (𝟭 C))

local notation "a" g:arg X:arg => NatTrans.app (Iso.hom (Aut.asIso (s g))) X

/-- Two morphisms differ by the action of a single group element on the target.
Naturality allows the same element to act on the source. -/
def scalarOrbit : HomRel C := fun {_ Y} f k ↦ ∃ g, f ≫ a g Y = k

local notation "R" => scalarOrbit s

/-- Pointwise criterion for two arrows to lie in the same scalar orbit. -/
theorem scalarOrbit_iff {X Y : C} (f k : X ⟶ Y) :
    (R) f k ↔ ∃ g, f ≫ a g Y = k := Iff.rfl

local notation "Q" => Quotient.functor (R)

instance : Congruence (R) where
  equivalence := by
    intro X Y
    let := MulAction.compHom (X ⟶ Y)
      ((Aut.toEnd (X := Y)).comp ((((evaluation C C).obj Y).mapAut (𝟭 C)).comp s))
    let r := MulAction.orbitRel G (X ⟶ Y)
    exact ⟨r.iseqv.refl, fun h ↦ r.iseqv.symm h, fun h k ↦ r.iseqv.trans k h⟩
  comp_left := by
    rintro X Y Z k f f' ⟨g, rfl⟩
    exact ⟨g, Category.assoc _ _ _⟩
  comp_right := by
    rintro X Y Z f f' k ⟨g, rfl⟩
    exact ⟨g, by
      rw [Category.assoc, Category.assoc]
      exact congrArg (f ≫ ·) ((s g).asIso.hom.naturality k)⟩

/-- The quotient kills every specified automorphism. -/
@[simp] theorem functor_map_scalarOrbit (g : G) (X : C) :
    (Q).map (a g X) = 𝟙 _ := by
  exact (CategoryTheory.Quotient.sound (r := R) (f₂ := 𝟙 X) ⟨g⁻¹, by simp⟩).trans ((Q).map_id X)

/-- Only the prescribed subgroup of automorphisms becomes trivial. -/
theorem functor_map_eq_id_iff_scalarOrbit {X : C} (f : X ⟶ X) :
    (Q).map f = 𝟙 _ ↔ ∃ g, a g X = f := by
  rw [← (Q).map_id X, eq_comm, functor_map_eq_iff]
  simp [scalarOrbit]

/-- A functor identifies scalar orbits precisely when it kills scalar automorphisms. -/
theorem respects_scalarOrbit_iff (F : C ⥤ D) :
    (∀ X Y (f k : X ⟶ Y), (R) f k → F.map f = F.map k) ↔
      ∀ g X, F.map (a g X) = 𝟙 _ := by
  constructor
  · intro h g X
    exact (h X X _ (𝟙 X) ⟨g⁻¹, by simp⟩).trans (F.map_id X)
  · rintro h X Y f k ⟨g, rfl⟩
    rw [Functor.map_comp, h]
    exact (Category.comp_id _).symm

/-- Every functor killing the action factors uniquely through the quotient. -/
theorem existsUnique_lift_scalarOrbit_iff (F : C ⥤ D) :
    (∃! H : Quotient (R) ⥤ D, (Q) ⋙ H = F) ↔
      ∀ g X, F.map (a g X) = 𝟙 _ := by
  constructor
  · rintro ⟨H, rfl, _⟩ g X
    rw [Functor.comp_map, functor_map_scalarOrbit, H.map_id]
    rfl
  · intro h
    have H := (respects_scalarOrbit_iff s F).mpr h
    exact ⟨lift _ F H, lift_spec _ _ _, fun K ↦ lift_unique _ F H K⟩

/-- Precomposition is fully faithful by the general quotient construction.
Its essential image consists exactly of functors killing the action. -/
theorem mem_essImage_whiskeringLeft_scalarOrbit_iff (F : C ⥤ D) :
    ((Functor.whiskeringLeft _ _ D).obj (Q)).essImage F ↔
      ∀ g X, F.map (a g X) = 𝟙 _ := by
  constructor
  · rintro ⟨H, ⟨e⟩⟩ g X
    apply (cancel_epi (e.hom.app X)).mp
    have he := e.hom.naturality (a g X)
    change H.map ((Q).map (a g X)) ≫ e.hom.app X = e.hom.app X ≫ F.map (a g X) at he
    rw [functor_map_scalarOrbit, H.map_id, Category.id_comp] at he
    exact he.symm.trans (Category.comp_id _).symm
  · intro h
    obtain ⟨H, e, _⟩ := (existsUnique_lift_scalarOrbit_iff s F).mpr h
    exact ⟨H, ⟨eqToIso e⟩⟩

/-- An inverse modulo scalars already gives an inverse in the original category. -/
instance : (Q).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    obtain ⟨k, hk⟩ := (Q).map_surjective (inv ((Q).map f))
    have hi {Z : C} (u : Z ⟶ Z) (hu : (Q).map u = 𝟙 _) : IsIso u := by
      obtain ⟨g, rfl⟩ := (functor_map_eq_id_iff_scalarOrbit s u).mp hu
      infer_instance
    have hfk := hi (f ≫ k) (by rw [Functor.map_comp, hk, IsIso.hom_inv_id])
    have hkf := hi (k ≫ f) (by rw [Functor.map_comp, hk, IsIso.inv_hom_id])
    exact IsIso.of_isIso_comp_of_isIso_comp hkf hfk

/-- Image of the natural action at a fixed object. -/
def scalarSubgroup (X : C) : Subgroup (Aut X) :=
  ((((evaluation C C).obj X).mapAut (𝟭 C)).comp s).range

theorem scalarSubgroup_def (X : C) :
    s.scalarSubgroup X = ((((evaluation C C).obj X).mapAut (𝟭 C)).comp s).range := (rfl)

local notation "H" X:arg => scalarSubgroup s X

theorem mem_scalarSubgroup_iff {X : C} (z : Aut X) :
    z ∈ H X ↔ ∃ g, a g X = z.asIso.hom := by
  exact exists_congr fun g ↦ ⟨fun h ↦ congrArg (fun z ↦ (Aut.asIso z).hom) h,
    fun h ↦ Aut.ext (Iso.ext h)⟩

/-- The kernel on automorphisms is the image of the action at that object. -/
theorem ker_mapAut_scalarOrbit (X : C) :
    ((Q).mapAut X).ker = H X := by
  ext e
  rw [MonoidHom.mem_ker, mem_scalarSubgroup_iff, ← functor_map_eq_id_iff_scalarOrbit]
  exact ⟨fun h ↦ congrArg (fun z ↦ (Aut.asIso z).hom) h, fun h ↦ Aut.ext (Iso.ext h)⟩

instance normal_scalarOrbit (X : C) : (H X).Normal := by
  rw [← ker_mapAut_scalarOrbit]
  infer_instance

/-- The automorphism group after rigidification, including any automorphisms
outside the scalar subgroup. -/
def scalarOrbitAutEquiv (X : C) : (Aut X ⧸ (H X)) ≃* Aut ((Q).obj X) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_mapAut_scalarOrbit s X).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((Q).mapAut_surjective X))

@[simp] theorem scalarOrbitAutEquiv_mk (X : C) (g : Aut X) :
    scalarOrbitAutEquiv s X (QuotientGroup.mk g) = (Q).mapAut X g := by rfl

@[simp] theorem scalarOrbitAutEquiv_symm_mapAut (X : C) (g : Aut X) :
    (scalarOrbitAutEquiv s X).symm ((Q).mapAut X g) = QuotientGroup.mk g :=
  (scalarOrbitAutEquiv s X).symm_apply_apply (QuotientGroup.mk g)

end MonoidHom
