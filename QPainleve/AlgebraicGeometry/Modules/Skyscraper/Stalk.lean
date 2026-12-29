/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-! # The residue field skyscraper and its stalk -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

/-- The residue field skyscraper is the direct image of the unit on the spectrum of
the residue field. -/
theorem nonempty_pushforward_unit_iso_skyscraperResidueField :
    Nonempty ((Modules.pushforward (X.fromSpecResidueField x)).obj
      (Modules.unit (Spec (X.residueField x))) ≅ skyscraperResidueField x) := by
  have h := Hom.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton
    (X.fromSpecResidueField x) (default : Spec (X.residueField x))
  rwa [fromSpecResidueField_apply] at h

/-- The residue field skyscraper is quasi-coherent at an arbitrary point. -/
instance isQuasicoherent_skyscraperResidueField :
    (skyscraperResidueField x).IsQuasicoherent := by
  obtain ⟨i⟩ := nonempty_pushforward_unit_iso_skyscraperResidueField x
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso i
    (Modules.isQuasicoherent_pushforward _ _)

variable {x} in
/-- At a closed point the residue field skyscraper is of finite type. -/
theorem isFiniteType_skyscraperResidueField (hx : IsClosed ({x} : Set X)) :
    (skyscraperResidueField x).IsFiniteType := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  obtain ⟨i⟩ := nonempty_pushforward_unit_iso_skyscraperResidueField x
  exact SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) i

variable {x} {y : X}

/-- At any specialization of the point, global sections of the skyscraper map
bijectively to the stalk. -/
theorem bijective_germ_skyscraperResidueField (h : x ⤳ y) :
    Function.Bijective ((skyscraperResidueField x).presheaf.germ ⊤ y trivial) := by
  let F := (skyscraperResidueField x).presheaf
  constructor
  · intro s t e
    obtain ⟨U, hy, i, j, hij⟩ := F.germ_eq y trivial trivial s t e
    rw [Subsingleton.elim j i] at hij
    exact (skyscraperResidueField_map_bijective x i (h.mem_open U.isOpen hy)).1 hij
  · intro m
    obtain ⟨U, hy, s, rfl⟩ := F.exists_germ_eq m
    let i : U ⟶ ⊤ := homOfLE le_top
    obtain ⟨t, rfl⟩ := (skyscraperResidueField_map_bijective x i (h.mem_open U.isOpen hy)).2 s
    exact ⟨t, (F.germ_res_apply i y hy t).symm⟩

/-- The stalk at a specialization has underlying additive group the residue field. -/
def skyscraperResidueFieldStalkAddEquiv (h : x ⤳ y) :
    (skyscraperResidueField x).presheaf.stalk y ≃+ X.residueField x :=
  (AddEquiv.ofBijective ((skyscraperResidueField x).presheaf.germ ⊤ y trivial).hom
    (bijective_germ_skyscraperResidueField h)).symm.trans
      (skyscraperResidueFieldEquiv x (U := ⊤) trivial)

@[simp]
theorem skyscraperResidueFieldStalkAddEquiv_germ (h : x ⤳ y) {U : X.Opens} (hy : y ∈ U)
    (s : Γ(skyscraperResidueField x, U)) :
    skyscraperResidueFieldStalkAddEquiv h ((skyscraperResidueField x).presheaf.germ U y hy s) =
      skyscraperResidueFieldEquiv x (h.mem_open U.isOpen hy) s := by
  let i : U ⟶ ⊤ := homOfLE le_top
  obtain ⟨t, rfl⟩ := (skyscraperResidueField_map_bijective x i (h.mem_open U.isOpen hy)).2 s
  rw [TopCat.Presheaf.germ_res_apply, skyscraperResidueFieldEquiv_map]
  exact congrArg (skyscraperResidueFieldEquiv x (U := ⊤) trivial)
    ((AddEquiv.ofBijective _ (bijective_germ_skyscraperResidueField h)).symm_apply_apply t)

/-- The stalk support of a residue field skyscraper is the closure of its point. -/
@[simp]
theorem stalkSupport_skyscraperResidueField (x : X) :
    (skyscraperResidueField x).stalkSupport = closure ({x} : Set X) := by
  ext y
  rw [Modules.mem_stalkSupport, ← specializes_iff_mem_closure]
  exact ⟨fun h ↦ by
    by_contra hn
    exact (not_nontrivial_iff_subsingleton.mpr
      (subsingleton_stalk_skyscraperResidueField hn)) h,
    fun h ↦ (skyscraperResidueFieldStalkAddEquiv h).toEquiv.nontrivial_congr.mpr inferInstance⟩

/-- At the point itself the stalk identifies linearly with the residue field of the
local ring. -/
def skyscraperResidueFieldStalkLinearEquiv (x : X) :
    (skyscraperResidueField x).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      IsLocalRing.ResidueField (X.presheaf.stalk x) := by
  refine (skyscraperResidueFieldStalkAddEquiv (specializes_refl x)).toLinearEquiv ?_
  intro r m
  obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq r
  let i : U ⟶ ⊤ := homOfLE le_top
  obtain ⟨s, rfl⟩ := (bijective_germ_skyscraperResidueField (specializes_refl x)).2 m
  rw [← TopCat.Presheaf.germ_res_apply _ i x hx, ← Modules.germ_smul,
    skyscraperResidueFieldStalkAddEquiv_germ, skyscraperResidueFieldStalkAddEquiv_germ,
    skyscraperResidueFieldEquiv_smul]
  rfl

@[simp]
theorem skyscraperResidueFieldStalkLinearEquiv_germ {U : X.Opens} (hx : x ∈ U)
    (s : Γ(skyscraperResidueField x, U)) :
    skyscraperResidueFieldStalkLinearEquiv x ((skyscraperResidueField x).presheaf.germ U x hx s) =
      skyscraperResidueFieldEquiv x hx s :=
  skyscraperResidueFieldStalkAddEquiv_germ (specializes_refl x) hx s

end AlgebraicGeometry.Scheme
