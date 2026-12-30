/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear

/-! # The residue field skyscraper and its stalk -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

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

/-- Along a specialization the stalk identification is semilinear for the map
from the local ring of the special point to that of the general point. -/
@[simp] theorem skyscraperResidueFieldStalkAddEquiv_smul (h : x ⤳ y)
    (r : X.presheaf.stalk y) (m : (skyscraperResidueField x).presheaf.stalk y) :
    skyscraperResidueFieldStalkAddEquiv h (r • m) =
      X.presheaf.stalkSpecializes h r • skyscraperResidueFieldStalkAddEquiv h m := by
  obtain ⟨U, hy, r, rfl⟩ := X.presheaf.exists_germ_eq r
  let i : U ⟶ ⊤ := homOfLE le_top
  obtain ⟨s, rfl⟩ := (bijective_germ_skyscraperResidueField h).2 m
  rw [← TopCat.Presheaf.germ_res_apply _ i y hy, ← Modules.germ_smul,
    skyscraperResidueFieldStalkAddEquiv_germ, skyscraperResidueFieldStalkAddEquiv_germ,
    skyscraperResidueFieldEquiv_smul, ← ConcreteCategory.comp_apply,
    TopCat.Presheaf.germ_stalkSpecializes]
  rfl

namespace Modules

open IsLocalRing

variable {p q : X}

/-- A scalar surviving at a generalization acts invertibly on its skyscraper stalk. -/
theorem isIso_smul_stalk_skyscraperResidueField (h : p ⤳ q)
    (r : X.presheaf.stalk q)
    (hr : X.presheaf.stalkSpecializes h r ∉ maximalIdeal (X.presheaf.stalk p)) :
    IsIso (r • 𝟙 ((linearStalkFunctor q).obj (skyscraperResidueField p))) := by
  let e := skyscraperResidueFieldStalkAddEquiv h
  let a : X.residueField p := IsLocalRing.residue _ (X.presheaf.stalkSpecializes h r)
  have ha : IsUnit a := isUnit_iff_ne_zero.mpr (mt (residue_eq_zero_iff _).mp hr)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun m : (skyscraperResidueField p).presheaf.stalk q ↦ r • m)
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  suffices (e ∘ fun m ↦ r • m) = (fun b ↦ a • b) ∘ e by
    rw [this]
    exact ha.smul_bijective.comp e.bijective
  funext m
  change e (r • m) = a * e m
  exact skyscraperResidueFieldStalkAddEquiv_smul h r m

end Modules

/-- At the point itself the stalk identifies linearly with the residue field of the
local ring. -/
def skyscraperResidueFieldStalkLinearEquiv (x : X) :
    (skyscraperResidueField x).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      IsLocalRing.ResidueField (X.presheaf.stalk x) := by
  refine (skyscraperResidueFieldStalkAddEquiv (specializes_refl x)).toLinearEquiv ?_
  intro r m
  rw [skyscraperResidueFieldStalkAddEquiv_smul, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

@[simp]
theorem skyscraperResidueFieldStalkLinearEquiv_germ {U : X.Opens} (hx : x ∈ U)
    (s : Γ(skyscraperResidueField x, U)) :
    skyscraperResidueFieldStalkLinearEquiv x ((skyscraperResidueField x).presheaf.germ U x hx s) =
      skyscraperResidueFieldEquiv x hx s :=
  skyscraperResidueFieldStalkAddEquiv_germ (specializes_refl x) hx s

end AlgebraicGeometry.Scheme
