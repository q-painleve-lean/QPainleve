/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk
import TauCeti.Algebra.Homology.Ext.Basic
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Basic

/-!
# Ext out of a closed point

The stalk functor computes Ext from the skyscraper of a closed point to any quasi-coherent
module on a locally Noetherian scheme. The comparison uses the residue field itself as
source and respects postcomposition with arbitrary Yoneda classes.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {x : X} (hx : IsClosed ({x} : Set X))
  (M : X.Modules) [M.IsQuasicoherent]

include hx in
/-- Taking the stalk at a closed point preserves Ext from its residue field skyscraper. -/
theorem mapExt_linearStalkFunctor_bijective_skyscraperResidueField (n : ℕ) :
    Function.Bijective ((linearStalkFunctor x).mapExtAddHom.{u, u}
      (skyscraperResidueField x) M n) := by
  have := isFiniteType_skyscraperResidueField hx
  apply mapExt_linearStalkFunctor_bijective_of_specializes
  rw [stalkSupport_skyscraperResidueField, hx.closure_eq]
  simp [specializes_refl]

/-- Ext from a closed point is Ext from the residue field over the local ring. -/
def skyscraperResidueFieldExtAddEquiv (n : ℕ) :
    Ext.{u} (skyscraperResidueField x) M n ≃+
      Ext.{u} (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)))
        (ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)) n :=
  (AddEquiv.ofBijective _
    (mapExt_linearStalkFunctor_bijective_skyscraperResidueField hx M n)).trans
      (TauCeti.extAddEquivOfIso (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso
        (Iso.refl _) n)

/-- The comparison is the stalk map precomposed with the inverse residue field
identification. -/
@[simp]
theorem skyscraperResidueFieldExtAddEquiv_apply (n : ℕ)
    (a : Ext.{u} (skyscraperResidueField x) M n) :
    skyscraperResidueFieldExtAddEquiv hx M n a =
      (Ext.mk₀ (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso.inv).comp
        (a.mapExactFunctor (linearStalkFunctor x)) (zero_add n) := by
  unfold skyscraperResidueFieldExtAddEquiv
  erw [AddEquiv.trans_apply, TauCeti.extAddEquivOfIso_apply]
  simp only [AddEquiv.ofBijective_apply, Functor.mapExtAddHom_coe, Iso.refl_hom]
  erw [Ext.comp_mk₀_id]

variable {M} {N : X.Modules} [N.IsQuasicoherent]

/-- Postcomposition with a Yoneda class commutes with the closed point comparison. -/
theorem skyscraperResidueFieldExtAddEquiv_comp {i j k : ℕ}
    (a : Ext.{u} (skyscraperResidueField x) M i) (b : Ext.{u} M N j) (h : i + j = k) :
    skyscraperResidueFieldExtAddEquiv hx N k (a.comp b h) =
      (skyscraperResidueFieldExtAddEquiv hx M i a).comp
        (b.mapExactFunctor (linearStalkFunctor x)) h := by
  rw [skyscraperResidueFieldExtAddEquiv_apply, skyscraperResidueFieldExtAddEquiv_apply,
    Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add i) h (by simpa using h)).symm

/-- Postcomposition by a sheaf map acts through its linear map on stalks. -/
theorem skyscraperResidueFieldExtAddEquiv_comp_mk₀ {n : ℕ}
    (a : Ext.{u} (skyscraperResidueField x) M n) (f : M ⟶ N) :
    skyscraperResidueFieldExtAddEquiv hx N n (a.comp (Ext.mk₀ f) (add_zero n)) =
      (skyscraperResidueFieldExtAddEquiv hx M n a).comp
        (Ext.mk₀ (ModuleCat.ofHom (f.stalkₗ x))) (add_zero n) := by
  rw [skyscraperResidueFieldExtAddEquiv_comp, Ext.mapExactFunctor_mk₀]
  congr 2
  exact ModuleCat.hom_ext (linearStalkFunctor_map_hom x f)

end AlgebraicGeometry.Scheme.Modules
