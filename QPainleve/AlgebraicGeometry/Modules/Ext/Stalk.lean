/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Affine
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Ext
public import QPainleve.AlgebraicGeometry.Modules.Restriction.LinearStalk
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType

/-! # Computing Ext at a point of a scheme -/

public section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Whether a stalk computes Ext can be tested after restriction to an open immersion
containing the support of the source. -/
theorem mapExt_linearStalkFunctor_bijective_iff_restrict
    (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) (M N : X.Modules)
    (hM : M.stalkSupport ⊆ Set.range f) (n : ℕ) :
    Function.Bijective ((linearStalkFunctor (f y)).mapExtAddHom.{u, u} M N n) ↔
      Function.Bijective ((linearStalkFunctor y).mapExtAddHom.{u, u}
        (M.restrict f) (N.restrict f) n) := by
  let G := ModuleCat.restrictScalars.{u} (inv (f.stalkMap y)).hom
  have : G.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
    (asIso (f.stalkMap y)).symm.commRingCatIsoToRingEquiv
  have h := Functor.mapExt_bijective_iff_of_natIso.{u, u} (restrictLinearStalkNatIso f y) M N n
  rw [Functor.mapExtAddHom_comp.{u, u, u}, Functor.mapExtAddHom_comp.{u, u, u}] at h
  have hG := G.mapExt_bijective_of_preservesProjectiveObjects.{u, u}
    ((linearStalkFunctor (f y)).obj M) ((linearStalkFunctor (f y)).obj N) n
  exact (hG.of_comp_iff' _).symm.trans (h.symm.trans
    (Function.Bijective.of_comp_iff
      ((linearStalkFunctor y).mapExtAddHom.{u, u} (M.restrict f) (N.restrict f) n)
      (mapExt_restrictFunctor_bijective_of_stalkSupport_subset f M N hM n)))

/-- If the finite type source is supported on generalizations of a point, the stalk at that
point computes all Ext groups between the two quasi-coherent modules. -/
theorem mapExt_linearStalkFunctor_bijective_of_specializes
    [IsLocallyNoetherian X] (x : X) (M N : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    [N.IsQuasicoherent] (h : ∀ q ∈ M.stalkSupport, q ⤳ x) (n : ℕ) :
    Function.Bijective ((linearStalkFunctor x).mapExtAddHom.{u, u} M N n) := by
  obtain ⟨R, f, hf, ⟨p, rfl⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have := isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion f)
  have hs : M.stalkSupport ⊆ Set.range f := fun q hq ↦
    (h q hq).mem_open f.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
  apply (mapExt_linearStalkFunctor_bijective_iff_restrict f p M N hs n).mpr
  have := isQuasicoherent_restrictFunctor f M
  have := isQuasicoherent_restrictFunctor f N
  refine mapExt_linearStalkFunctor_bijective_of_spec p _ _ (fun q hq ↦ ?_) n
  exact f.isOpenEmbedding.isInducing.specializes_iff.mp
    (h _ (mem_stalkSupport.mpr
      ((restrictStalkAddEquiv f M q).toEquiv.nontrivial_congr.mp (mem_stalkSupport.mp hq))))

end AlgebraicGeometry.Scheme.Modules
