/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
import QPainleve.CategoryTheory.Triangulated.TStructure.MapBijective

/-! # Maps into the bottom cohomology of a complex -/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]

/-- Maps from a single object in the lowest possible degree of a complex
vanish exactly when maps to the cohomology in that degree vanish. -/
theorem subsingleton_hom_singleFunctor_iff_of_isGE (M : C) (K : DerivedCategory C)
    (a : ℤ) [K.IsGE a] :
    Subsingleton ((singleFunctor C a).obj M ⟶ K) ↔
      Subsingleton (M ⟶ (homologyFunctor C a).obj K) := by
  let L := (TStructure.t.truncLT (a + 1)).obj K
  have := TStructure.t.isGE_truncLT_obj K a (a + 1)
  have := TStructure.t.isLE_of_le L (a + 1 - 1) a
  have := isIso_homologyFunctor_map_truncLTι_app K (show a < a + 1 by lia)
  let e := L.isoSingleFunctorHomology a ≪≫ (singleFunctor C a).mapIso
    (asIso ((homologyFunctor C a).map ((TStructure.t.truncLTι (a + 1)).app K)))
  have hb := TStructure.t.bijective_postcomp_mor₁_of_isGE
    (TStructure.t.triangleLTGE_distinguished (a + 1) K) ((singleFunctor C a).obj M) a
    (by dsimp; infer_instance)
  exact (Equiv.ofBijective _ hb).symm.subsingleton_congr.trans
    (e.homToEquiv.subsingleton_congr.trans
      (Functor.FullyFaithful.ofFullyFaithful (singleFunctor C a)).homEquiv.symm.subsingleton_congr)

end DerivedCategory
