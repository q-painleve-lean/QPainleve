/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
import TauCeti.Algebra.Module.Torsion.Basic

/-! # Torsion in relative quotients of projective lattices -/

public section

namespace TauCeti.ProjectiveLattice

/-- Two lattices span the same localized module, so their relative quotient is
torsion with respect to the denominators. No inclusion of lattices is required. -/
theorem _root_.Submonoid.isTorsion'_relQuotient {B K V : Type*}
    [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
    (T : Submonoid B) [IsLocalization T K] (L L' : ProjectiveLattice B K V) :
    Module.IsTorsion' (RelQuotient L L') T := by
  obtain ⟨s, hs, h⟩ := exists_smul_mem T L L'
  exact (Submodule.isTorsion'_quotient_iff _ _).mpr fun x ↦ ⟨s, hs, h x x.property⟩

end TauCeti.ProjectiveLattice
