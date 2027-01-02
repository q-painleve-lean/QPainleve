/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic

/-! # Torsion in relative quotients of projective lattices -/

public section

namespace TauCeti.ProjectiveLattice

/-- Any subquotient modulo a submodule spanning the localized module is
torsion with respect to the denominators. -/
theorem _root_.Submodule.isTorsion'_subquotient_of_span_eq_top {B K V : Type*}
    [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
    (T : Submonoid B) [IsLocalization T K] {P Q : Submodule B V}
    (hQ : Submodule.span K (Q : Set V) = ⊤) :
    Module.IsTorsion' (P.Subquotient Q) T :=
  (Submodule.isTorsion'_quotient_iff _ _).mpr fun x ↦
    (Submodule.span_eq_top_iff_forall_exists_smul_mem (F := K) T).mp hQ x.val

/-- Two lattices span the same localized module, so their relative quotient is
torsion with respect to the denominators. No inclusion of lattices is required. -/
theorem _root_.Submonoid.isTorsion'_relQuotient {B K V : Type*}
    [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
    (T : Submonoid B) [IsLocalization T K] (L L' : ProjectiveLattice B K V) :
    Module.IsTorsion' (RelQuotient L L') T :=
  Submodule.isTorsion'_subquotient_of_span_eq_top T L'.span_eq_top

end TauCeti.ProjectiveLattice
