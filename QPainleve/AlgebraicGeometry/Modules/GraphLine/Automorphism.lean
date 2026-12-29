/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Endomorphism
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence

/-! # Automorphisms of a graph line and pullback of scalars -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} {f : X ⟶ S}

variable {M : X.Modules} (h : f.graphLineProperty (Core.mk M))

/-- Automorphisms of a graph line are base units acting by scalar
multiplication. No presentation by a section occurs in the map. -/
def graphLineAutMulEquiv : Γ(S, ⊤)ˣ ≃* Aut M :=
  (Units.mapEquiv (graphLineEndRingEquiv h).toMulEquiv).trans (Aut.unitsEndEquivAut M)

@[simp] theorem graphLineAutMulEquiv_apply_hom (r : Γ(S, ⊤)ˣ) :
    (graphLineAutMulEquiv h r).asIso.hom = globalSectionsSmul M (f.appTop r) := by
  change (graphLineEndRingEquiv h r).asHom = _
  rw [graphLineEndRingEquiv_apply]

@[simp] theorem graphLineAutMulEquiv_apply_inv (r : Γ(S, ⊤)ˣ) :
    (graphLineAutMulEquiv h r).asIso.inv = globalSectionsSmul M (f.appTop ↑r⁻¹) := by
  change (graphLineEndRingEquiv h ↑r⁻¹).asHom = _
  rw [graphLineEndRingEquiv_apply]

@[simp] theorem globalSectionsSmul_graphLineAutMulEquiv_symm (a : Aut M) :
    globalSectionsSmul M (f.appTop ↑((graphLineAutMulEquiv h).symm a)) = a.asIso.hom := by
  rw [← graphLineAutMulEquiv_apply_hom h, MulEquiv.apply_symm_apply]

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}

/-- Endomorphisms pull back by applying the ring map of the base. -/
theorem graphLineEndRingEquiv_pullback (H : IsPullback p q f g) (r : Γ(S, ⊤)) :
    graphLineEndRingEquiv (M := (pullback p).obj M) (H.graphLineProperty_pullback h)
        (g.appTop r) = (pullback p).mapEnd M (graphLineEndRingEquiv h r) := by
  apply End.ext
  rw [graphLineEndRingEquiv_apply, graphLineEndRingEquiv_apply, Functor.mapEnd_apply_asHom]
  exact (H.toCommSq.pullback_map_globalSectionsSmul M r).symm

/-- The pullback of an automorphism is multiplication by the restricted unit. -/
theorem graphLineAutMulEquiv_pullback (H : IsPullback p q f g) (r : Γ(S, ⊤)ˣ) :
    graphLineAutMulEquiv (M := (pullback p).obj M) (H.graphLineProperty_pullback h)
        (Units.map g.appTop.hom.toMonoidHom r) =
      (pullback p).mapAut M (graphLineAutMulEquiv h r) := by
  apply Aut.ext
  apply Iso.ext
  rw [graphLineAutMulEquiv_apply_hom, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    graphLineAutMulEquiv_apply_hom]
  exact (H.toCommSq.pullback_map_globalSectionsSmul M r).symm

end AlgebraicGeometry.Scheme.Hom
