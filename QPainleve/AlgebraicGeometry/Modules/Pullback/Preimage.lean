/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change on an identified inverse image

Write sections over a named open of the new scheme, identified with
the preimage of an affine open. Its sections are obtained by extension
of the base ring, without adjoining functions on the open as scalars.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X) (M : X.Modules)
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {U : X.Opens} {V : Y.Opens} (e : g ⁻¹ᵁ U = V)

local notation "N" => Functor.obj (pullback g) M

/-- Pull sections to a specified inverse image, linearly over the old base. -/
def pullbackSectionsBaseLinearOfEq :
    letI := sectionsBaseModule R M U
    letI := sectionsBaseModule S N V
    letI := Module.compHom Γ(N, V) (algebraMap R S)
    Γ(M, U) →ₗ[R] Γ(N, V) := by
  subst V
  let := sectionsBaseModule R M U
  let := sectionsBaseModule S N (g ⁻¹ᵁ U)
  let := Module.compHom Γ(N, g ⁻¹ᵁ U) (algebraMap R S)
  have := isScalarTower_sectionsBaseModule R M U
  have := isScalarTower_sectionsBaseModule S N (g ⁻¹ᵁ U)
  have := IsScalarTower.of_compHom R S Γ(N, g ⁻¹ᵁ U)
  exact g.pullbackSectionsBaseLinear M U C

@[simp] theorem pullbackSectionsBaseLinearOfEq_apply (x : Γ(M, U)) :
    g.pullbackSectionsBaseLinearOfEq M C e x = g.pullbackSectionsLE M U V e.ge x := by
  subst V
  simp only [pullbackSectionsBaseLinearOfEq, pullbackSectionsBaseLinear_apply,
    pullbackSectionsLE_self]

variable (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [M.IsQuasicoherent]

/-- Quasi-coherent sections over an affine open commute with arbitrary
base change to the identified inverse image. -/
theorem isBaseChange_pullbackSectionsBaseLinearOfEq (hU : IsAffineOpen U) :
    letI := sectionsBaseModule R M U
    letI := sectionsBaseModule S N V
    letI := Module.compHom Γ(N, V) (algebraMap R S)
    letI := IsScalarTower.of_compHom R S Γ(N, V)
    IsBaseChange S (g.pullbackSectionsBaseLinearOfEq M H.toCommSq e) := by
  subst V
  let := sectionsBaseModule R M U
  let := sectionsBaseModule S N (g ⁻¹ᵁ U)
  let := Module.compHom Γ(N, g ⁻¹ᵁ U) (algebraMap R S)
  have := isScalarTower_sectionsBaseModule R M U
  have := isScalarTower_sectionsBaseModule S N (g ⁻¹ᵁ U)
  have := IsScalarTower.of_compHom R S Γ(N, g ⁻¹ᵁ U)
  exact g.isBaseChange_pullbackSections M U H hU

include H in
/-- Pullbacks of sections generate already over the new base ring. -/
theorem span_range_pullbackSectionsLE_of_isPullback (hU : IsAffineOpen U) :
    letI := sectionsBaseModule S N V
    Submodule.span S (Set.range (g.pullbackSectionsLE M U V e.ge)) = ⊤ := by
  let := sectionsBaseModule R M U
  let := sectionsBaseModule S N V
  let := Module.compHom Γ(N, V) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(N, V)
  have hs := (g.isBaseChange_pullbackSectionsBaseLinearOfEq M e H hU).span_range_eq_top
  simpa only [show ⇑(g.pullbackSectionsBaseLinearOfEq M H.toCommSq e) = _ from
    funext (g.pullbackSectionsBaseLinearOfEq_apply M H.toCommSq e)] using hs

end AlgebraicGeometry.Scheme.Hom
