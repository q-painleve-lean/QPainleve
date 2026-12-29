/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Specialization
public import QPainleve.Algebra.Module.Torsion.Free
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Torsion in stalks from vanishing at the generic point -/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) [M.IsQuasicoherent]

/-- On an integral scheme, a quasi-coherent module vanishing at the generic
point has torsion stalks everywhere. -/
theorem isTorsion_stalk_of_subsingleton_stalk_genericPoint
    (h : Subsingleton (M.presheaf.stalk (genericPoint X))) (x : X) :
    Module.IsTorsion (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  let η : U := ⟨genericPoint X, hη⟩
  have ht : Module.IsTorsion Γ(X, U) Γ(M, U) := by
    have : Nonempty U := ⟨η⟩
    have := IsIntegral.component_integral U
    let := M.moduleSectionStalk η
    have := M.isLocalizedModule_germₗ η hU
    intro m
    obtain ⟨r, hr, hm⟩ := (IsLocalizedModule.subsingleton_iff
      (hU.primeIdealOf η).asIdeal.primeCompl (M.germₗ η)).mp h m
    exact ⟨⟨r, (hU.primeIdealOf η).asIdeal.primeCompl_le_nonZeroDivisors hr⟩, hm⟩
  let y : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have := hU.isLocalization_stalk y
  have := M.isLocalizedModule_germₗ y hU
  exact ht.of_isLocalizedModule (hU.primeIdealOf y).asIdeal.primeCompl (M.germₗ y)

/-- Having a zero stalk anywhere on an integral scheme forces all stalks
of a quasi-coherent module to be torsion. -/
theorem isTorsion_stalk_of_stalkSupport_ne_univ (h : M.stalkSupport ≠ Set.univ) (x : X) :
    Module.IsTorsion (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  refine isTorsion_stalk_of_subsingleton_stalk_genericPoint M ?_ x
  rw [← not_nontrivial_iff_subsingleton, ← mem_stalkSupport]
  exact fun hη ↦ h (Set.eq_univ_of_forall fun y ↦
    M.stableUnderSpecialization_stalkSupport (genericPoint_specializes y) hη)

/-- A quasi-coherent module torsion-free at all closed points on a
quasi-compact integral scheme is either zero or supported everywhere. -/
theorem isZero_iff_stalkSupport_ne_univ_of_isTorsionFree [CompactSpace X]
    (ht : ∀ x : X, IsClosed ({x} : Set X) →
      Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    CategoryTheory.Limits.IsZero M ↔ M.stalkSupport ≠ Set.univ := by
  rw [isZero_iff_forall_subsingleton_stalk_of_isClosed]
  constructor
  · intro h he
    obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
    exact not_nontrivial_iff_subsingleton.mpr (h x hx)
      (mem_stalkSupport.mp (he.symm ▸ Set.mem_univ x))
  · intro h x hx
    have := ht x hx
    exact (M.isTorsion_stalk_of_stalkSupport_ne_univ h x).subsingleton

end AlgebraicGeometry.Scheme.Modules
