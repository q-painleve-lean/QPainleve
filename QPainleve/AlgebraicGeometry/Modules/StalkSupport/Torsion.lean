/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Specialization
public import QPainleve.Algebra.Module.Torsion.Free
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Torsion in stalks from vanishing at the generic point -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) [M.IsQuasicoherent]

/-- On an integral scheme, a quasi-coherent module vanishing at the generic
point has torsion stalks everywhere. -/
theorem isTorsion_stalk_of_subsingleton_stalk_genericPoint
    (h : Subsingleton (M.presheaf.stalk (genericPoint X))) (x : X) :
    Module.IsTorsion (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  intro t
  obtain ⟨V, hx, s, rfl⟩ := M.presheaf.exists_germ_eq t
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let i : U ⟶ V := homOfLE hUV
  let m := M.presheaf.map i.op s
  rw [← M.presheaf.germ_res_apply i x hxU]
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  let y : U := ⟨genericPoint X, hη⟩
  have := M.isLocalizedModule_germₗ y hU
  obtain ⟨r, hr⟩ := IsLocalizedModule.exists_of_eq (S := (hU.primeIdealOf y).asIdeal.primeCompl)
    (f := M.germₗ y)
    (show M.germₗ y m = M.germₗ y 0 from h.elim _ _)
  have hn : X.presheaf.germ U x hxU r.val ≠ 0 := by
    rw [← map_zero (X.presheaf.germ U x hxU).hom, ne_eq,
      (germ_injective_of_isIntegral X x hxU).eq_iff]
    exact fun he ↦ r.property (he ▸ Ideal.zero_mem _)
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
  rw [smul_zero] at hr
  change X.presheaf.germ U x hxU r.val • M.presheaf.germ U x hxU m = 0
  rw [← M.germ_smul, show r.val • m = 0 from hr, map_zero]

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
