/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Span

/-! # Extending a submodule from an affine open

A submodule over an affine open extends to a quasi-coherent submodule.
The quotient has no support away from the closure of its support on the open.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (S : Submodule Γ(X, U) Γ(M, U))

private theorem exists_mono_restrict_range_eq (hU : IsAffineOpen U) :
    ∃ (F : U.toScheme.Modules) (_ : F.IsQuasicoherent) (i : F ⟶ M.restrict U.ι) (_ : Mono i),
      ∀ s, s ∈ Set.range (i.app ⊤) ↔ (M.restrictAppTopIso U).hom s ∈ S := by
  have : IsAffine U.toScheme := hU
  let T : Submodule Γ(U.toScheme, ⊤) Γ(M.restrict U.ι, ⊤) :=
    { carrier := (M.restrictAppTopIso U).hom ⁻¹' S
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        rw [Set.mem_preimage, map_add]
        exact S.add_mem ha hb
      smul_mem' := by
        intro r s hs
        rw [Set.mem_preimage, restrictAppTopIso_hom, ConcreteCategory.comp_apply,
          smul_restrictAppIso_hom_apply, map_smul]
        rw [Set.mem_preimage, restrictAppTopIso_hom, ConcreteCategory.comp_apply] at hs
        exact S.smul_mem _ hs }
  let D := AffineSubmoduleData.ofGlobalSections (M := M.restrict U.ι) (T : Set _)
  refine ⟨D.sheaf, inferInstance, D.ι, inferInstance, fun s ↦ ?_⟩
  rw [D.range_ι_app, AffineSubmoduleData.sections_ofGlobalSections_top, Submodule.span_eq]
  rfl

/-- A submodule of the sections on an affine open extends with quotient
supported on the closure of the locus where the original inclusion
is not an isomorphism. -/
theorem exists_mono_range_appₗ_eq_of_isAffineOpen (hU : IsAffineOpen U) [QuasiCompact U.ι] :
    ∃ (N : X.Modules) (_ : N.IsQuasicoherent) (i : N ⟶ M) (_ : Mono i),
      LinearMap.range (i.appₗ U) = S ∧
        (cokernel i).stalkSupport ⊆ closure ((U : Set X) ∩ (cokernel i).stalkSupport) := by
  obtain ⟨F, _, f, _, hf⟩ := exists_mono_restrict_range_eq M S hU
  obtain ⟨N, _, i, _, e, he, hi⟩ := exists_mono_restrict_iso_of_isQuasicoherent U.ι f
  refine ⟨N, inferInstance, i, inferInstance, ?_, ?_⟩
  · have h (s : Γ(N.restrict U.ι, ⊤)) :
        (M.restrictAppTopIso U).hom (f.app ⊤ (e.hom.app ⊤ s)) =
          i.app U ((N.restrictAppTopIso U).hom s) := by
      have hh := restrictFunctor_map_app_restrictAppTopIso_hom i U
      rw [he] at hh
      exact ConcreteCategory.congr_hom hh s
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (N.restrictAppTopIso U).hom).2 y
      rw [Hom.appₗ_apply, ← h, ← hf]
      exact ⟨_, rfl⟩
    · intro hx
      obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (M.restrictAppTopIso U).hom).2 x
      obtain ⟨y, hy⟩ := (hf z).mpr hx
      obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2 y
      exact ⟨_, (Hom.appₗ_apply i U _).trans ((h s).symm.trans (congrArg _ hy))⟩
  · let V : X.Opens := ⟨(closure ((U : Set X) ∩ (cokernel i).stalkSupport))ᶜ,
      isClosed_closure.isOpen_compl⟩
    let j := (U.ι ⁻¹ᵁ V).ι
    have hj : IsIso ((restrictFunctor (j ≫ U.ι)).map i) := by
      rw [isIso_restrictFunctor_map_iff_disjoint_stalkSupport_cokernel]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, rfl⟩ hx
      exact x.property (subset_closure ⟨x.val.property, hx⟩)
    have hji := (NatIso.isIso_map_iff (restrictFunctorComp j U.ι) i).mp hj
    rw [Functor.comp_map, he, Functor.map_comp, isIso_comp_left_iff] at hji
    have hV := (isIso_restrictFunctor_map_iff_disjoint_stalkSupport_cokernel V.ι i).mp
      (hi V hji)
    rw [Scheme.Opens.range_ι] at hV
    exact fun x hx ↦ by_contra fun h ↦ Set.disjoint_left.mp hV h hx

end AlgebraicGeometry.Scheme.Modules
