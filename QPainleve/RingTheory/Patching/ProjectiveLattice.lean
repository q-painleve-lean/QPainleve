/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Patching.FiniteProjective.Basic
-- Unfold the two comparison maps as scalar extensions of the projections.
import all TauCeti.RingTheory.Patching.Data
import QPainleve.RingTheory.Patching.Preimage
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Patching projective lattices without choosing coordinates

The ambient module on the open side of a glueing pair need only be finite
projective. A lattice on the other side descends by taking the preimage
under the given base change map. No choice of basis is required.
-/

public noncomputable section

open LinearMap Submodule

namespace TauCeti

universe u

variable {A B K D V W : Type u} [CommRing A] [CommRing B] [CommRing K] [CommRing D]
    [Algebra A B] [Algebra A K] [Algebra A D] [Algebra B D] [Algebra K D]
    [IsScalarTower A B D] [IsScalarTower A K D]
    [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    [AddCommGroup W] [Module B W] [Module K W] [Module D W]
    [IsScalarTower B D W] [IsScalarTower K D W]
    {f : V →ₗ[K] W}

/-- Patch an embedded module on the left of an exact square to a finite
projective module on the right. The image of the resulting lattice spans
the specified submodule, and membership is tested on the overlap. -/
theorem ExactSquare.exists_projectiveLattice [Module.Finite K V] [Module.Projective K V]
    (h : ExactSquare A B K D) (hs : UniversalPatching A B K D)
    (hc : ExactSquare.CoversMaximal A B K) (hf : IsBaseChange D f)
    (L : Submodule B W) [Module.Finite B L] [Module.Projective B L]
    (hL : IsBaseChange D L.subtype) :
    ∃ P : ProjectiveLattice A K V, (∀ x, x ∈ P ↔ f x ∈ L) ∧ span B (f '' P) = L := by
  let := Module.compHom L (algebraMap A B)
  have := IsScalarTower.of_compHom A B L
  let E : PatchingData A B K D :=
    { left := L
      right := V
      transition := hL.equiv.trans hf.equiv.symm }
  have he (x : L × V) : x ∈ E.sections ↔ x.1.val = f x.2 := by
    rw [PatchingData.mem_sections_iff]
    change hL.equiv.trans hf.equiv.symm _ = _ ↔ _
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, IsBaseChange.equiv_tmul,
      IsBaseChange.equiv_tmul, one_smul, one_smul]
    rfl
  let g : E.sections →ₗ[A] V := snd A L V ∘ₗ E.sections.subtype
  have hg : Function.Injective g := by
    intro x y hxy
    exact E.sections_ext (Subtype.ext (((he _).mp x.property).trans
      ((congrArg f hxy).trans ((he _).mp y.property).symm))) hxy
  have hm (x : V) : x ∈ range g ↔ f x ∈ L := by
    constructor
    · rintro ⟨z, rfl⟩
      exact (he _).mp z.property ▸ z.val.1.property
    · exact fun hx ↦ ⟨⟨(⟨f x, hx⟩, x), (he _).mpr rfl⟩, rfl⟩
  have : Module.Finite A E.sections := h.finite_sections hs
  have : Module.Projective A E.sections := h.projective_sections hs hc E
  have hg' : IsBaseChange K g := by
    rw [IsBaseChange.iff_liftBaseChange_bijective]
    exact h.bijective_compareRight hs
  let p : E.sections →ₗ[A] L := fst A L V ∘ₗ E.sections.subtype
  have hp : IsBaseChange B p := by
    rw [IsBaseChange.iff_liftBaseChange_bijective]
    exact h.bijective_compareLeft hs
  let P : ProjectiveLattice A K V :=
    ⟨range g, Submodule.fg_range g, .of_equiv (LinearEquiv.ofInjective g hg), hg'.span_range_eq_top⟩
  have hi : f '' (P : Set V) = L.subtype '' Set.range p := by
    change f '' Set.range g = _
    rw [← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun x ↦ ((he _).mp x.property).symm)
  refine ⟨P, hm, ?_⟩
  rw [hi, ← Submodule.map_span, hp.span_range_eq_top, Submodule.map_top, range_subtype]

namespace ExactSquare

variable (h : ExactSquare A B K D) (hs : UniversalPatching A B K D)
    (hc : CoversMaximal A B K) (S : Submonoid A) [IsLocalization S K]
    (hf : IsBaseChange D f)

include h S hf in
/-- In a patching square, extension of a spanning submodule reflects
membership. Neither the submodule nor the ambient module needs to be finite projective. -/
theorem mem_span_image_iff (P : Submodule A V) (hP : span K (P : Set V) = ⊤) (x : V) :
    f x ∈ span B (f '' P) ↔ x ∈ P := by
  have hp := P.isBaseChange_subtype_of_span_eq_top S hP
  simpa only [Set.range_comp, Submodule.range_subtype, ← LinearMap.coe_range] using
    (h.symm.mem_range_iff_mem_span hp hf x).symm

variable [IsLocalization (Algebra.algebraMapSubmonoid B S) D]
    [Module.Finite K V] [Module.Projective K V] [FaithfulSMul B D]

/-- Lattices in a finite projective module correspond, in order, to
lattices in its scalar extension on the overlap. -/
def projectiveLatticeOrderIso :
    ProjectiveLattice A K V ≃o ProjectiveLattice B D W := by
  let := Module.compHom W (algebraMap A B)
  have := IsScalarTower.of_compHom A B W
  have := IsScalarTower.to₁₃₄ A B D W
  have := IsScalarTower.to₁₂₄ A K D W
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (ProjectiveLattice.baseChange B S hf) fun P Q ↦ ⟨?_, ProjectiveLattice.baseChange_mono S hf⟩)
    ?_
  · intro hl x hx
    apply (h.mem_span_image_iff S hf Q.toSubmodule Q.span_eq_top x).mp
    rw [ProjectiveLattice.coe_toSubmodule, ← ProjectiveLattice.toSubmodule_baseChange S hf,
      ProjectiveLattice.mem_toSubmodule]
    exact hl (ProjectiveLattice.apply_mem_baseChange S hf hx)
  · intro L
    obtain ⟨P, _, hP⟩ := h.exists_projectiveLattice hs hc hf L.toSubmodule
      (L.toSubmodule.isBaseChange_subtype_of_span_eq_top
        (Algebra.algebraMapSubmonoid B S) L.span_eq_top)
    exact ⟨P, ProjectiveLattice.toSubmodule_injective
      ((ProjectiveLattice.toSubmodule_baseChange S hf P).trans hP)⟩

@[simp] theorem toSubmodule_projectiveLatticeOrderIso (P : ProjectiveLattice A K V) :
    (h.projectiveLatticeOrderIso hs hc S hf P).toSubmodule = span B (f '' P) := by
  let := Module.compHom W (algebraMap A B)
  have := IsScalarTower.of_compHom A B W
  have := IsScalarTower.to₁₃₄ A B D W
  have := IsScalarTower.to₁₂₄ A K D W
  exact ProjectiveLattice.toSubmodule_baseChange S hf P

@[simp] theorem mem_projectiveLatticeOrderIso_symm (L : ProjectiveLattice B D W) (x : V) :
    x ∈ (h.projectiveLatticeOrderIso hs hc S hf).symm L ↔ f x ∈ L := by
  let P := (h.projectiveLatticeOrderIso hs hc S hf).symm L
  simpa only [ProjectiveLattice.coe_toSubmodule,
    ← toSubmodule_projectiveLatticeOrderIso h hs hc S hf, P, OrderIso.apply_symm_apply,
    ProjectiveLattice.mem_toSubmodule] using
    (h.mem_span_image_iff S hf P.toSubmodule P.span_eq_top x).symm

end ExactSquare

end TauCeti
