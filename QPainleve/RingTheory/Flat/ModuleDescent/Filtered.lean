/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Action
public import QPainleve.RingTheory.Flat.ModuleDescent.Hom
public import QPainleve.RingTheory.Flat.ModuleDescent.Submodule
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Descent of filtered intertwiners

For representations of a common algebra with descent datum, intertwining and
carrying each stable step onto its counterpart can both be tested on fixed
vectors. No finiteness of the modules or of the family of steps is required.
-/

public noncomputable section

namespace QPainleve.ModuleDescent

section Semiring

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  {D : ModuleDescent R S M} {E : ModuleDescent R S N}
  {f : M →ₗ[S] N} {e : M ≃ₗ[S] N}

/-- Images of stable submodules along compatible maps are stable, without
a flatness assumption on the cover. -/
theorem CompatibleHom.stable_map (hf : D.CompatibleHom E f) {P : Submodule S M} (h : D.Stable P) :
    E.Stable (P.map f) := by
  rw [stable_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [(compatibleHom_iff _ _ _).mp hf, ← LinearMap.baseChange_eq_lTensor]
  exact Submodule.baseChange_apply_mem_baseChange (f := f.restrictScalars R)
    (Q := (P.map f).restrictScalars R) (fun _ hw ↦ Submodule.mem_map_of_mem hw)
    ((stable_iff _ _).mp h x hx)


/-- Taking the image along a compatible map commutes with extension of steps. -/
theorem CompatibleHom.map_extend (hf : D.CompatibleHom E f) (P : Submodule R D.descended) :
    (D.extend P).map f = E.extend (P.map hf.descend) := by
  refine eq_of_forall_ge_iff fun Q ↦ ?_
  rw [Submodule.map_le_iff_le_comap, D.gc_extend_contract, E.gc_extend_contract,
    Submodule.map_le_iff_le_comap]
  simp only [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_submoduleOf,
    Submodule.restrictScalars_mem, Submodule.mem_comap, hf.coe_descend]

end Semiring

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  {D : ModuleDescent R S M} {E : ModuleDescent R S N}
  {f : M →ₗ[S] N} {e : M ≃ₗ[S] N}

/-- An isomorphism identifies stable steps exactly when its descent identifies
their contractions. -/
theorem CompatibleHom.map_eq_iff [Module.Flat R S] (he : D.CompatibleHom E e.toLinearMap)
    {P : Submodule S M} {Q : Submodule S N} (hP : D.Stable P) (hQ : E.Stable Q) :
    P.map e.toLinearMap = Q ↔ ((P.restrictScalars R).submoduleOf D.descended).map he.descend =
      (Q.restrictScalars R).submoduleOf E.descended := by
  constructor
  · rintro rfl
    ext x
    rw [← he.descendEquiv_toLinearMap]
    rw [Submodule.mem_map_equiv, Submodule.mem_submoduleOf, Submodule.restrictScalars_mem,
      Submodule.mem_submoduleOf, Submodule.restrictScalars_mem, Submodule.mem_map_equiv]
    rw [← LinearEquiv.coe_toLinearMap, he.descendEquiv_symm_toLinearMap]
    simp
  · intro h
    calc
      _ = (D.extend ((P.restrictScalars R).submoduleOf D.descended)).map e.toLinearMap := by
        rw [hP.extend_contract]
      _ = Q := by rw [he.map_extend, h, hQ.extend_contract]

variable {B : Type*} [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {A : TauCeti.Algebra.DescentDatum R S B}
  {ρ : B →ₐ[S] Module.End S M} {σ : B →ₐ[S] Module.End S N}

/-- Checking intertwining on the descended algebra and module suffices. -/
theorem CompatibleHom.intertwines_iff [Module.Flat R S] (hf : D.CompatibleHom E f)
    (hρ : Compatible A D ρ) (hσ : Compatible A E σ) :
    (∀ b x, f (ρ b x) = σ b (f x)) ↔
      ∀ b x, hf.descend (descendedAction A D ρ hρ b x) =
        descendedAction A E σ hσ b (hf.descend x) := by
  constructor
  · exact fun h b x ↦ Subtype.ext (by simp [h])
  · intro h
    have he : (LinearMap.llcomp S M M N f).comp ρ.toLinearMap =
        ((LinearMap.llcomp S M N N).flip f).comp σ.toLinearMap := by
      refine A.isBaseChange_descended_val.algHom_ext _ _ fun b ↦ ?_
      refine D.isBaseChange.algHom_ext _ _ fun x ↦ ?_
      simpa using congrArg Subtype.val (h b x)
    exact fun b ↦ LinearMap.congr_fun (LinearMap.congr_fun he b)

/-- Descent gives a bijection on isomorphisms of representations with any
family of stable steps. For a filtration indexed by labels and integers take
the index type to be their product. -/
def filteredIsoEquiv [Module.Flat R S] (hρ : Compatible A D ρ) (hσ : Compatible A E σ)
    {I : Type*} {P : I → Submodule S M} {Q : I → Submodule S N}
    (hP : ∀ i, D.Stable (P i)) (hQ : ∀ i, E.Stable (Q i)) :
    {e : M ≃ₗ[S] N // D.CompatibleHom E e.toLinearMap ∧
      (∀ b x, e (ρ b x) = σ b (e x)) ∧ ∀ i, (P i).map e.toLinearMap = Q i} ≃
    {u : D.descended ≃ₗ[R] E.descended //
      (∀ b x, u (descendedAction A D ρ hρ b x) = descendedAction A E σ hσ b (u x)) ∧
      ∀ i, (((P i).restrictScalars R).submoduleOf D.descended).map u.toLinearMap =
        ((Q i).restrictScalars R).submoduleOf E.descended} := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((D.isoEquiv E).subtypeEquiv fun e ↦ ?_)
  simp only [isoEquiv_apply, ← LinearEquiv.coe_toLinearMap,
    e.property.descendEquiv_toLinearMap]
  exact and_congr (e.property.intertwines_iff hρ hσ)
    (forall_congr' fun i ↦ e.property.map_eq_iff (hP i) (hQ i))

variable [Module.Flat R S] (hρ : Compatible A D ρ) (hσ : Compatible A E σ)
    {I : Type*} {P : I → Submodule S M} {Q : I → Submodule S N}
    (hP : ∀ i, D.Stable (P i)) (hQ : ∀ i, E.Stable (Q i))

@[simp] theorem filteredIsoEquiv_apply (e) :
    (filteredIsoEquiv hρ hσ hP hQ e).val = e.property.1.descendEquiv := by
  exact D.isoEquiv_apply E ⟨e.val, e.property.1⟩

@[simp] theorem filteredIsoEquiv_symm_apply (u) :
    ((filteredIsoEquiv hρ hσ hP hQ).symm u).val = D.extendEquiv E u.val := by
  exact D.isoEquiv_symm_apply E u.val

end QPainleve.ModuleDescent
