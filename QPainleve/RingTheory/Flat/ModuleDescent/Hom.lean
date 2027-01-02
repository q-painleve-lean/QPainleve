/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Basic

/-!
# Morphisms of module descent data

A linear map commuting with the two coactions restricts to the fixed modules.
Over a flat algebra every map between fixed modules extends uniquely in this way.
-/

public noncomputable section

open TensorProduct

namespace QPainleve.ModuleDescent

section Semiring

variable {R S M N L : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommMonoid L] [Module R L] [Module S L] [IsScalarTower R S L]
  (D : ModuleDescent R S M) (E : ModuleDescent R S N)

/-- Compatibility of a linear map with gluing. -/
def CompatibleHom (f : M →ₗ[S] N) : Prop :=
  ∀ x, E.coaction (f x) = (f.restrictScalars R).lTensor S (D.coaction x)

theorem compatibleHom_iff (f : M →ₗ[S] N) :
    D.CompatibleHom E f ↔
      ∀ x, E.coaction (f x) = (f.restrictScalars R).lTensor S (D.coaction x) := Iff.rfl

theorem compatibleHom_id : D.CompatibleHom D LinearMap.id := by
  intro x
  change D.coaction x = (LinearMap.id : M →ₗ[R] M).lTensor S (D.coaction x)
  rw [LinearMap.lTensor_id, LinearMap.id_apply]

variable {D E} {F : ModuleDescent R S L} {f : M →ₗ[S] N} {g : N →ₗ[S] L}

theorem CompatibleHom.comp (hg : E.CompatibleHom F g) (hf : D.CompatibleHom E f) :
    D.CompatibleHom F (g ∘ₗ f) := by
  intro x
  rw [LinearMap.comp_apply, hg, hf, LinearMap.restrictScalars_comp, LinearMap.lTensor_comp]
  rfl

/-- Restrict a compatible map to the fixed modules. -/
def CompatibleHom.descend (hf : D.CompatibleHom E f) : D.descended →ₗ[R] E.descended :=
  ((f.restrictScalars R) ∘ₗ D.descended.subtype).codRestrict E.descended fun x ↦ by
    change f x ∈ E.descended
    rw [E.mem_descended_iff, hf, D.coaction_coe_descended x, LinearMap.lTensor_tmul]
    rfl

@[simp] theorem CompatibleHom.coe_descend (hf : D.CompatibleHom E f) (x : D.descended) :
    (hf.descend x : N) = f x := by rfl

@[simp] theorem CompatibleHom.descend_id (D : ModuleDescent R S M) :
    D.compatibleHom_id.descend = LinearMap.id := by rfl

-- Only this direction exposes the middle descent datum to simp. In the other
-- direction it occurs solely inside the proof of compatibility.
@[simp ←] theorem CompatibleHom.descend_comp (hg : E.CompatibleHom F g) (hf : D.CompatibleHom E f) :
    (hg.comp hf).descend = hg.descend ∘ₗ hf.descend := by rfl

variable {e : M ≃ₗ[S] N}

/-- The inverse of a compatible isomorphism respects gluing. -/
theorem CompatibleHom.symm (he : D.CompatibleHom E e.toLinearMap) :
    E.CompatibleHom D e.symm.toLinearMap := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
  change D.coaction x = (e.symm.toLinearMap.restrictScalars R).lTensor S
    (E.coaction (e.toLinearMap x))
  rw [he x, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp]
  have h : (e.symm.toLinearMap.restrictScalars R) ∘ₗ (e.toLinearMap.restrictScalars R) =
      LinearMap.id := by ext; simp
  rw [h, LinearMap.lTensor_id, LinearMap.id_apply]

/-- An endomorphism induced on a compatible quotient is itself compatible. -/
theorem CompatibleHom.of_semiconj (hf : D.CompatibleHom E f) (hs : Function.Surjective f)
    {a : Module.End S M} {b : Module.End S N} (ha : D.CompatibleHom D a)
    (h : Function.Semiconj f a b) : E.CompatibleHom E b := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have eq : f ∘ₗ a = b ∘ₗ f := LinearMap.ext h
  have hd := hf.comp ha
  rw [eq] at hd
  have hx := hd x
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply, ← hf x] at hx
  exact hx

/-- Restrict a compatible isomorphism and its inverse to the two fixed modules. -/
def CompatibleHom.descendEquiv (he : D.CompatibleHom E e.toLinearMap) :
    D.descended ≃ₗ[R] E.descended :=
  LinearEquiv.ofLinearMap he.descend he.symm.descend
    (by ext; simp) (by ext; simp)

@[simp] theorem CompatibleHom.coe_descendEquiv (he : D.CompatibleHom E e.toLinearMap)
    (x : D.descended) : (he.descendEquiv x : N) = e x := by rfl

@[simp] theorem CompatibleHom.coe_descendEquiv_symm (he : D.CompatibleHom E e.toLinearMap)
    (y : E.descended) : (he.descendEquiv.symm y : M) = e.symm y := by rfl

@[simp] theorem CompatibleHom.descendEquiv_toLinearMap (he : D.CompatibleHom E e.toLinearMap) :
    he.descendEquiv.toLinearMap = he.descend := by rfl

@[simp] theorem CompatibleHom.descendEquiv_symm_toLinearMap (he : D.CompatibleHom E e.toLinearMap) :
    he.descendEquiv.symm.toLinearMap = he.symm.descend := by rfl

theorem compatibleHom_refl (D : ModuleDescent R S M) :
    D.CompatibleHom D (LinearEquiv.refl S M).toLinearMap :=
  D.compatibleHom_id

theorem CompatibleHom.trans {e' : N ≃ₗ[S] L} (he : D.CompatibleHom E e.toLinearMap)
    (he' : E.CompatibleHom F e'.toLinearMap) :
    D.CompatibleHom F (e.trans e').toLinearMap :=
  he'.comp he

@[simp] theorem CompatibleHom.descendEquiv_refl (D : ModuleDescent R S M) :
    D.compatibleHom_refl.descendEquiv = LinearEquiv.refl R D.descended := by rfl

-- As for descend_comp, the two descended maps determine the middle datum.
@[simp ←] theorem CompatibleHom.descendEquiv_trans {e' : N ≃ₗ[S] L}
    (he : D.CompatibleHom E e.toLinearMap) (he' : E.CompatibleHom F e'.toLinearMap) :
    (he.trans he').descendEquiv = he.descendEquiv.trans he'.descendEquiv := by rfl

end Semiring

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  (D : ModuleDescent R S M) (E : ModuleDescent R S N)

variable [Module.Flat R S]

/-- The comparison is an isomorphism of descent data over the canonical coaction. -/
theorem compatibleHom_baseChangeEquiv :
    (baseChange R S D.descended).CompatibleHom D D.baseChangeEquiv.toLinearMap := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s y => simp [smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extend a map on the fixed modules to the local modules. -/
def extendHom (u : D.descended →ₗ[R] E.descended) : M →ₗ[S] N :=
  D.isBaseChange.lift (E.descended.subtype ∘ₗ u)

@[simp] theorem extendHom_coe (u : D.descended →ₗ[R] E.descended) (x : D.descended) :
    D.extendHom E u x = u x := D.isBaseChange.lift_eq _ x

variable {L : Type*} [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    (F : ModuleDescent R S L)

@[simp] theorem extendHom_id : D.extendHom D LinearMap.id = LinearMap.id :=
  D.isBaseChange.algHom_ext _ _ fun x ↦ by simp

@[simp] theorem extendHom_comp (v : E.descended →ₗ[R] F.descended)
    (u : D.descended →ₗ[R] E.descended) :
    D.extendHom F (v ∘ₗ u) = E.extendHom F v ∘ₗ D.extendHom E u :=
  D.isBaseChange.algHom_ext _ _ fun x ↦ by simp

theorem compatibleHom_extendHom (u : D.descended →ₗ[R] E.descended) :
    D.CompatibleHom E (D.extendHom E u) := by
  suffices E.coaction ∘ₗ D.extendHom E u =
      ((D.extendHom E u).restrictScalars R).baseChange S ∘ₗ D.coaction from
    LinearMap.congr_fun this
  apply D.isBaseChange.algHom_ext
  intro x
  simp

/-- Maps on the fixed modules correspond exactly to local maps respecting gluing. -/
def homEquiv : {f : M →ₗ[S] N // D.CompatibleHom E f} ≃ (D.descended →ₗ[R] E.descended) where
  toFun f := f.property.descend
  invFun u := ⟨D.extendHom E u, D.compatibleHom_extendHom E u⟩
  left_inv f := Subtype.ext (D.isBaseChange.algHom_ext _ _ fun x ↦
    D.extendHom_coe E f.property.descend x)
  right_inv u := LinearMap.ext fun x ↦ Subtype.ext (D.extendHom_coe E u x)

@[simp] theorem homEquiv_apply (f : {f : M →ₗ[S] N // D.CompatibleHom E f}) :
    D.homEquiv E f = f.property.descend := by rfl

@[simp] theorem homEquiv_symm_apply (u : D.descended →ₗ[R] E.descended) :
    ((D.homEquiv E).symm u).val = D.extendHom E u := by rfl

@[simp] theorem CompatibleHom.extendHom_descend {D : ModuleDescent R S M}
    {E : ModuleDescent R S N} {f : M →ₗ[S] N} (hf : D.CompatibleHom E f) :
    D.extendHom E hf.descend = f :=
  congrArg Subtype.val ((D.homEquiv E).symm_apply_apply ⟨f, hf⟩)

@[simp] theorem descend_extendHom (u : D.descended →ₗ[R] E.descended) :
    (D.compatibleHom_extendHom E u).descend = u :=
  (D.homEquiv E).apply_symm_apply u

/-- Extend an isomorphism by extending both it and its inverse. -/
def extendEquiv (u : D.descended ≃ₗ[R] E.descended) : M ≃ₗ[S] N :=
  LinearEquiv.ofLinearMap (D.extendHom E u.toLinearMap) (E.extendHom D u.symm.toLinearMap)
    (E.isBaseChange.algHom_ext _ _ fun y ↦ by simp)
    (D.isBaseChange.algHom_ext _ _ fun x ↦ by simp)

@[simp] theorem extendEquiv_coe (u : D.descended ≃ₗ[R] E.descended) (x : D.descended) :
    D.extendEquiv E u x = u x := D.extendHom_coe E u.toLinearMap x

@[simp] theorem extendEquiv_symm_coe (u : D.descended ≃ₗ[R] E.descended) (y : E.descended) :
    (D.extendEquiv E u).symm y = u.symm y := E.extendHom_coe D u.symm.toLinearMap y

@[simp] theorem extendEquiv_toLinearMap (u : D.descended ≃ₗ[R] E.descended) :
    (D.extendEquiv E u).toLinearMap = D.extendHom E u.toLinearMap := by rfl

@[simp] theorem extendEquiv_symm_toLinearMap (u : D.descended ≃ₗ[R] E.descended) :
    (D.extendEquiv E u).symm.toLinearMap = E.extendHom D u.symm.toLinearMap := by rfl

@[simp] theorem extendEquiv_refl :
    D.extendEquiv D (LinearEquiv.refl R D.descended) = LinearEquiv.refl S M :=
  LinearEquiv.toLinearMap_injective D.extendHom_id

@[simp] theorem extendEquiv_trans (u : D.descended ≃ₗ[R] E.descended)
    (v : E.descended ≃ₗ[R] F.descended) :
    D.extendEquiv F (u.trans v) = (D.extendEquiv E u).trans (E.extendEquiv F v) :=
  LinearEquiv.toLinearMap_injective (D.extendHom_comp E F v.toLinearMap u.toLinearMap)

theorem compatibleHom_extendEquiv (u : D.descended ≃ₗ[R] E.descended) :
    D.CompatibleHom E (D.extendEquiv E u).toLinearMap :=
  D.compatibleHom_extendHom E u.toLinearMap

/-- Isomorphisms of the fixed modules correspond to compatible local isomorphisms. -/
def isoEquiv : {e : M ≃ₗ[S] N // D.CompatibleHom E e.toLinearMap} ≃
    (D.descended ≃ₗ[R] E.descended) where
  toFun e := e.property.descendEquiv
  invFun u := ⟨D.extendEquiv E u, D.compatibleHom_extendEquiv E u⟩
  left_inv e := Subtype.ext (LinearEquiv.toLinearMap_injective
    (D.isBaseChange.algHom_ext _ _ fun x ↦ D.extendEquiv_coe E e.property.descendEquiv x))
  right_inv u := LinearEquiv.ext fun x ↦ Subtype.ext (D.extendEquiv_coe E u x)

@[simp] theorem isoEquiv_apply (e : {e : M ≃ₗ[S] N // D.CompatibleHom E e.toLinearMap}) :
    D.isoEquiv E e = e.property.descendEquiv := by rfl

@[simp] theorem isoEquiv_symm_apply (u : D.descended ≃ₗ[R] E.descended) :
    ((D.isoEquiv E).symm u).val = D.extendEquiv E u := by rfl

@[simp] theorem CompatibleHom.extendEquiv_descendEquiv {D : ModuleDescent R S M}
    {E : ModuleDescent R S N} {e : M ≃ₗ[S] N} (he : D.CompatibleHom E e.toLinearMap) :
    D.extendEquiv E he.descendEquiv = e :=
  congrArg Subtype.val ((D.isoEquiv E).symm_apply_apply ⟨e, he⟩)

@[simp] theorem descendEquiv_extendEquiv (u : D.descended ≃ₗ[R] E.descended) :
    (D.compatibleHom_extendEquiv E u).descendEquiv = u :=
  (D.isoEquiv E).apply_symm_apply u

end QPainleve.ModuleDescent
