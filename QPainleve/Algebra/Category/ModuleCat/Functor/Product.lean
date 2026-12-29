/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import QPainleve.Algebra.Module.LinearMap.Gluing
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Exact.Pi
import TauCeti.LinearAlgebra.Exact

/-!
# Products and gluing for module-valued functors

Both functors are exposed so their values reduce to ordinary products of modules in
statements about the underlying linear maps. This gives
a natural transformation whose component is the linear gluing difference. Each product
preserves left and right exactness separately, even for an infinite family.
-/

public section

open CategoryTheory CategoryTheory.Limits LinearMap

universe u

variable {C : Type*} [Category* C] {R : Type*} [Ring R] {ι : Type u}
  (W V : C ⥤ ModuleCat.{u} R) (M : ι → C ⥤ ModuleCat.{u} R)

namespace CategoryTheory.Functor

open ModuleCat

/-- Pointwise binary product of module-valued functors. -/
@[expose, simps obj]
def prodFunctor : C ⥤ ModuleCat.{u} R where
  obj X := of R (W.obj X × V.obj X)
  map f := ofHom ((W.map f).hom.prodMap (V.map f).hom)
  map_id X := by rw [W.map_id, V.map_id]; rfl
  map_comp f g := by rw [W.map_comp, V.map_comp]; rfl

@[simp] theorem prodFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((W.prodFunctor V).map f).hom = (W.map f).hom.prodMap (V.map f).hom := rfl

/-- First projection from the pointwise product. -/
@[expose, simps! app_hom]
def prodFunctorFst : W.prodFunctor V ⟶ W where
  app X := ofHom (LinearMap.fst R (W.obj X) (V.obj X))
  naturality _ _ _ := rfl

/-- Second projection from the pointwise product. -/
@[expose, simps! app_hom]
def prodFunctorSnd : W.prodFunctor V ⟶ V where
  app X := ofHom (LinearMap.snd R (W.obj X) (V.obj X))
  naturality _ _ _ := rfl

/-- The concrete product represents the binary product in the functor category. -/
noncomputable def prodFunctorIsLimit :
    IsLimit (BinaryFan.mk (W.prodFunctorFst V) (W.prodFunctorSnd V)) := by
  refine evaluationJointlyReflectsLimits _ fun X ↦ ?_
  refine (isLimitMapConeBinaryFanEquiv _ _ _).symm ?_
  exact IsLimit.ofIsoLimit (binaryProductLimitCone (W.obj X) (V.obj X)).isLimit
    (BinaryFan.ext (Iso.refl _) (Category.id_comp _).symm (Category.id_comp _).symm)

end CategoryTheory.Functor

namespace ModuleCat

/-- Pointwise product of a family of module-valued functors. -/
@[expose, simps obj]
def piFunctor : C ⥤ ModuleCat.{u} R where
  obj X := of R (∀ i, (M i).obj X)
  map f := ofHom (piMap fun i ↦ ((M i).map f).hom)
  map_id X := by simp only [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by simp only [Functor.map_comp]; rfl

@[simp] theorem piFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((piFunctor M).map f).hom = piMap fun i ↦ ((M i).map f).hom := rfl

/-- The projection onto a member of the pointwise family. -/
@[expose, simps! app_hom]
def piFunctorπ (i : ι) : piFunctor M ⟶ M i where
  app X := ofHom (LinearMap.proj i : (∀ j, (M j).obj X) →ₗ[R] (M i).obj X)
  naturality _ _ _ := rfl

/-- The concrete family product is limiting, including for an empty family. -/
noncomputable def piFunctorIsLimit :
    IsLimit (Fan.mk (piFunctor M) (piFunctorπ M)) := by
  refine evaluationJointlyReflectsLimits _ fun X ↦ ?_
  refine (isLimitMapConeFanMkEquiv _ _ _).symm ?_
  exact productConeIsLimit (fun i ↦ (M i).obj X)

section

variable [Preadditive C] [W.Additive] [V.Additive] [∀ i, (M i).Additive]

instance : (W.prodFunctor V).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    rw [hom_add, Functor.prodFunctor_map_hom, W.map_add, V.map_add]
    rfl

instance : (piFunctor M).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    simp only [hom_add, piFunctor_map_hom, Functor.map_add]
    rfl

end

section

variable [HasZeroMorphisms C] [W.PreservesZeroMorphisms] [V.PreservesZeroMorphisms]
    [∀ i, (M i).PreservesZeroMorphisms]

instance : (W.prodFunctor V).PreservesZeroMorphisms where
  map_zero X Y := by
    apply hom_ext
    rw [Functor.prodFunctor_map_hom, W.map_zero, V.map_zero]
    rfl

instance : (piFunctor M).PreservesZeroMorphisms where
  map_zero X Y := by
    apply hom_ext
    simp only [piFunctor_map_hom, Functor.map_zero]
    rfl

/-- Exactness under two functors implies exactness under their pointwise product. -/
theorem _root_.CategoryTheory.Functor.exact_map_prodFunctor (S : ShortComplex C)
    (hW : (S.map W).Exact) (hV : (S.map V).Exact) :
    (S.map (W.prodFunctor V)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  have eW : Function.Exact (W.map S.f).hom (W.map S.g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hW
  have eV : Function.Exact (V.map S.f).hom (V.map S.g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hV
  exact eW.prodMap eV

theorem exact_map_piFunctor (S : ShortComplex C) (h : ∀ i, (S.map (M i)).Exact) :
    (S.map (piFunctor M)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  have E (i : ι) : Function.Exact ((M i).map S.f).hom ((M i).map S.g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h i)
  exact exact_piMap_iff.mpr E

end

section

variable [Abelian C]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

instance [PreservesFiniteLimits W] [PreservesFiniteLimits V] :
    PreservesFiniteLimits (W.prodFunctor V) := by
  have := W.additive_of_preservesBinaryBiproducts
  have := V.additive_of_preservesBinaryBiproducts
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S h
  obtain ⟨hW, mW⟩ := W.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S h
  obtain ⟨hV, mV⟩ := V.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S h
  constructor
  · exact W.exact_map_prodFunctor V S hW hV
  · exact (mono_iff_injective _).mpr
      (((mono_iff_injective _).mp mW).prodMap ((mono_iff_injective _).mp mV))

instance [∀ i, PreservesFiniteLimits (M i)] : PreservesFiniteLimits (piFunctor M) := by
  have := fun i ↦ (M i).additive_of_preservesBinaryBiproducts
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S h
  have H (i : ι) :=
    (M i).preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S h
  constructor
  · exact exact_map_piFunctor M S fun i ↦ (H i).1
  · exact (mono_iff_injective _).mpr
      (Function.Injective.piMap fun i ↦ (mono_iff_injective _).mp (H i).2)

instance [PreservesFiniteColimits W] [PreservesFiniteColimits V] :
    PreservesFiniteColimits (W.prodFunctor V) := by
  have := W.additive_of_preservesBinaryBiproducts
  have := V.additive_of_preservesBinaryBiproducts
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  intro S h
  obtain ⟨hW, mW⟩ := W.preservesFiniteColimits_iff_forall_exact_map_and_epi.mp inferInstance S h
  obtain ⟨hV, mV⟩ := V.preservesFiniteColimits_iff_forall_exact_map_and_epi.mp inferInstance S h
  constructor
  · exact W.exact_map_prodFunctor V S hW hV
  · exact (epi_iff_surjective _).mpr
      (((epi_iff_surjective _).mp mW).prodMap ((epi_iff_surjective _).mp mV))

instance [∀ i, PreservesFiniteColimits (M i)] : PreservesFiniteColimits (piFunctor M) := by
  have := fun i ↦ (M i).additive_of_preservesBinaryBiproducts
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  intro S h
  have H (i : ι) :=
    (M i).preservesFiniteColimits_iff_forall_exact_map_and_epi.mp inferInstance S h
  constructor
  · exact exact_map_piFunctor M S fun i ↦ (H i).1
  · exact (epi_iff_surjective _).mpr
      (Function.Surjective.piMap fun i ↦ (epi_iff_surjective _).mp (H i).2)

end

end ModuleCat

namespace CategoryTheory.NatTrans

variable {W M}

/-- The difference between the common value and each local restriction, naturally in the
object being evaluated. -/
def gluingDifference (p : ∀ i, M i ⟶ W) :
    W.prodFunctor (ModuleCat.piFunctor M) ⟶ ModuleCat.piFunctor (fun _ : ι ↦ W) where
  app X := ModuleCat.ofHom (LinearMap.gluingDifference fun i ↦ ((p i).app X).hom)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.gluingDifference_comp_prodMap fun i ↦
    congrArg ModuleCat.Hom.hom ((p i).naturality f).symm)

@[simp] theorem gluingDifference_app_hom (p : ∀ i, M i ⟶ W) (X : C) :
    ((gluingDifference p).app X).hom =
      (LinearMap.gluingDifference (fun i ↦ ((p i).app X).hom) :
        W.obj X × (∀ i, (M i).obj X) →ₗ[R] (ι → W.obj X)) := (rfl)

@[simp↓] theorem gluingDifference_app_apply (p : ∀ i, M i ⟶ W) (X : C)
    (x : W.obj X × (∀ i, (M i).obj X)) (i : ι) :
    ((gluingDifference p).app X).hom x i = x.1 - ((p i).app X).hom (x.2 i) := by
  rw [gluingDifference_app_hom]
  exact LinearMap.gluingDifference_apply _ _ _

end CategoryTheory.NatTrans
