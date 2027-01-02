/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Total
public import TauCeti.CategoryTheory.Monoidal.Functor.Discrete
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Graded and total monoids of a discrete lax monoidal functor

A lax monoidal functor on the discrete monoid of weights supplies a unit in degree
zero and products from each pair of degrees `i, j` to degree `i + j`. We use the
homogeneous constructor for graded monoids and the lax monoidal total functor.

The underlying object of `F.totalMon` is definitionally the total of `F.gradedMon.X`.
Use `GradedObject.descTotal (X := F.gradedMon.X) φ` for a map out of the coproduct,
and `GradedObject.ιTotal_descTotal` to compute it on summands. Extensionality is
`GradedObject.total_hom_ext`, or `GradedObject.total_tensor_hom_ext` for two inputs.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory GradedObject

namespace CategoryTheory.Functor

open LaxMonoidal

section Graded

variable {M : Type*} [AddMonoid M] {C : Type*} [Category* C] [MonoidalCategory C]
  [∀ (X Y : GradedObject M C), HasTensor X Y]
  [∀ (X Y Z : GradedObject M C), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject M C), HasGoodTensorTensor₂₃ X Y Z]
  [DecidableEq M] [HasInitial C]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj A)]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj A)]
  [∀ (X Y Z W : GradedObject M C), HasTensor₄ObjExt X Y Z W]
  (F : Discrete M ⥤ C) [F.LaxMonoidal]

local notation "deg" => (fun i : M ↦ Discrete.mk i)
local notation "V" => ((fun i : M ↦ F.obj (deg i)) : GradedObject M C)

/-- The graded monoid whose degree-`i` object is the value of the functor at `i`. -/
@[expose] def gradedMon : Mon (GradedObject M C) := by
  letI := monObjOfHomogeneous V (ε F) (fun i j ↦ μ F (deg i) (deg j))
    (fun n ↦ by
      rw [← comp_eqToHom_iff (congrArg V (zero_add n))]
      simpa only [discreteε_def, discreteμ_def, Discrete.eqToHom, eqToHom_map, Category.assoc]
        using! F.discreteε_whiskerRight_comp_discreteμ n)
    (fun n ↦ by
      rw [← comp_eqToHom_iff (congrArg V (add_zero n))]
      simpa only [discreteε_def, discreteμ_def, Discrete.eqToHom, eqToHom_map, Category.assoc]
        using! F.whiskerLeft_discreteε_comp_discreteμ n)
    (fun i j k ↦ by
      simpa only [discreteμ_def, Discrete.eqToHom, eqToHom_map, eqToHom_refl,
        Functor.map_id, Category.comp_id]
        using! F.discreteμ_associativity (rfl : i + j = _) (rfl : j + k = _) rfl
          (add_assoc i j k).symm)
  exact Mon.mk V

/-- The graded object is the family of values indexed by additive degrees. -/
theorem gradedMon_X : F.gradedMon.X = V := rfl

/-- The homogeneous unit comes from the unit constraint of the functor. -/
@[simp]
lemma gradedMon_one : F.gradedMon.one = ε F :=
  Mon.one_mk_monObjOfHomogeneous V (ε F) (fun i j ↦ μ F (deg i) (deg j)) _ _ _

/-- The homogeneous multiplication comes from the tensor constraint of the functor. -/
@[simp]
lemma gradedMon_mul (i j : M) : F.gradedMon.mul i j = μ F (deg i) (deg j) :=
  Mon.mul_mk_monObjOfHomogeneous V (ε F) (fun i j ↦ μ F (deg i) (deg j)) _ _ _ i j

variable {F} {G : Discrete M ⥤ C} [G.LaxMonoidal]

/-- A monoidal transformation acts on the graded monoid by its components. -/
def gradedMonMap (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : F.gradedMon ⟶ G.gradedMon := by
  let f : F.gradedMon.X ⟶ G.gradedMon.X := fun i ↦ τ.app (deg i)
  haveI : IsMonHom f := isMonHom_of_homogeneous f
    (by
      rw [← cancel_epi Monoidal.tensorUnit₀.inv, ← Category.assoc, ← Mon.one_eq F.gradedMon,
        ← Mon.one_eq G.gradedMon, gradedMon_one, gradedMon_one]
      exact NatTrans.IsMonoidal.unit (τ := τ))
    (by
      intro i j
      rw [← Category.assoc, ← Mon.mul_eq, ← Mon.mul_eq, gradedMon_mul, gradedMon_mul]
      exact NatTrans.IsMonoidal.tensor (τ := τ) (deg i) (deg j))
  exact Mon.Hom.mk f

/-- The graded monoid morphism is the given transformation in each weight. -/
@[simp]
lemma gradedMonMap_hom_apply (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (i : M) :
    (gradedMonMap τ).hom i = τ.app (deg i) := (rfl)

@[simp] theorem gradedMonMap_id : gradedMonMap (𝟙 F) = 𝟙 F.gradedMon := by
  ext1
  funext i
  simp
  rfl

@[simp] theorem gradedMonMap_comp {H : Discrete M ⥤ C} [H.LaxMonoidal]
    (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal σ] :
    gradedMonMap (τ ≫ σ) = gradedMonMap τ ≫ gradedMonMap σ := by
  ext1
  funext i
  simp
  rfl

end Graded

section Total

/- The upstream `GradedObject.total` is indexed by a type in universe zero. -/

variable {M : Type} [AddMonoid M] {C : Type*} [Category* C] [MonoidalCategory C]
  [∀ (X Y : GradedObject M C), HasTensor X Y]
  [∀ (X Y Z : GradedObject M C), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject M C), HasGoodTensorTensor₂₃ X Y Z]
  [DecidableEq M] [HasInitial C]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj A)]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj A)]
  [∀ (X Y Z W : GradedObject M C), HasTensor₄ObjExt X Y Z W]
  [HasCoproducts.{0} C]
  [∀ A : C, PreservesColimitsOfShape (Discrete M) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete M) (tensorRight A)]
  (F : Discrete M ⥤ C) [F.LaxMonoidal]

local notation "deg" => (fun i : M ↦ Discrete.mk i)

/-- The monoid on the coproduct of the values of a discrete lax monoidal functor. -/
@[expose] def totalMon : Mon C := (total M C).mapMon.obj F.gradedMon

local notation "V" => ((fun i : M ↦ F.obj (deg i)) : GradedObject M C)

/-- The underlying object of the total algebra is the coproduct of the values. -/
theorem totalMon_X : F.totalMon.X = ∐ V :=
  congrArg (total M C).obj F.gradedMon_X

/-- Inclusion of weight `i` into the underlying coproduct of the total monoid. -/
abbrev ιTotalMon (i : M) : F.obj (deg i) ⟶ F.totalMon.X := ιTotal F.gradedMon.X i

/-- When the coproduct inclusions are monomorphisms and subobjects have
arbitrary suprema, the homogeneous summands generate the total monoid. -/
theorem iSup_imageSubobject_ιTotalMon.{w} [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasCoproducts.{w} C] [HasImages C] [∀ i, Mono (Sigma.ι F.gradedMon.X i)] :
    ⨆ i, imageSubobject (F.ιTotalMon i) = ⊤ := by
  have (i : M) : Mono (F.ιTotalMon i) := inferInstanceAs (Mono (Sigma.ι F.gradedMon.X i))
  simp only [imageSubobject_mono]
  exact (CompleteSemilatticeSup.isLUB_sSup _).unique
    (Subobject.isLUB_range_mk_sigma_ι F.gradedMon.X)

/-- The coproduct identification sends the homogeneous inclusions to the coprojections. -/
@[reassoc (attr := simp)] theorem ιTotalMon_eqToHom (i : M) :
    F.ιTotalMon i ≫ eqToHom F.totalMon_X = ιTotal V i :=
  (eqToHom_naturality (fun U : GradedObject M C ↦ ιTotal U i) F.gradedMon_X).trans
    (Category.id_comp _)

/-- Reindexing a homogeneous object along equality of degrees preserves its inclusion. -/
@[reassoc (attr := simp)] theorem map_ιTotalMon {i j : M}
    (e : Discrete.mk i ⟶ Discrete.mk j) :
    F.map e ≫ F.ιTotalMon j = F.ιTotalMon i := by
  obtain rfl : i = j := Discrete.eq_of_hom e
  rw [Subsingleton.elim e (𝟙 _), F.map_id, Category.id_comp]

/-- The unit lies in degree zero. -/
-- The base rule already simplifies the reassociated form (checked by simpNF).
@[reassoc, simp]
lemma totalMon_one : MonObj.one (X := F.totalMon.X) = ε F ≫ F.ιTotalMon 0 := by
  change ε (total M C) ≫ (total M C).map (MonObj.one (X := F.gradedMon.X)) = _
  rw [total_ε, Category.assoc, ιTotal_total_map, ← Category.assoc, ← Mon.one_eq F.gradedMon,
    gradedMon_one]
  rfl

/-- On two summands the product is the tensor constraint in degree `i + j`. -/
@[reassoc (attr := simp)]
lemma ιTotalMon_tensorHom_ιTotalMon_mul (i j : M) :
    (F.ιTotalMon i ⊗ₘ F.ιTotalMon j) ≫ MonObj.mul (X := F.totalMon.X) =
      μ F (deg i) (deg j) ≫ F.ιTotalMon (i + j) := by
  change (ιTotal F.gradedMon.X i ⊗ₘ ιTotal F.gradedMon.X j) ≫
    μ (total M C) _ _ ≫ (total M C).map (MonObj.mul (X := F.gradedMon.X)) = _
  rw [ιTotal_tensorHom_ιTotal_total_μ_assoc _ _ i j _ rfl, ιTotal_total_map, ← Category.assoc,
    Mon.ιTensorObj_mul F.gradedMon rfl, eqToHom_refl, Category.comp_id, gradedMon_mul]
  rfl

/-- The product of two complementary weight spaces factors through
the unit by an isomorphism whenever their structure map is invertible. -/
theorem exists_iso_ιTotalMon_mul {i j : M} (h : i + j = 0)
    [IsIso (ε F)] [IsIso (μ F (deg i) (deg j))] :
    ∃ e : F.obj (deg i) ⊗ F.obj (deg j) ≅ 𝟙_ C,
      (F.ιTotalMon i ⊗ₘ F.ιTotalMon j) ≫ MonObj.mul (X := F.totalMon.X) =
        e.hom ≫ MonObj.one (X := F.totalMon.X) := by
  let e : deg (i + j) ≅ deg 0 := Discrete.eqToIso h
  refine ⟨asIso (μ F (deg i) (deg j)) ≪≫ F.mapIso e ≪≫ (asIso (ε F)).symm, ?_⟩
  rw [ιTotalMon_tensorHom_ιTotalMon_mul, totalMon_one]
  simp [e]

variable {F} {G : Discrete M ⥤ C} [G.LaxMonoidal]

/-- The total monoid morphism induced by a monoidal natural transformation. -/
def totalMonMap (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : F.totalMon ⟶ G.totalMon :=
  (total M C).mapMon.map (gradedMonMap τ)

/-- The induced morphism on the coproduct restricts to the given transformation. -/
@[reassoc (attr := simp)]
lemma ιTotalMon_totalMonMap_hom (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (i : M) :
    F.ιTotalMon i ≫ (totalMonMap τ).hom = τ.app (deg i) ≫ G.ιTotalMon i :=
  (ιTotal_total_map (gradedMonMap τ).hom i).trans (by rw [gradedMonMap_hom_apply]; rfl)

@[simp] lemma totalMonMap_id : totalMonMap (𝟙 F) = 𝟙 F.totalMon := by
  rw [totalMonMap, gradedMonMap_id, Functor.map_id]
  rfl

@[simp] lemma totalMonMap_comp {H : Discrete M ⥤ C} [H.LaxMonoidal]
    (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal σ] :
    totalMonMap (τ ≫ σ) = totalMonMap τ ≫ totalMonMap σ := by
  simp only [totalMonMap, gradedMonMap_comp, Functor.map_comp]
  rfl

/-- A monoidal isomorphism of the homogeneous pieces identifies the total algebras. -/
def totalMonMapIso (e : F ≅ G) [NatTrans.IsMonoidal e.hom] :
    F.totalMon ≅ G.totalMon where
  hom := totalMonMap e.hom
  inv := totalMonMap e.inv
  hom_inv_id := by simp only [← totalMonMap_comp, e.hom_inv_id, totalMonMap_id]
  inv_hom_id := by simp only [← totalMonMap_comp, e.inv_hom_id, totalMonMap_id]

@[simp] lemma totalMonMapIso_hom (e : F ≅ G) [NatTrans.IsMonoidal e.hom] :
    (totalMonMapIso e).hom = totalMonMap e.hom := (rfl)

@[simp] lemma totalMonMapIso_inv (e : F ≅ G) [NatTrans.IsMonoidal e.hom] :
    (totalMonMapIso e).inv = totalMonMap e.inv := (rfl)

instance (τ : F ⟶ G) [NatTrans.IsMonoidal τ] [IsIso τ] : IsIso (totalMonMap τ) := by
  let : NatTrans.IsMonoidal (asIso τ).hom := inferInstanceAs (NatTrans.IsMonoidal τ)
  rw [show totalMonMap τ = (totalMonMapIso (asIso τ)).hom from
    (totalMonMapIso_hom (asIso τ)).symm]
  infer_instance

end Total

end CategoryTheory.Functor
