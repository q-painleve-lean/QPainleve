/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Sections
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import QPainleve.AlgebraicGeometry.Modules.Pullback.CommSq.Restriction
import QPainleve.AlgebraicGeometry.Morphisms.Pullback.Over
import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Evaluation along an affine test scheme

Let `j : X ⟶ U` be a map over `Spec R` with `X` affine. Evaluate a morphism between
pullbacks to `V = U ×[Spec R] Spec S` on the sections of the restrictions to `X`,
extended from `R` to `S`. For example, `X` may be a finite infinitesimal neighbourhood
of a marked point. The result holds over arbitrary test algebras, even for non-flat `X`.

`map_evaluateAffineRestriction_le_iff` and `map_evaluateAffineRestriction_eq_iff` identify
incidence and exact preservation
of flag steps in these coordinates with conditions on the actual restricted morphism.
-/

public noncomputable section

open CategoryTheory CategoryTheory.CommSq AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped TensorProduct

universe u

open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X U V : Scheme.{u}} {j : X ⟶ U} {p : V ⟶ U} {E F : U.Modules}

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [U.Over (Spec (.of R))] [V.Over (Spec (.of S))]
    [j.IsOver (Spec (.of R))]
    (H : IsPullback p (V ↘ Spec (.of S)) (U ↘ Spec (.of R)) (Spec.algebraMap R S))

variable (j)

/-- Use the projection to the changed base through the second factor. -/
local instance overBase : (Limits.pullback j p).Over (Spec (.of S)) :=
  ⟨Limits.pullback.snd j p ≫ V ↘ Spec (.of S)⟩

local instance sndIsOver : (Limits.pullback.snd j p).IsOver (Spec (.of S)) :=
  ⟨rfl⟩

include H in
/-- The pasted square with the induced structure map on the pullback. -/
theorem isPullback_fst_over_of_isOver :
    IsPullback (Limits.pullback.fst j p) (Limits.pullback j p ↘ Spec (.of S))
      (X ↘ Spec (.of R)) (Spec.algebraMap R S) :=
  j.isPullback_fst_snd_comp_of_isOver H

variable [IsAffine X] [F.IsQuasicoherent]

/-- The degree-zero comparison for the pullback of a quasi-coherent module to an
affine test scheme is bijective. -/
theorem bijective_cohomologyBaseChange_zero_pullback (M : U.Modules) [M.IsQuasicoherent] :
    Function.Bijective (cohomologyBaseChange (j.isPullback_fst_over_of_isOver H).toCommSq
      ((pullback j).obj M) 0) :=
  (j.isPullback_fst_over_of_isOver H).bijective_cohomologyBaseChange_zero_of_isAffine _

/-- Linear evaluation of morphisms on the sections over an affine test scheme. -/
def evaluateAffineRestriction :
    ((pullback p).obj E ⟶ (pullback p).obj F) →ₗ[S]
      S ⊗[R] Γ((pullback j).obj E, ⊤) →ₗ[S] S ⊗[R] Γ((pullback j).obj F, ⊤) where
  toFun f := tensorSectionsMap _ (j.bijective_cohomologyBaseChange_zero_pullback H F)
    (restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq f)
  map_add' f g := by rw [restrictPullbackHom_add, map_add]
  map_smul' s f := by rw [restrictPullbackHom_smul, _root_.map_smul, RingHom.id_apply]

/-- Compute evaluation by restricting a morphism and acting on tensor coordinates. -/
theorem evaluateAffineRestriction_def (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    evaluateAffineRestriction j H f =
      tensorSectionsMap _ (j.bijective_cohomologyBaseChange_zero_pullback H F)
      (restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq f) := by rfl

@[simp]
theorem evaluateAffineRestriction_id (E : U.Modules) [E.IsQuasicoherent] :
    evaluateAffineRestriction j H (𝟙 ((pullback p).obj E)) = LinearMap.id := by
  rw [evaluateAffineRestriction_def, restrictPullbackHom_id, tensorSectionsMap_id]

/-- Evaluation respects composition, including morphisms defined only after base change. -/
@[simp]
theorem evaluateAffineRestriction_comp {G : U.Modules} [G.IsQuasicoherent]
    (f : (pullback p).obj E ⟶ (pullback p).obj F) (g : (pullback p).obj F ⟶ (pullback p).obj G) :
    evaluateAffineRestriction j H (f ≫ g) =
      evaluateAffineRestriction j H g ∘ₗ evaluateAffineRestriction j H f := by
  rw [evaluateAffineRestriction_def, evaluateAffineRestriction_def,
    evaluateAffineRestriction_def, restrictPullbackHom_comp,
    tensorSectionsMap_comp _ (j.bijective_cohomologyBaseChange_zero_pullback H F)]

/-- Evaluating a map defined on the original scheme just extends its action on sections. -/
theorem evaluateAffineRestriction_map_tmul (f : E ⟶ F) (s : S) (v : Γ((pullback j).obj E, ⊤)) :
    evaluateAffineRestriction j H ((pullback p).map f) (s ⊗ₜ[R] v) =
      s ⊗ₜ[R] ((pullback j).map f).app ⊤ v := by
  rw [evaluateAffineRestriction_def, restrictPullbackHom_map, tensorSectionsMap_map_tmul]

/-- On morphisms from the original scheme, evaluation is the scalar extension
of the restricted map on global sections. -/
@[simp]
theorem evaluateAffineRestriction_map (f : E ⟶ F) :
    evaluateAffineRestriction j H ((pullback p).map f) =
      (((pullback j).map f).globalSectionsMap R).baseChange S := by
  refine LinearMap.ext_one_tmul fun v ↦ ?_
  rw [evaluateAffineRestriction_map_tmul, LinearMap.baseChange_tmul, Hom.globalSectionsMap_apply]

/-- An isomorphism induces a bijection on evaluations over any test algebra. -/
theorem bijective_evaluateAffineRestriction [E.IsQuasicoherent]
    (f : (pullback p).obj E ⟶ (pullback p).obj F) [IsIso f] :
    Function.Bijective (evaluateAffineRestriction j H f) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨evaluateAffineRestriction j H (inv f), ?_, ?_⟩
  · intro x
    rw [← LinearMap.comp_apply, ← evaluateAffineRestriction_comp, IsIso.hom_inv_id,
    evaluateAffineRestriction_id, LinearMap.id_apply]
  · intro x
    rw [← LinearMap.comp_apply, ← evaluateAffineRestriction_comp, IsIso.inv_hom_id,
    evaluateAffineRestriction_id, LinearMap.id_apply]

variable {W : Scheme.{u}} {l : W ⟶ V} {q : W ⟶ U}
variable {T : Type u} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T)
    [W.Over (Spec (.of T))]
    (K : CommSq l (W ↘ Spec (.of T)) (V ↘ Spec (.of S)) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (L : IsPullback q (W ↘ Spec (.of T)) (U ↘ Spec (.of R)) (Spec.algebraMap R T))

include K in
/-- Evaluation is natural in the test algebra, without any descent assumption on the map. -/
theorem evaluateAffineRestriction_modulesPullHom (w : l ≫ p = q)
    (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (v : S ⊗[R] Γ((pullback j).obj E, ⊤)) :
    evaluateAffineRestriction j L (modulesPullHom f l q q w w) (φ.toLinearMap.rTensor _ v) =
      φ.toLinearMap.rTensor _ (evaluateAffineRestriction j H f v) := by
  let r : Limits.pullback j q ⟶ Limits.pullback j p :=
    Limits.pullback.lift (Limits.pullback.fst j q) (Limits.pullback.snd j q ≫ l)
      (by rw [Category.assoc, w, Limits.pullback.condition])
  have e : r ≫ Limits.pullback.fst j p = Limits.pullback.fst j q :=
    Limits.pullback.lift_fst ..
  have c : CommSq r (Limits.pullback.snd j q) (Limits.pullback.snd j p) l :=
    ⟨Limits.pullback.lift_snd ..⟩
  have P : CommSq r (Limits.pullback j q ↘ Spec (.of T))
      (Limits.pullback j p ↘ Spec (.of S)) (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    c.vert_comp K
  rw [evaluateAffineRestriction_def, evaluateAffineRestriction_def]
  rw [← modulesPullHom_restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq
    _ f e w c]
  exact tensorSectionsMap_modulesPullHom _ _ φ P _ e _ _ _

section Sections

local notation "t" => Limits.pullback.fst j p
local notation "k" => Limits.pullback.snd j p
local notation "sq" => IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback j p))
local notation "B(" M ")" =>
  CategoryTheory.Functor.obj (pullback k) (CategoryTheory.Functor.obj (pullback p) M)

/-- Compare scalar-extended sections with the restricted pullback, without requiring
the comparison to be invertible. -/
def affineRestrictionSectionsMap (M : U.Modules) :
    S ⊗[R] Γ((pullback j).obj M, ⊤) →ₗ[S] Γ(B(M), ⊤) :=
  (globalSectionsBaseLinearEquiv S ((pullbackCompIsoOfCommSq sq).app M).symm).toLinearMap ∘ₗ
    (j.isPullback_fst_over_of_isOver H).toCommSq.globalSectionsBaseChangeLinearMap
      ((pullback j).obj M)

omit [IsAffine X] in
/-- The forward comparison applies the canonical identification after base change. -/
theorem affineRestrictionSectionsMap_apply (M : U.Modules)
    (v : S ⊗[R] Γ((pullback j).obj M, ⊤)) :
    affineRestrictionSectionsMap j H M v = ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
      ((j.isPullback_fst_over_of_isOver H).toCommSq.globalSectionsBaseChangeLinearMap
        ((pullback j).obj M) v) := by
  rw [affineRestrictionSectionsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    globalSectionsBaseLinearEquiv_apply]
  rfl

omit [IsAffine X] in
/-- A pure tensor maps to the scaled pullback of its section. -/
@[simp]
theorem affineRestrictionSectionsMap_tmul (M : U.Modules) (s : S)
    (v : Γ((pullback j).obj M, ⊤)) :
    affineRestrictionSectionsMap j H M (s ⊗ₜ[R] v) =
      s • ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤ ((t).pullbackSections _ ⊤ v) := by
  rw [affineRestrictionSectionsMap, LinearMap.comp_apply, globalSectionsBaseChangeLinearMap_tmul,
    LinearEquiv.coe_toLinearMap]
  erw [LinearEquiv.map_smul, globalSectionsBaseLinearEquiv_apply]
  rfl

/-- Identify the scalar extension of the original sections with the sections of the
base-changed module restricted to the base-changed test scheme. -/
def affineRestrictionSectionsEquiv (M : U.Modules) [M.IsQuasicoherent] :
    S ⊗[R] Γ((pullback j).obj M, ⊤) ≃ₗ[S] Γ(B(M), ⊤) :=
  (globalSectionsBaseChangeLinearEquiv _ _
    (j.bijective_cohomologyBaseChange_zero_pullback H M)).trans
    (globalSectionsBaseLinearEquiv S ((pullbackCompIsoOfCommSq sq).app M).symm)

/-- Compute the comparison on arbitrary tensors. -/
theorem affineRestrictionSectionsEquiv_apply (M : U.Modules) [M.IsQuasicoherent]
    (v : S ⊗[R] Γ((pullback j).obj M, ⊤)) :
    affineRestrictionSectionsEquiv j H M v = ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
      (globalSectionsBaseChangeLinearEquiv _ _
        (j.bijective_cohomologyBaseChange_zero_pullback H M) v) := by
  rw [affineRestrictionSectionsEquiv, LinearEquiv.trans_apply, globalSectionsBaseLinearEquiv_apply]
  rfl

/-- The forward map underlying the comparison equivalence. -/
@[simp]
theorem affineRestrictionSectionsEquiv_toLinearMap (M : U.Modules) [M.IsQuasicoherent] :
    (affineRestrictionSectionsEquiv j H M).toLinearMap = affineRestrictionSectionsMap j H M := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.coe_toLinearMap, affineRestrictionSectionsEquiv_apply,
    globalSectionsBaseChangeLinearEquiv_apply, affineRestrictionSectionsMap_apply]

/-- The comparison equivalence takes a pure tensor to the scaled pullback. -/
@[simp]
theorem affineRestrictionSectionsEquiv_tmul (M : U.Modules) [M.IsQuasicoherent] (s : S)
    (v : Γ((pullback j).obj M, ⊤)) :
    affineRestrictionSectionsEquiv j H M (s ⊗ₜ[R] v) =
      s • ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤ ((t).pullbackSections _ ⊤ v) := by
  rw [← LinearEquiv.coe_toLinearMap, affineRestrictionSectionsEquiv_toLinearMap,
    affineRestrictionSectionsMap_tmul]

/-- The inverse comparison recovers the original section extended by scalars. -/
theorem affineRestrictionSectionsEquiv_symm_pullbackSections (M : U.Modules) [M.IsQuasicoherent]
    (v : Γ((pullback j).obj M, ⊤)) :
    (affineRestrictionSectionsEquiv j H M).symm
      (((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤ ((t).pullbackSections _ ⊤ v)) =
        1 ⊗ₜ[R] v := by
  rw [LinearEquiv.symm_apply_eq, affineRestrictionSectionsEquiv_tmul, one_smul]

/-- Evaluation computes the actual restriction to the test scheme. -/
@[simp]
theorem affineRestrictionSectionsEquiv_evaluateAffineRestriction
    (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (v : S ⊗[R] Γ((pullback j).obj E, ⊤)) :
    affineRestrictionSectionsEquiv j H F (evaluateAffineRestriction j H f v) =
      ((pullback k).map f).app ⊤ (affineRestrictionSectionsMap j H E v) := by
  rw [affineRestrictionSectionsEquiv_apply, affineRestrictionSectionsMap_apply,
    evaluateAffineRestriction_def,
    globalSectionsBaseChangeLinearEquiv_tensorSectionsMap_eq_app,
    restrictPullbackHom_eq, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ← Iso.app_inv, ← Iso.app_hom, Iso.modules_hom_inv_id_app_apply]

/-- The submodule spanned by the pulled-back sections of a step, in the actual
restriction of the base-changed bundle. This definition also applies to a non-flat step. -/
def affineRestrictionStep (M : U.Modules) (P : Submodule R Γ((pullback j).obj M, ⊤)) :
    Submodule S Γ(B(M), ⊤) :=
  Submodule.span S ((fun v ↦ ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
    ((t).pullbackSections _ ⊤ v)) '' (P : Set _))

omit [Algebra R S] [U.Over (Spec (.of R))] [j.IsOver (Spec (.of R))] [IsAffine X] in
/-- The geometric step is generated by the pullbacks of all sections in the step. -/
theorem affineRestrictionStep_eq_span (M : U.Modules) (P : Submodule R Γ((pullback j).obj M, ⊤)) :
    affineRestrictionStep (S := S) (p := p) j M P =
      Submodule.span S ((fun v ↦ ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
        ((t).pullbackSections _ ⊤ v)) '' (P : Set _)) := by rfl

omit [Algebra R S] [U.Over (Spec (.of R))] [j.IsOver (Spec (.of R))] [IsAffine X] in
/-- Each generator belongs to the geometric step. -/
theorem pullbackSections_mem_affineRestrictionStep (M : U.Modules)
    {P : Submodule R Γ((pullback j).obj M, ⊤)} {v : Γ((pullback j).obj M, ⊤)} (hv : v ∈ P) :
    ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤ ((t).pullbackSections _ ⊤ v) ∈
      affineRestrictionStep (S := S) (p := p) j M P := by
  rw [affineRestrictionStep_eq_span]
  exact Submodule.subset_span (Set.mem_image_of_mem _ hv)

omit [Algebra R S] [U.Over (Spec (.of R))] [j.IsOver (Spec (.of R))] [IsAffine X] in
/-- Containment of a geometric step can be tested on its generators. -/
theorem affineRestrictionStep_le_iff (M : U.Modules) (P : Submodule R Γ((pullback j).obj M, ⊤))
    (N : Submodule S Γ(B(M), ⊤)) :
    affineRestrictionStep (S := S) (p := p) j M P ≤ N ↔
      ∀ v ∈ P, ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
        ((t).pullbackSections _ ⊤ v) ∈ N := by
  rw [affineRestrictionStep_eq_span, Submodule.span_le, Set.image_subset_iff]
  exact Iff.rfl

omit [Algebra R S] [U.Over (Spec (.of R))] [j.IsOver (Spec (.of R))] [IsAffine X] in
/-- Nested steps give nested geometric steps. -/
theorem affineRestrictionStep_mono (M : U.Modules)
    {P Q : Submodule R Γ((pullback j).obj M, ⊤)} (h : P ≤ Q) :
    affineRestrictionStep (S := S) (p := p) j M P ≤
      affineRestrictionStep (S := S) (p := p) j M Q :=
  (j.affineRestrictionStep_le_iff M P _).2 fun _ hv ↦
    j.pullbackSections_mem_affineRestrictionStep M (h hv)

omit [IsAffine X] in
/-- The image of the scalar extension of the step is precisely the geometric step. -/
theorem map_affineRestrictionSectionsMap_baseChange (M : U.Modules)
    (P : Submodule R Γ((pullback j).obj M, ⊤)) :
    (P.baseChange S).map (affineRestrictionSectionsMap j H M) =
      affineRestrictionStep (S := S) (p := p) j M P := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, affineRestrictionStep_eq_span,
    Submodule.map_coe,
    Set.image_image]
  congr 1
  apply Set.image_congr
  intro v _
  exact (affineRestrictionSectionsMap_tmul j H M 1 v).trans (one_smul S _)

variable (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (P : Submodule R Γ((pullback j).obj E, ⊤)) (Q : Submodule R Γ((pullback j).obj F, ⊤))

/-- On a step of a flag, the tensor image and the geometric image agree. -/
theorem image_affineRestrictionSectionsEquiv_map_evaluateAffineRestriction :
    (affineRestrictionSectionsEquiv j H F) ''
      (((P.baseChange S).map (evaluateAffineRestriction j H f)) : Set _) =
      ((pullback k).map f).app ⊤ '' (affineRestrictionStep (S := S) (p := p) j E P : Set _) := by
  rw [← map_affineRestrictionSectionsMap_baseChange j H, Submodule.map_coe, Submodule.map_coe,
    Set.image_image, Set.image_image]
  apply Set.image_congr
  exact fun v _ ↦ affineRestrictionSectionsEquiv_evaluateAffineRestriction j H f v

/-- Inclusion of the tensor images tests geometric incidence on the new base. -/
theorem map_evaluateAffineRestriction_le_iff :
    (P.baseChange S).map (evaluateAffineRestriction j H f) ≤ Q.baseChange S ↔
      Set.MapsTo (((pullback k).map f).app ⊤) (affineRestrictionStep (S := S) (p := p) j E P)
        (affineRestrictionStep (S := S) (p := p) j F Q) := by
  rw [Set.mapsTo_iff_image_subset,
    ← image_affineRestrictionSectionsEquiv_map_evaluateAffineRestriction j H,
    ← map_affineRestrictionSectionsMap_baseChange j H,
    ← affineRestrictionSectionsEquiv_toLinearMap j H F,
    Submodule.map_coe (affineRestrictionSectionsEquiv j H F).toLinearMap,
    LinearEquiv.coe_toLinearMap,
    Set.image_subset_image_iff (affineRestrictionSectionsEquiv j H F).injective]
  exact Iff.rfl

/-- Equality of the tensor images tests exact preservation of geometric steps. -/
theorem map_evaluateAffineRestriction_eq_iff :
    (P.baseChange S).map (evaluateAffineRestriction j H f) = Q.baseChange S ↔
      ((pullback k).map f).app ⊤ '' (affineRestrictionStep (S := S) (p := p) j E P : Set _) =
        (affineRestrictionStep (S := S) (p := p) j F Q : Set _) := by
  rw [← image_affineRestrictionSectionsEquiv_map_evaluateAffineRestriction j H,
    ← map_affineRestrictionSectionsMap_baseChange j H,
    ← affineRestrictionSectionsEquiv_toLinearMap j H F,
    Submodule.map_coe (affineRestrictionSectionsEquiv j H F).toLinearMap,
    LinearEquiv.coe_toLinearMap,
    (affineRestrictionSectionsEquiv j H F).injective.image_injective.eq_iff, SetLike.coe_set_eq]

end Sections

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules.Hom

attribute [local instance] Scheme.Hom.overBase Scheme.Hom.sndIsOver

open AlgebraicGeometry.Scheme.Hom

variable {α : Type*} {X : α → Scheme.{u}} {U V : Scheme.{u}} {p : V ⟶ U} {E F : U.Modules}
    {R S : Type u} [CommRing R] [CommRing S]
    [∀ i, (X i).Over (Spec (.of R))] [V.Over (Spec (.of S))]

/-- The restriction of a bundle map carries each chosen step into the
corresponding step. The steps on the new base are generated by pullbacks. -/
def MapsToAffineRestrictionSteps (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (j : ∀ i, X i ⟶ U)
    (A : ∀ i, Submodule R Γ((pullback (j i)).obj E, ⊤))
    (B : ∀ i, Submodule R Γ((pullback (j i)).obj F, ⊤)) : Prop :=
  ∀ i, Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
    (affineRestrictionStep (S := S) (p := p) (j i) E (A i))
    (affineRestrictionStep (S := S) (p := p) (j i) F (B i))

/-- The restriction of a bundle map carries each chosen step onto the
corresponding step, after extension of the coefficients. -/
def MapsOntoAffineRestrictionSteps (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (j : ∀ i, X i ⟶ U)
    (A : ∀ i, Submodule R Γ((pullback (j i)).obj E, ⊤))
    (B : ∀ i, Submodule R Γ((pullback (j i)).obj F, ⊤)) : Prop :=
  ∀ i, ((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤ ''
    (affineRestrictionStep (S := S) (p := p) (j i) E (A i) : Set _) =
    (affineRestrictionStep (S := S) (p := p) (j i) F (B i) : Set _)

variable {j : ∀ i, X i ⟶ U}
    {A : ∀ i, Submodule R Γ((pullback (j i)).obj E, ⊤)}
    {B : ∀ i, Submodule R Γ((pullback (j i)).obj F, ⊤)}

theorem mapsToAffineRestrictionSteps_iff (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    MapsToAffineRestrictionSteps (S := S) (p := p) f j A B ↔
      ∀ i, Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
        (affineRestrictionStep (S := S) (p := p) (j i) E (A i))
        (affineRestrictionStep (S := S) (p := p) (j i) F (B i)) := Iff.rfl

theorem mapsOntoAffineRestrictionSteps_iff (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B ↔
      ∀ i, ((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤ ''
        (affineRestrictionStep (S := S) (p := p) (j i) E (A i) : Set _) =
        (affineRestrictionStep (S := S) (p := p) (j i) F (B i) : Set _) := Iff.rfl

/-- The identity identifies every family of steps. -/
@[simp] theorem mapsOntoAffineRestrictionSteps_id :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) (𝟙 ((pullback p).obj E)) j A A := by
  intro i
  rw [CategoryTheory.Functor.map_id, Modules.Hom.id_app]
  exact Set.image_id _

/-- Exact preservation of the steps implies containment. -/
theorem MapsOntoAffineRestrictionSteps.mapsTo {f : (pullback p).obj E ⟶ (pullback p).obj F}
    (hf : MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B) :
    MapsToAffineRestrictionSteps (S := S) (p := p) f j A B :=
  fun i ↦ Set.mapsTo_iff_image_subset.mpr (hf i).le

/-- The identity preserves every family of steps. -/
@[simp] theorem mapsToAffineRestrictionSteps_id :
    MapsToAffineRestrictionSteps (S := S) (p := p) (𝟙 ((pullback p).obj E)) j A A :=
  mapsOntoAffineRestrictionSteps_id.mapsTo

/-- The zero map preserves any pair of step families. -/
@[simp] theorem mapsToAffineRestrictionSteps_zero :
    MapsToAffineRestrictionSteps (S := S) (p := p) (0 : (pullback p).obj E ⟶ (pullback p).obj F)
      j A B := by
  intro i x _
  rw [Functor.map_zero, Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
  exact Submodule.zero_mem _

/-- Sums of maps preserving the steps preserve the steps. -/
theorem MapsToAffineRestrictionSteps.add {f g : (pullback p).obj E ⟶ (pullback p).obj F}
    (hf : MapsToAffineRestrictionSteps (S := S) (p := p) f j A B)
    (hg : MapsToAffineRestrictionSteps (S := S) (p := p) g j A B) :
    MapsToAffineRestrictionSteps (S := S) (p := p) (f + g) j A B := by
  intro i x hx
  rw [Functor.map_add, Modules.Hom.add_app, AddCommGrpCat.hom_add_apply]
  exact (affineRestrictionStep (S := S) (p := p) (j i) F (B i)).add_mem (hf i hx) (hg i hx)

private theorem pullback_map_smul_app_top {W : Scheme.{u}} [W.Over (Spec (.of S))]
    (k : W ⟶ V) [k.IsOver (Spec (.of S))] {M N : V.Modules} (f : M ⟶ N)
    (r : S) (x : Γ((pullback k).obj M, ⊤)) :
    let := sectionsBaseModule S ((pullback k).obj N) ⊤
    ((pullback k).map (r • f)).app ⊤ x = r • ((pullback k).map f).app ⊤ x := by
  have h : k ≫ V ↘ Spec (.of S) = W ↘ Spec (.of S) ≫ Spec.map
      (CommRingCat.ofHom (RingHom.id S)) := by simp
  let := sectionsBaseModule S ((pullback k).obj M) ⊤
  let := sectionsBaseModule S ((pullback k).obj N) ⊤
  rw [pullback_map_smul_of_comp_eq h, RingHom.id_apply, ← appBaseLinearMap_apply S,
    _root_.map_smul, LinearMap.smul_apply, appBaseLinearMap_apply]

/-- Scalar multiples of maps preserving the steps preserve the steps. -/
theorem MapsToAffineRestrictionSteps.smul {f : (pullback p).obj E ⟶ (pullback p).obj F}
    (hf : MapsToAffineRestrictionSteps (S := S) (p := p) f j A B) (r : S) :
    MapsToAffineRestrictionSteps (S := S) (p := p) (r • f) j A B := by
  intro i x hx
  erw [pullback_map_smul_app_top _ f r,
    ← base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S _ _ r]
  exact (affineRestrictionStep (S := S) (p := p) (j i) F (B i)).smul_mem r (hf i hx)

/-- Multiplication by a unit preserves the image of every step, for arbitrary maps. -/
theorem MapsOntoAffineRestrictionSteps.units_smul {f : (pullback p).obj E ⟶ (pullback p).obj F}
    (hf : MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B) (u : Sˣ) :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) ((u : S) • f) j A B := by
  intro i
  refine Set.Subset.antisymm (Set.mapsTo_iff_image_subset.mp ((hf.mapsTo.smul u.val) i)) ?_
  intro y hy
  have hu := (affineRestrictionStep (S := S) (p := p) (j i) F (B i)).smul_mem
    (↑u⁻¹ : S) hy
  obtain ⟨x, hx, he⟩ := (hf i).ge hu
  refine ⟨x, hx, ?_⟩
  erw [pullback_map_smul_app_top _ f (u : S),
    ← base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S _ _ (u : S), he,
    smul_smul, Units.mul_inv, one_smul]

/-- Step preservation is closed under composition on the changed base. -/
theorem MapsToAffineRestrictionSteps.comp {G : U.Modules}
    {C : ∀ i, Submodule R Γ((pullback (j i)).obj G, ⊤)}
    {f : (pullback p).obj E ⟶ (pullback p).obj F} {g : (pullback p).obj F ⟶ (pullback p).obj G}
    (hg : MapsToAffineRestrictionSteps (S := S) (p := p) g j B C)
    (hf : MapsToAffineRestrictionSteps (S := S) (p := p) f j A B) :
    MapsToAffineRestrictionSteps (S := S) (p := p) (f ≫ g) j A C := by
  intro i x hx
  rw [Functor.map_comp, Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hg i (hf i hx)

/-- Step identifications compose on the changed base. -/
theorem MapsOntoAffineRestrictionSteps.comp {G : U.Modules}
    {C : ∀ i, Submodule R Γ((pullback (j i)).obj G, ⊤)}
    {f : (pullback p).obj E ⟶ (pullback p).obj F} {g : (pullback p).obj F ⟶ (pullback p).obj G}
    (hg : MapsOntoAffineRestrictionSteps (S := S) (p := p) g j B C)
    (hf : MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B) :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) (f ≫ g) j A C := by
  intro i
  rw [Functor.map_comp, Modules.Hom.comp_app, ConcreteCategory.coe_comp, Set.image_comp, hf i, hg i]

/-- An isomorphism identifies the steps exactly when it and its inverse
preserve them. The steps need not be direct summands. -/
theorem mapsOntoAffineRestrictionSteps_iff_mapsTo_and_mapsTo_inv
    (f : (pullback p).obj E ⟶ (pullback p).obj F) [IsIso f] :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B ↔
      MapsToAffineRestrictionSteps (S := S) (p := p) f j A B ∧
      MapsToAffineRestrictionSteps (S := S) (p := p) (inv f) j B A := by
  rw [mapsOntoAffineRestrictionSteps_iff, mapsToAffineRestrictionSteps_iff,
    mapsToAffineRestrictionSteps_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  let e := (pullback (Limits.pullback.snd (j i) p)).mapIso (asIso f)
  rw [Set.image_eq_iff_surjOn_mapsTo, and_comm]
  refine and_congr_right fun _ ↦ ⟨Set.LeftInvOn.mapsTo ?_, Set.RightInvOn.surjOn ?_⟩
  · exact fun x _ ↦ Iso.modules_hom_inv_id_app_apply e _ x
  · exact fun y _ ↦ Iso.modules_inv_hom_id_app_apply e _ y

/-- The inverse of an isomorphism identifying two families identifies them in reverse. -/
theorem MapsOntoAffineRestrictionSteps.inv {f : (pullback p).obj E ⟶ (pullback p).obj F} [IsIso f]
    (hf : MapsOntoAffineRestrictionSteps (S := S) (p := p) f j A B) :
    MapsOntoAffineRestrictionSteps (S := S) (p := p) (CategoryTheory.inv f) j B A := by
  rw [mapsOntoAffineRestrictionSteps_iff_mapsTo_and_mapsTo_inv, IsIso.inv_inv]
  exact ((mapsOntoAffineRestrictionSteps_iff_mapsTo_and_mapsTo_inv f).mp hf).symm

end AlgebraicGeometry.Scheme.Modules.Hom
