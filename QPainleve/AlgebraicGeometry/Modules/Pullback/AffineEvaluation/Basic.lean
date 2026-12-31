/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Tensor

/-!
# Evaluation along an affine test scheme

Let `j : X ⟶ U` be a map over `Spec R` with `X` affine. Evaluate a morphism between
pullbacks to `V = U ×[Spec R] Spec S` on the sections of the restrictions to `X`,
extended from `R` to `S`. For example, `X` may be a finite infinitesimal neighbourhood
of a marked point. The result holds over arbitrary test algebras, even for non-flat `X`.

`map_evaluate_le_iff` and `map_evaluate_eq_iff` identify incidence and exact preservation
of flag steps in these coordinates with conditions on the actual restricted morphism.
-/

public noncomputable section

open CategoryTheory CategoryTheory.CommSq AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine scheme, global sections of a quasi-coherent module commute with
arbitrary base change in the canonical degree-zero comparison. -/
theorem bijective_cohomologyBaseChange_zero_of_isAffine
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {t : Y ⟶ X} [IsAffine X]
    (h : IsPullback t (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (M : X.Modules) [M.IsQuasicoherent] :
    Function.Bijective (cohomologyBaseChange h.toCommSq M 0) := by
  have := isIso_sectionsPullbackExtend_app h M (isAffineOpen_top X)
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend h.toCommSq M

variable {X U V : Scheme.{u}} {p : V ⟶ U} {j : X ⟶ U} {E F : U.Modules}

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [U.Over (Spec (.of R))] [V.Over (Spec (.of S))]
    [j.IsOver (Spec (.of R))]
    (H : IsPullback p (V ↘ Spec (.of S)) (U ↘ Spec (.of R)) (Spec.algebraMap R S))

namespace AffineRestriction

variable (j)

/-- Use the projection to the changed base through the second factor. -/
local instance overBase : (Limits.pullback j p).Over (Spec (.of S)) :=
  ⟨Limits.pullback.snd j p ≫ V ↘ Spec (.of S)⟩

local instance sndIsOver : (Limits.pullback.snd j p).IsOver (Spec (.of S)) :=
  ⟨rfl⟩

include H in
private theorem square :
    IsPullback (Limits.pullback.fst j p) (Limits.pullback j p ↘ Spec (.of S))
      (X ↘ Spec (.of R)) (Spec.algebraMap R S) := by
  have h := (IsPullback.of_hasPullback j p).paste_vert H
  rwa [HomIsOver.comp_over, HomIsOver.comp_over] at h

variable [IsAffine X] [F.IsQuasicoherent]

private theorem comparison (M : U.Modules) [M.IsQuasicoherent] :
    Function.Bijective (cohomologyBaseChange (square j H).toCommSq ((pullback j).obj M) 0) :=
  bijective_cohomologyBaseChange_zero_of_isAffine (square j H) _

/-- Linear evaluation of morphisms on the sections over an affine test scheme. -/
def evaluate :
    ((pullback p).obj E ⟶ (pullback p).obj F) →ₗ[S]
      S ⊗[R] Γ((pullback j).obj E, ⊤) →ₗ[S] S ⊗[R] Γ((pullback j).obj F, ⊤) where
  toFun f := tensorSectionsMap _ (comparison j H F)
    (restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq f)
  map_add' f g := by rw [restrictPullbackHom_add, map_add]
  map_smul' s f := by rw [restrictPullbackHom_smul, _root_.map_smul, RingHom.id_apply]

private theorem evaluate_def (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    evaluate j H f = tensorSectionsMap _ (comparison j H F)
      (restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq f) := rfl

@[simp]
theorem evaluate_id (E : U.Modules) [E.IsQuasicoherent] :
    evaluate j H (𝟙 ((pullback p).obj E)) = LinearMap.id := by
  rw [evaluate_def, restrictPullbackHom_id, tensorSectionsMap_id]

/-- Evaluation respects composition, including morphisms defined only after base change. -/
theorem evaluate_comp {G : U.Modules} [G.IsQuasicoherent]
    (f : (pullback p).obj E ⟶ (pullback p).obj F) (g : (pullback p).obj F ⟶ (pullback p).obj G) :
    evaluate j H (f ≫ g) = evaluate j H g ∘ₗ evaluate j H f := by
  rw [evaluate_def, evaluate_def, evaluate_def, restrictPullbackHom_comp,
    tensorSectionsMap_comp _ (comparison j H F)]

/-- Evaluating a map defined on the original scheme just extends its action on sections. -/
@[simp]
theorem evaluate_map_tmul (f : E ⟶ F) (s : S) (v : Γ((pullback j).obj E, ⊤)) :
    evaluate j H ((pullback p).map f) (s ⊗ₜ[R] v) = s ⊗ₜ[R] ((pullback j).map f).app ⊤ v := by
  rw [evaluate_def, restrictPullbackHom_map, tensorSectionsMap_map_tmul]

/-- An isomorphism induces a bijection on evaluations over any test algebra. -/
theorem bijective_evaluate [E.IsQuasicoherent]
    (f : (pullback p).obj E ⟶ (pullback p).obj F) [IsIso f] :
    Function.Bijective (evaluate j H f) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨evaluate j H (inv f), ?_, ?_⟩
  · intro x
    rw [← LinearMap.comp_apply, ← evaluate_comp, IsIso.hom_inv_id, evaluate_id, LinearMap.id_apply]
  · intro x
    rw [← LinearMap.comp_apply, ← evaluate_comp, IsIso.inv_hom_id, evaluate_id, LinearMap.id_apply]

variable {W : Scheme.{u}} {l : W ⟶ V} {q : W ⟶ U}
variable {T : Type u} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T)
    [W.Over (Spec (.of T))]
    (K : CommSq l (W ↘ Spec (.of T)) (V ↘ Spec (.of S)) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (L : IsPullback q (W ↘ Spec (.of T)) (U ↘ Spec (.of R)) (Spec.algebraMap R T))

include K in
/-- Evaluation is natural in the test algebra, without any descent assumption on the map. -/
theorem evaluate_modulesPullHom (w : l ≫ p = q)
    (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (v : S ⊗[R] Γ((pullback j).obj E, ⊤)) :
    evaluate j L (modulesPullHom f l q q w w) (φ.toLinearMap.rTensor _ v) =
      φ.toLinearMap.rTensor _ (evaluate j H f v) := by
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
  rw [evaluate_def, evaluate_def]
  rw [← modulesPullHom_restrictPullbackHom (IsPullback.of_hasPullback j p).flip.toCommSq
    _ f e w c]
  exact tensorSectionsMap_modulesPullHom _ _ φ P _ e _ _ _

private def globalSectionsIso (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] {M N : Y.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[A] Γ(N, ⊤) :=
  letI := LinearMap.CompatibleSMul.of_compHom (M := Γ(M, ⊤)) (N := Γ(N, ⊤))
    (σ := baseRingToGlobalSections A Y)
    (base_smul_globalSections A Y _) (base_smul_globalSections A Y _)
  have he : Function.Bijective (e.hom.appₗ ⊤) := by
    rw [show ⇑(e.hom.appₗ ⊤) = _ from funext (e.hom.appₗ_apply ⊤)]
    exact ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)
  (LinearEquiv.ofBijective (e.hom.appₗ ⊤) he).restrictScalars A

section Sections

local notation "t" => Limits.pullback.fst j p
local notation "k" => Limits.pullback.snd j p
local notation "sq" => IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback j p))
local notation "B(" M ")" =>
  CategoryTheory.Functor.obj (pullback k) (CategoryTheory.Functor.obj (pullback p) M)

/-- Identify the scalar extension of the original sections with the sections of the
base-changed module restricted to the base-changed test scheme. -/
def sectionsEquiv (M : U.Modules) [M.IsQuasicoherent] :
    S ⊗[R] Γ((pullback j).obj M, ⊤) ≃ₗ[S] Γ(B(M), ⊤) :=
  (globalSectionsBaseChangeLinearEquiv _ _ (comparison j H M)).trans
    (globalSectionsIso S ((pullbackCompIsoOfCommSq sq).app M).symm)

private theorem sectionsEquiv_apply (M : U.Modules) [M.IsQuasicoherent]
    (v : S ⊗[R] Γ((pullback j).obj M, ⊤)) :
    sectionsEquiv j H M v = ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
      (globalSectionsBaseChangeLinearEquiv _ _ (comparison j H M) v) := by
  exact Hom.appₗ_apply ((pullbackCompIsoOfCommSq sq).inv.app M) ⊤ _

/-- On original sections, the comparison is geometric pullback and the canonical
identification of the two orders of pullback. -/
theorem sectionsEquiv_one_tmul (M : U.Modules) [M.IsQuasicoherent]
    (v : Γ((pullback j).obj M, ⊤)) :
    sectionsEquiv j H M (1 ⊗ₜ[R] v) = ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
      ((t).pullbackSections _ ⊤ v) := by
  rw [sectionsEquiv_apply, globalSectionsBaseChangeLinearEquiv_one_tmul]

variable [E.IsQuasicoherent]

/-- Evaluation computes the actual restriction to the test scheme. -/
theorem sectionsEquiv_evaluate (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (v : S ⊗[R] Γ((pullback j).obj E, ⊤)) :
    sectionsEquiv j H F (evaluate j H f v) =
      ((pullback k).map f).app ⊤ (sectionsEquiv j H E v) := by
  rw [sectionsEquiv_apply, sectionsEquiv_apply, evaluate_def,
    globalSectionsBaseChangeLinearEquiv_tensorSectionsMap _ _ (comparison j H E),
    restrictPullbackHom_eq, Hom.comp_app, ConcreteCategory.comp_apply,
    Hom.comp_app, ConcreteCategory.comp_apply,
    ← Iso.app_inv, ← Iso.app_hom, Iso.modules_hom_inv_id_app_apply]

/-- The submodule spanned by the pulled-back sections of a step, in the actual
restriction of the base-changed bundle. This definition also applies to a non-flat step. -/
def pulledStep (M : U.Modules) (P : Submodule R Γ((pullback j).obj M, ⊤)) :
    Submodule S Γ(B(M), ⊤) :=
  Submodule.span S ((fun v ↦ ((pullbackCompIsoOfCommSq sq).inv.app M).app ⊤
    ((t).pullbackSections _ ⊤ v)) '' (P : Set _))

/-- The image of the scalar extension of the step is precisely the geometric step. -/
theorem map_sectionsEquiv_baseChange (M : U.Modules) [M.IsQuasicoherent]
    (P : Submodule R Γ((pullback j).obj M, ⊤)) :
    (P.baseChange S).map (sectionsEquiv j H M).toLinearMap =
      pulledStep (S := S) (p := p) j M P := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, pulledStep, Submodule.map_coe,
    Set.image_image]
  congr 1
  apply Set.image_congr
  intro v _
  exact sectionsEquiv_one_tmul j H M v

variable (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (P : Submodule R Γ((pullback j).obj E, ⊤)) (Q : Submodule R Γ((pullback j).obj F, ⊤))

/-- On a step of a flag, the tensor image and the geometric image agree. -/
theorem image_sectionsEquiv_map_evaluate :
    (sectionsEquiv j H F) '' (((P.baseChange S).map (evaluate j H f)) : Set _) =
      ((pullback k).map f).app ⊤ '' (pulledStep (S := S) (p := p) j E P : Set _) := by
  rw [← map_sectionsEquiv_baseChange j H, Submodule.map_coe, Submodule.map_coe,
    Set.image_image, Set.image_image]
  apply Set.image_congr
  exact fun v _ ↦ sectionsEquiv_evaluate j H f v

/-- Inclusion of the tensor images tests geometric incidence on the new base. -/
theorem map_evaluate_le_iff :
    (P.baseChange S).map (evaluate j H f) ≤ Q.baseChange S ↔
      Set.MapsTo (((pullback k).map f).app ⊤) (pulledStep (S := S) (p := p) j E P)
        (pulledStep (S := S) (p := p) j F Q) := by
  rw [Set.mapsTo_iff_image_subset, ← image_sectionsEquiv_map_evaluate j H,
    ← map_sectionsEquiv_baseChange j H, Submodule.map_coe (sectionsEquiv j H F).toLinearMap,
    LinearEquiv.coe_toLinearMap, Set.image_subset_image_iff (sectionsEquiv j H F).injective]
  exact Iff.rfl

/-- Equality of the tensor images tests exact preservation of geometric steps. -/
theorem map_evaluate_eq_iff :
    (P.baseChange S).map (evaluate j H f) = Q.baseChange S ↔
      ((pullback k).map f).app ⊤ '' (pulledStep (S := S) (p := p) j E P : Set _) =
        (pulledStep (S := S) (p := p) j F Q : Set _) := by
  rw [← image_sectionsEquiv_map_evaluate j H, ← map_sectionsEquiv_baseChange j H,
    Submodule.map_coe (sectionsEquiv j H F).toLinearMap, LinearEquiv.coe_toLinearMap,
    (sectionsEquiv j H F).injective.image_injective.eq_iff, SetLike.coe_set_eq]

end Sections

end AffineRestriction

end AlgebraicGeometry.Scheme.Modules
