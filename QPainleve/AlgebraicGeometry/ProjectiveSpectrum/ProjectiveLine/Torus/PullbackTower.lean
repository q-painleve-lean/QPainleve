/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.LaurentBaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Tower compatibility tested on torus sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "π" => baseChangeProjection R S
local notation "B(" M ")" => Functor.obj (pullback π) M

variable (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "w" => baseChangeProjection_comp_baseChangeProjection R S A
local notation "C(" M ")" => Functor.obj (pullback (baseChangeProjection S A)) M
local notation "D₁(" M ")" => Functor.obj (pullback (baseChangeProjection R A)) M

variable (M : (projectiveLine R).Modules)

/-- The comparison on the identity coefficient extension fixes every torus section. -/
@[simp↓] theorem pullbackId_hom_app_baseChangeTorusSections (x : Γ(M, U(R))) :
    ((pullbackCongr (baseChangeProjection_self R)).hom.app M ≫
      (pullbackId (projectiveLine R)).hom.app M).app U(R) (baseChangeTorusSections R M x) = x := by
  rw [Hom.comp_app, ConcreteCategory.comp_apply, baseChangeTorusSections_apply,
    Scheme.Hom.pullbackSectionsLE_congr]
  exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_self (𝟙 _) M U(R) x)).trans
    (Scheme.Hom.pullbackSections_id M U(R) x)

/-- The comparison for a tower sends a twice pulled back torus section to its direct pullback. -/
@[simp↓] theorem pullbackCompIsoOfEq_hom_app_baseChangeTorusSections (x : Γ(M, U(R))) :
    ((pullbackCompIsoOfEq w).hom.app M).app U(A)
      (baseChangeTorusSections A B(M) (baseChangeTorusSections S M x)) =
        baseChangeTorusSections A M x := by
  simp only [baseChangeTorusSections_apply, pullbackCompIsoOfEq_hom_app_pullbackSectionsLE]

/-- The inverse comparison sends direct pullbacks to successive pullbacks. -/
@[simp↓] theorem pullbackCompIsoOfEq_inv_app_baseChangeTorusSections (x : Γ(M, U(R))) :
    ((pullbackCompIsoOfEq w).inv.app M).app U(A) (baseChangeTorusSections A M x) =
      baseChangeTorusSections A B(M) (baseChangeTorusSections S M x) := by
  rw [← pullbackCompIsoOfEq_hom_app_baseChangeTorusSections S A M x]
  exact Iso.modules_hom_inv_id_app_apply ((pullbackCompIsoOfEq w).app M) _ _

variable {M} {N : (projectiveLine S).Modules} {P : (projectiveLine A).Modules}

/-- A triangle of bundle maps over a tower commutes exactly when it commutes on
the sections over the original torus. -/
theorem pullback_map_comp_eq_iff_forall_baseChangeTorusSections [M.IsQuasicoherent]
    (hp : ∀ i, Function.Injective (P.presheaf.map (homOfLE (inf_basicOpen_coord_le A i)).op))
    (φ : B(M) ⟶ N) (ψ : C(N) ⟶ P) (χ : D₁(M) ⟶ P) :
    (pullback (baseChangeProjection S A)).map φ ≫ ψ =
      (pullbackCompIsoOfEq w).hom.app M ≫ χ ↔
    ∀ x, ψ.app U(A) (baseChangeTorusSections A N (φ.app U(S) (baseChangeTorusSections S M x))) =
      χ.app U(A) (baseChangeTorusSections A M x) := by
  let e := (pullbackCompIsoOfEq w).app M
  change (_ = e.hom ≫ χ) ↔ _
  rw [← e.inv_comp_eq]
  change ((pullbackCompIsoOfEq w).inv.app M ≫ _ = χ) ↔ _
  constructor
  · intro h x
    rw [← h, Hom.comp_app, ConcreteCategory.comp_apply,
      pullbackCompIsoOfEq_inv_app_baseChangeTorusSections, Hom.comp_app,
      ConcreteCategory.comp_apply, baseChangeTorusSections_naturality]
  · intro h
    apply baseChangeTorusSections_hom_ext A M hp
    intro x
    rw [Hom.comp_app, ConcreteCategory.comp_apply,
      pullbackCompIsoOfEq_inv_app_baseChangeTorusSections, Hom.comp_app,
      ConcreteCategory.comp_apply, baseChangeTorusSections_naturality, h]

end TauCeti.AlgebraicGeometry.projectiveLine
