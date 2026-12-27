/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Total

/-!
# Rescaling the homogeneous pieces of a twisted algebra

A change of the factor set by a coboundary identifies the two algebras
by multiplying each summand by its prescribed unit. This applies to the
square-root normalization of the quantum torus without trivializing any line.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Multiplicative TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

local notation "act" => RingHom.toMonoidHom (globalSectionsAction (𝟙_ X.Modules))

section Total

variable {M : Type} [AddMonoid M] [DecidableEq M]
    (F : Discrete M ⥤ X.Modules) [F.LaxMonoidal]
    (a b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet a] [IsFactorSet b]
    (c : Multiplicative M → Γ(X, ⊤)ˣ)
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j))

/-- Cohomologous twists give isomorphic direct sum algebras. -/
def twistedTotalIsoOfCoboundary : twistedTotal F a ≅ twistedTotal F b := by
  letI := F.twistRescale_isMonoidal act a b c hc
  exact Functor.totalMonMapIso (F.twistRescale act a b c)

@[reassoc (attr := simp)] theorem ιTwistedTotal_isoOfCoboundary_hom (i : M) :
    ιTwistedTotal F a i ≫ (twistedTotalIsoOfCoboundary F a b c hc).hom.hom =
      (F.obj (Discrete.mk i)).globalSectionsSmul (c (ofAdd i)) ≫ ιTwistedTotal F b i := by
  let := F.twistRescale_isMonoidal act a b c hc
  unfold twistedTotalIsoOfCoboundary
  erw [Functor.totalMonMapIso_hom, Functor.ιTotalMon_totalMonMap_hom,
    Functor.twistRescale_hom_app, scalarRightHom_globalSectionsAction]
  rfl

@[reassoc (attr := simp)] theorem ιTwistedTotal_isoOfCoboundary_inv (i : M) :
    ιTwistedTotal F b i ≫ (twistedTotalIsoOfCoboundary F a b c hc).inv.hom =
      (F.obj (Discrete.mk i)).globalSectionsSmul ↑(c (ofAdd i))⁻¹ ≫
        ιTwistedTotal F a i := by
  let := F.twistRescale_isMonoidal act a b c hc
  unfold twistedTotalIsoOfCoboundary
  erw [Functor.totalMonMapIso_inv, Functor.ιTotalMon_totalMonMap_hom,
    Functor.twistRescale_inv_app, scalarRightHom_globalSectionsAction]
  rfl

/-- Rescaling by a fixed cochain commutes with monoidal transformations of families. -/
@[reassoc] theorem twistedTotalIsoOfCoboundary_naturality
    {G : Discrete M ⥤ X.Modules} [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    twistedTotalMap a τ ≫ (twistedTotalIsoOfCoboundary G a b c hc).hom =
      (twistedTotalIsoOfCoboundary F a b c hc).hom ≫ twistedTotalMap b τ := by
  ext1
  apply GradedObject.total_hom_ext (X := (twist F a).gradedMon.X)
  intro i
  erw [Mon.comp_hom, Mon.comp_hom, ιTwistedTotal_twistedTotalMap_hom_assoc,
    ιTwistedTotal_isoOfCoboundary_hom, ιTwistedTotal_isoOfCoboundary_hom_assoc,
    ιTwistedTotal_twistedTotalMap_hom, globalSectionsSmul_naturality_assoc]

end Total

end AlgebraicGeometry.Scheme.Modules
