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

section Family

variable {M : Type*} (F : Discrete M ⥤ X.Modules) (a b : M → M → Γ(X, ⊤)ˣ)
    (c : M → Γ(X, ⊤)ˣ)

/-- The degreewise change of normalization by global units. -/
def twistRescale : twist F a ≅ twist F b :=
  Discrete.natIso (fun i ↦
    { hom := (F.obj i).globalSectionsSmul (c i.as)
      inv := (F.obj i).globalSectionsSmul ↑(c i.as)⁻¹
      hom_inv_id := globalSectionsSmul_units_comp_inv _ _
      inv_hom_id := globalSectionsSmul_units_inv_comp _ _ })

@[simp] theorem twistRescale_hom_app (i : Discrete M) :
    (twistRescale F a b c).hom.app i = (F.obj i).globalSectionsSmul (c i.as) := by rfl

@[simp] theorem twistRescale_inv_app (i : Discrete M) :
    (twistRescale F a b c).inv.app i = (F.obj i).globalSectionsSmul ↑(c i.as)⁻¹ := by rfl

/-- The factor set relation makes the rescaling monoidal. -/
theorem twistRescale_isMonoidal [Monoid M] [F.LaxMonoidal] [IsFactorSet a] [IsFactorSet b]
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j)) :
    NatTrans.IsMonoidal (twistRescale F a b c).hom where
  unit := by
    have hc1 := TwistedMonoidAlgebra.eq_one_of_coboundary b a c hc
    rw [twistRescale_hom_app, Functor.twist_ε, Functor.twist_ε]
    change ε F ≫ (F.obj _).globalSectionsSmul (c 1) = ε F
    rw [hc1, Units.val_one, globalSectionsSmul_one, Category.comp_id]
  tensor i j := by
    rw [twistRescale_hom_app, twistRescale_hom_app, twistRescale_hom_app, twist_μ, twist_μ]
    erw [tensorHom_globalSectionsSmul, globalSectionsSmul_naturality_assoc, Category.assoc,
      ← globalSectionsSmul_mul, ← globalSectionsSmul_mul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, mul_comm (c (i ⊗ j).as), hc i.as j.as]

end Family

section Total

variable {M : Type} [AddMonoid M] [DecidableEq M]
    (F : Discrete (Multiplicative M) ⥤ X.Modules) [F.LaxMonoidal]
    (a b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet a] [IsFactorSet b]
    (c : Multiplicative M → Γ(X, ⊤)ˣ)
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j))

/-- Cohomologous twists give isomorphic direct sum algebras. -/
def twistedTotalIsoOfCoboundary : twistedTotal F a ≅ twistedTotal F b := by
  letI := twistRescale_isMonoidal F a b c hc
  exact Functor.totalMonMapIso (twistRescale F a b c)

@[reassoc (attr := simp)] theorem ιTwistedTotal_isoOfCoboundary_hom (i : M) :
    ιTwistedTotal F a i ≫ (twistedTotalIsoOfCoboundary F a b c hc).hom.hom =
      (F.obj (Discrete.mk (ofAdd i))).globalSectionsSmul (c (ofAdd i)) ≫ ιTwistedTotal F b i := by
  let := twistRescale_isMonoidal F a b c hc
  unfold twistedTotalIsoOfCoboundary
  erw [Functor.totalMonMapIso_hom, Functor.ιTotalMon_totalMonMap_hom, twistRescale_hom_app]
  rfl

@[reassoc (attr := simp)] theorem ιTwistedTotal_isoOfCoboundary_inv (i : M) :
    ιTwistedTotal F b i ≫ (twistedTotalIsoOfCoboundary F a b c hc).inv.hom =
      (F.obj (Discrete.mk (ofAdd i))).globalSectionsSmul ↑(c (ofAdd i))⁻¹ ≫
        ιTwistedTotal F a i := by
  let := twistRescale_isMonoidal F a b c hc
  unfold twistedTotalIsoOfCoboundary
  erw [Functor.totalMonMapIso_inv, Functor.ιTotalMon_totalMonMap_hom, twistRescale_inv_app]
  rfl

end Total

end AlgebraicGeometry.Scheme.Modules
