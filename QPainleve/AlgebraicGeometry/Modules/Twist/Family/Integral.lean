/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Cocone
import TauCeti.Algebra.Group.Units.Basic

/-!
# Families of modules for the integral twist

The period on each base determines the factors from the oriented rank-two
lattice. No square root of the period, basis of the lattice or generator
of a weight line is part of the construction.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Module
open QPainleve.IntegralTorus

namespace AlgebraicGeometry.Scheme.Modules.WeightDiagram

universe u

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2) [DecidableEq (Dual ℤ N)]
    (D : WeightDiagram S (Dual ℤ N)) (q : ∀ X, Γ(S.obj X, ⊤)ˣ)
    (hq : ∀ {X Y : C} (f : X ⟶ Y), (S.map f).appTop (q Y) = (q X : Γ(S.obj X, ⊤)))

/-- The family of integral twists has ambient categories of actions as fibres.
The relative moduli problem also requires a quasicoherent underlying sheaf
and the filtration conditions. -/
abbrev integralFamily : Pseudofunctor.MonoidFamily (overDiagram S) :=
  D.twistedTotalFamily (fun X ↦ orientedFactor o hN (q X))
    (fun f i j ↦ by
      rw [orientedFactor_apply, orientedFactor_apply]
      exact Units.map_val_zpow (hq f) _)

/-- The integral twist of fixed weights, on all bases mapping to the vertex. -/
abbrev integralFamilyOfCocone (p : Cocone S)
    (L : Discrete (Dual ℤ N) ⥤ p.pt.Modules) [L.LaxMonoidal] (u : Γ(p.pt, ⊤)ˣ) :
    Pseudofunctor.MonoidFamily (overDiagram S) :=
  (ofCocone p L).integralFamily o hN
    (fun X ↦ Units.map (p.ι.app X).appTop.hom.toMonoidHom u)
    (fun {X Y} f ↦ by
      change ((S.map f) ≫ p.ι.app Y).appTop (u : Γ(p.pt, ⊤)) =
        (p.ι.app X).appTop (u : Γ(p.pt, ⊤))
      rw [p.w f])

end AlgebraicGeometry.Scheme.Modules.WeightDiagram
