/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.Difference
public import TauCeti.Algebra.Module.LinearMap.Pullback

/-!
# Framed tangent classes of a difference connection

Use a global coefficient ring `R` and an algebra `S` of local expansions, which
can be a product for several ends. The endomorphisms `σ` and `τ` intertwine
under restriction. A global matrix `A` is written in the chosen frame on the
punctured chart. The submodule `J` encodes allowed finite-site variations and
`H` the horizontal changes of endpoint frames preserving the local type.

The first variation `F` of the global connection and the variation `u` of the
local frame lie in a fibre product. We compare this fibre product with actual
dual-number lifts equipped with an isomorphism to the fixed local model, and
identify equality of tangent classes with first-order gauge equivalence.
-/

public noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti

namespace QPainleve.ToricQConnection.FramedTangent

variable {K R S n : Type*} [CommSemiring K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Fintype n] [DecidableEq n]
    (A : GL n R) (σ : R →ₐ[K] R) (τ : S →ₐ[K] S) (r : R →ₐ[K] S)
    (J : Submodule K (Matrix n n R)) (H : Submodule K (Matrix n n S))

local notation "B" => GeneralLinearGroup.map (r : R →+* S) A
local notation "δ" => twistedDifference B τ
local notation "ρ" => r.mapMatrix.toLinearMap
local notation "ρJ" => r.mapMatrix.toLinearMap.comp J.subtype
local notation "σ₁" => GeneralLinearGroup.map (σ.dualNumberMap : DualNumber R →+* DualNumber R)
local notation "τ₁" => GeneralLinearGroup.map (τ.dualNumberMap : DualNumber S →+* DualNumber S)
local notation "r₁" => GeneralLinearGroup.map (r.dualNumberMap : DualNumber R →+* DualNumber S)

/-- A cocycle is a global allowed perturbation together with a chosen local primitive. -/
abbrev Cocycles := (ρJ).pullback δ

/-- The lifts of the connection and local comparison reducing to `A` and the identity.
The right logarithmic variation belongs to the prescribed finite-site space `J`.
The last equation identifies the local connection with the constant lift. -/
def IsFramedLift (L : GL n (DualNumber R)) (U : GL n (DualNumber S)) : Prop :=
  (∃ F : J, L = rightLift A F) ∧ U ∈ glDualNumberKernel n S ∧
    τ₁ U * rightLift B 0 = r₁ L * U

theorem isFramedLift_def (L : GL n (DualNumber R)) (U : GL n (DualNumber S)) :
    IsFramedLift A τ r J L U ↔
      (∃ F : J, L = rightLift A F) ∧ U ∈ glDualNumberKernel n S ∧
        τ₁ U * rightLift B 0 = r₁ L * U :=
  Iff.rfl

/-- Every solution of the additive local compatibility condition gives an actual
invertible lift and a compatible change of local frame, and conversely. -/
theorem isFramedLift_iff (F : J) (u : Matrix n n S) :
    IsFramedLift A τ r J (rightLift A F) (firstOrderMatrix 1 u) ↔
      (F, u) ∈ Cocycles A τ r J := by
  rw [IsFramedLift, map_rightLift, rightLift_gauge_iff, sub_zero, Cocycles,
    LinearMap.mem_pullback_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨F, rfl⟩, firstOrderMatrix_one_mem_glDualNumberKernel _, h⟩⟩

/-- A concrete lift with its local framing has unique cocycle coordinates. -/
theorem existsUnique_cocycle (L : GL n (DualNumber R)) (U : GL n (DualNumber S))
    (h : IsFramedLift A τ r J L U) :
    ∃! c : Cocycles A τ r J, L = rightLift A c.val.1 ∧ U = firstOrderMatrix 1 c.val.2 := by
  obtain ⟨⟨F, rfl⟩, hu, he⟩ := h
  obtain ⟨u, rfl⟩ := (mem_glDualNumberKernel_iff U).mp hu
  have hc := (isFramedLift_iff A τ r J F u).mp
    ⟨⟨F, rfl⟩, firstOrderMatrix_one_mem_glDualNumberKernel _, he⟩
  refine ⟨⟨(F, u), hc⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨⟨G, v⟩, _⟩ ⟨hG, hv⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (rightLift_injective A hG.symm))
    (firstOrderMatrix_injective 1 hv.symm))

variable (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b, twistedDifference A σ b ∈ J)
    (hH : ∀ l ∈ H, twistedDifference (GeneralLinearGroup.map (r : R →+* S) A) τ l = 0)

/-- The first arrow in the framed tangent complex. A global change `b` and a
horizontal local change `l` contribute `(∂b, r(b) − l)`. -/
def boundary (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b, twistedDifference A σ b ∈ J) (hH : ∀ l ∈ H, δ l = 0) :
    (Matrix n n R × H) →ₗ[K] Cocycles A τ r J :=
  (ρJ).pullbackLift δ
    (((twistedDifference A σ).codRestrict J hJ).comp (LinearMap.fst _ _ _))
    ((ρ).comp (LinearMap.fst _ _ _) - H.subtype.comp (LinearMap.snd _ _ _))
    (by
      apply LinearMap.ext
      intro v
      change r.mapMatrix (twistedDifference A σ v.1) = δ (r.mapMatrix v.1 - v.2)
      rw [map_twistedDifference A σ τ r hr, map_sub, hH _ v.2.property, sub_zero])

/-- Components of an infinitesimal change of frames in cocycle coordinates. -/
@[simp]
theorem boundary_apply (b : Matrix n n R) (l : H) :
    (boundary A σ τ r J H hr hJ hH (b, l)).val =
      (⟨twistedDifference A σ b, hJ b⟩, r.mapMatrix b - (l : Matrix n n S)) := by
  rw [boundary, LinearMap.coe_pullbackLift_apply]
  rfl

/-- The kernel of the first arrow consists of horizontal infinitesimal
automorphisms whose restriction agrees with the chosen local change. -/
theorem mem_ker_boundary_iff (b : Matrix n n R) (l : H) :
    (b, l) ∈ (boundary A σ τ r J H hr hJ hH).ker ↔
      twistedDifference A σ b = 0 ∧ r.mapMatrix b = l := by
  rw [LinearMap.mem_ker, ← Subtype.val_inj, boundary_apply]
  change ((⟨twistedDifference A σ b, hJ b⟩ : J), r.mapMatrix b - (l : Matrix n n S)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, ← Subtype.val_inj, sub_eq_zero]
  rfl

/-- Cocycle coordinates give a bijection with invertible framed lifts, including
the choice of an actual local identification. -/
def cocycleEquiv :
    Cocycles A τ r J ≃ {p : GL n (DualNumber R) × GL n (DualNumber S) //
      IsFramedLift A τ r J p.1 p.2} := by
  refine Equiv.ofBijective
    (fun c ↦ ⟨(rightLift A c.val.1, firstOrderMatrix 1 c.val.2),
      (isFramedLift_iff A τ r J _ _).mpr c.property⟩) ?_
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨⟨L, U⟩, h⟩
  simp only [← Subtype.val_inj, Prod.mk.injEq, eq_comm (b := L), eq_comm (b := U)]
  exact existsUnique_cocycle A τ r J L U h

@[simp]
theorem cocycleEquiv_val (c : Cocycles A τ r J) :
    (cocycleEquiv A τ r J c).val = (rightLift A c.val.1, firstOrderMatrix 1 c.val.2) := by rfl

/-- Actual changes of trivialisation and local frame reducing to the identity.
The local change is constrained to the prescribed infinitesimal subgroup `H`. -/
def GaugeEquivalent (L L' : GL n (DualNumber R)) (U U' : GL n (DualNumber S)) : Prop :=
  ∃ (g : GL n (DualNumber R)) (l : H), g ∈ glDualNumberKernel n R ∧
    σ₁ g * L = L' * g ∧ U' * firstOrderMatrix 1 l.val = r₁ g * U

theorem gaugeEquivalent_def (L L' : GL n (DualNumber R)) (U U' : GL n (DualNumber S)) :
    GaugeEquivalent σ r H L L' U U' ↔
      ∃ (g : GL n (DualNumber R)) (l : H), g ∈ glDualNumberKernel n R ∧
        σ₁ g * L = L' * g ∧ U' * firstOrderMatrix 1 l.val = r₁ g * U :=
  Iff.rfl

section Classes

variable {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (A : GL n R) (σ : R →ₐ[K] R) (τ : S →ₐ[K] S) (r : R →ₐ[K] S)
    (J : Submodule K (Matrix n n R)) (H : Submodule K (Matrix n n S))
    (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b, twistedDifference A σ b ∈ J)
    (hH : ∀ l ∈ H, twistedDifference (GeneralLinearGroup.map (r : R →+* S) A) τ l = 0)

/-- Two cocycles represent the same class in degree one exactly when the corresponding
dual-number lifts are related by a change of frames compatible with restriction. -/
theorem class_eq_iff (x y : Cocycles A τ r J) :
    (boundary A σ τ r J H hr hJ hH).range.mkQ y =
      (boundary A σ τ r J H hr hJ hH).range.mkQ x ↔
      GaugeEquivalent σ r H (rightLift A x.val.1) (rightLift A y.val.1)
        (firstOrderMatrix 1 x.val.2) (firstOrderMatrix 1 y.val.2) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_range]
  have he (b : Matrix n n R) (l : H) :
      boundary A σ τ r J H hr hJ hH (b, l) = y - x ↔
        y.val.1.val - x.val.1.val = twistedDifference A σ b ∧
          firstOrderMatrix 1 y.val.2 * firstOrderMatrix 1 l.val =
            GeneralLinearGroup.map (r.dualNumberMap : DualNumber R →+* DualNumber S)
              (firstOrderMatrix 1 b) * firstOrderMatrix 1 x.val.2 := by
    rw [map_firstOrderMatrix, map_one, firstOrderMatrix_mul, firstOrderMatrix_mul,
      one_mul, inv_one, Units.val_one, one_mul, mul_one, one_mul, mul_one,
      (firstOrderMatrix_injective _).eq_iff]
    rw [← Subtype.val_inj, boundary_apply, Prod.ext_iff,
      ← Subtype.val_inj]
    change twistedDifference A σ b = y.val.1.val - x.val.1.val ∧
      r.mapMatrix b - l.val = y.val.2 - x.val.2 ↔ _
    rw [eq_comm, sub_eq_sub_iff_add_eq_add, add_comm _ l.val, eq_comm (a := r.mapMatrix b + _)]
  constructor
  · rintro ⟨⟨b, l⟩, h⟩
    obtain ⟨h₁, h₂⟩ := (he b l).mp h
    exact ⟨_, l, firstOrderMatrix_one_mem_glDualNumberKernel b,
      (rightLift_gauge_iff A σ b _ _).mpr h₁, h₂⟩
  · rintro ⟨g, l, hg, h₁, h₂⟩
    obtain ⟨b, rfl⟩ := (mem_glDualNumberKernel_iff g).mp hg
    exact ⟨(b, l), (he b l).mpr ⟨(rightLift_gauge_iff A σ b _ _).mp h₁, h₂⟩⟩

end Classes

end QPainleve.ToricQConnection.FramedTangent
