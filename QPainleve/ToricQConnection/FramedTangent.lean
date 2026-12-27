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
punctured chart. The submodules `P` and `J` encode
permitted global gauges and finite-site variations. The submodule `H` consists
of horizontal changes of endpoint frames preserving the local type.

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
    (J P : Submodule K (Matrix n n R)) (H : Submodule K (Matrix n n S))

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
    τ₁ U * GeneralLinearGroup.map (TrivSqZeroExt.inlHom S S) B = r₁ L * U

theorem isFramedLift_def (L : GL n (DualNumber R)) (U : GL n (DualNumber S)) :
    IsFramedLift A τ r J L U ↔
      (∃ F : J, L = rightLift A F) ∧ U ∈ glDualNumberKernel n S ∧
        τ₁ U * GeneralLinearGroup.map (TrivSqZeroExt.inlHom S S) B = r₁ L * U :=
  Iff.rfl

/-- Every solution of the additive local compatibility condition gives an actual
invertible lift and a compatible change of local frame, and conversely. -/
theorem isFramedLift_iff (F : J) (u : Matrix n n S) :
    IsFramedLift A τ r J (rightLift A F) (firstOrderMatrix 1 u) ↔
      (F, u) ∈ Cocycles A τ r J := by
  rw [IsFramedLift, ← rightLift_zero, map_rightLift, rightLift_gauge_iff, sub_zero, Cocycles,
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
    (hJ : ∀ b ∈ P, twistedDifference A σ b ∈ J)
    (hH : ∀ l ∈ H, twistedDifference (GeneralLinearGroup.map (r : R →+* S) A) τ l = 0)

/-- The first arrow in the framed tangent complex. A global change `b` and a
horizontal local change `l` contribute `(∂b, r(b) − l)`. -/
def boundary (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b ∈ P, twistedDifference A σ b ∈ J) (hH : ∀ l ∈ H, δ l = 0) :
    (P × H) →ₗ[K] Cocycles A τ r J :=
  (ρJ).pullbackLift δ
    (((twistedDifference A σ).restrict hJ).comp (LinearMap.fst _ _ _))
    (((ρ).comp P.subtype).comp (LinearMap.fst _ _ _) - H.subtype.comp (LinearMap.snd _ _ _))
    (by
      apply LinearMap.ext
      intro v
      change r.mapMatrix (twistedDifference A σ v.1) = δ (r.mapMatrix v.1.val - v.2.val)
      rw [map_twistedDifference A σ τ r hr, map_sub, hH _ v.2.property, sub_zero]
      rfl)

/-- Components of an infinitesimal change of frames in cocycle coordinates. -/
@[simp]
theorem boundary_apply (b : P) (l : H) :
    (boundary A σ τ r J P H hr hJ hH (b, l)).val =
      (⟨twistedDifference A σ b, hJ b b.property⟩, r.mapMatrix b - (l : Matrix n n S)) := by
  rw [boundary, LinearMap.coe_pullbackLift_apply]
  rfl

/-- The kernel of the first arrow consists of horizontal infinitesimal
automorphisms whose restriction agrees with the chosen local change. -/
theorem mem_ker_boundary_iff (b : P) (l : H) :
    (b, l) ∈ (boundary A σ τ r J P H hr hJ hH).ker ↔
      twistedDifference A σ b = 0 ∧ r.mapMatrix b.val = l.val := by
  rw [LinearMap.mem_ker, ← Subtype.val_inj, boundary_apply]
  change ((⟨twistedDifference A σ b, hJ b b.property⟩ : J),
    r.mapMatrix b - (l : Matrix n n S)) = (0, 0) ↔ _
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

/-- Infinitesimal changes of the global and local frames, constrained by
the allowed gauges `P` and horizontal local changes `H`. -/
def GaugeEquivalent (L L' : GL n (DualNumber R)) (U U' : GL n (DualNumber S)) : Prop :=
  ∃ (b : P) (l : H), σ₁ (firstOrderMatrix 1 b.val) * L = L' * firstOrderMatrix 1 b.val ∧
    U' * firstOrderMatrix 1 l.val = r₁ (firstOrderMatrix 1 b.val) * U

theorem gaugeEquivalent_def (L L' : GL n (DualNumber R)) (U U' : GL n (DualNumber S)) :
    GaugeEquivalent σ r P H L L' U U' ↔
      ∃ (b : P) (l : H), σ₁ (firstOrderMatrix 1 b.val) * L = L' * firstOrderMatrix 1 b.val ∧
        U' * firstOrderMatrix 1 l.val = r₁ (firstOrderMatrix 1 b.val) * U :=
  Iff.rfl

namespace GaugeEquivalent

variable {L L' L'' : GL n (DualNumber R)} {U U' U'' : GL n (DualNumber S)}

/-- Both identity changes belong to the allowed infinitesimal spaces. -/
@[simp] theorem refl (L : GL n (DualNumber R)) (U : GL n (DualNumber S)) :
    GaugeEquivalent σ r P H L L U U :=
  ⟨0, 0, by simp, by simp⟩

variable {σ r P H}

/-- Composing changes of frames adds the infinitesimal changes in each space. -/
theorem trans (h : GaugeEquivalent σ r P H L L' U U')
    (h' : GaugeEquivalent σ r P H L' L'' U' U'') : GaugeEquivalent σ r P H L L'' U U'' := by
  obtain ⟨b, l, hb, hl⟩ := h
  obtain ⟨b', l', hb', hl'⟩ := h'
  refine ⟨b' + b, l' + l, ?_, ?_⟩
  · have he := calc
      σ₁ (firstOrderMatrix 1 b'.val * firstOrderMatrix 1 b.val) * L =
          σ₁ (firstOrderMatrix 1 b'.val) * (L' * firstOrderMatrix 1 b.val) := by
            rw [map_mul, mul_assoc, hb]
      _ = L'' * (firstOrderMatrix 1 b'.val * firstOrderMatrix 1 b.val) := by
            rw [← mul_assoc, hb', mul_assoc]
    simpa [firstOrderMatrix_mul] using he
  · have he := calc
      U'' * (firstOrderMatrix 1 l'.val * firstOrderMatrix 1 l.val) =
          r₁ (firstOrderMatrix 1 b'.val) * (r₁ (firstOrderMatrix 1 b.val) * U) := by
            rw [← mul_assoc, hl', mul_assoc, hl]
      _ = r₁ (firstOrderMatrix 1 b'.val * firstOrderMatrix 1 b.val) * U := by
            rw [map_mul, mul_assoc]
    simpa [firstOrderMatrix_mul] using he

end GaugeEquivalent

include hr hJ hH in
private theorem boundary_add_eq_iff (b : P) (l : H) (x y : Cocycles A τ r J) :
    boundary A σ τ r J P H hr hJ hH (b, l) + x = y ↔
      σ₁ (firstOrderMatrix 1 b.val) * rightLift A x.val.1 =
        rightLift A y.val.1 * firstOrderMatrix 1 b.val ∧
      firstOrderMatrix 1 y.val.2 * firstOrderMatrix 1 l.val =
        r₁ (firstOrderMatrix 1 b.val) * firstOrderMatrix 1 x.val.2 := by
  rw [rightLift_gauge_iff, map_firstOrderMatrix, map_one, firstOrderMatrix_mul,
    firstOrderMatrix_mul, one_mul, inv_one, Units.val_one, one_mul, mul_one, one_mul, mul_one,
    (firstOrderMatrix_injective _).eq_iff]
  rw [← Subtype.val_inj, Submodule.coe_add, boundary_apply, Prod.ext_iff, ← Subtype.val_inj]
  change twistedDifference A σ b + x.val.1.val = y.val.1.val ∧
    r.mapMatrix b.val - l.val + x.val.2 = y.val.2 ↔ _
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, eq_comm (a := r.mapMatrix b.val + _),
    sub_eq_iff_eq_add, eq_comm]

section

variable {A σ τ r J P H} {L L' : GL n (DualNumber R)} {U U' : GL n (DualNumber S)}

/-- Admissible changes of global and local frames transport compatible lifts.
In cocycle coordinates their effect is addition of the boundary. -/
theorem GaugeEquivalent.isFramedLift (h : GaugeEquivalent σ r P H L L' U U')
    (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b ∈ P, twistedDifference A σ b ∈ J) (hH : ∀ l ∈ H, δ l = 0)
    (hL : IsFramedLift A τ r J L U) : IsFramedLift A τ r J L' U' := by
  obtain ⟨x, ⟨rfl, rfl⟩, _⟩ := existsUnique_cocycle A τ r J L U hL
  obtain ⟨b, l, hb, hl⟩ := h
  let y := boundary A σ τ r J P H hr hJ hH (b, l) + x
  obtain ⟨h₁, h₂⟩ := (boundary_add_eq_iff A σ τ r J P H hr hJ hH b l x y).mp rfl
  rw [mul_right_cancel (hb.symm.trans h₁), mul_right_cancel (hl.trans h₂.symm)]
  exact (isFramedLift_iff A τ r J _ _).mpr y.property

end

section Classes

variable {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (A : GL n R) (σ : R →ₐ[K] R) (τ : S →ₐ[K] S) (r : R →ₐ[K] S)
    (J P : Submodule K (Matrix n n R)) (H : Submodule K (Matrix n n S))
    (hr : τ.comp r = r.comp σ)
    (hJ : ∀ b ∈ P, twistedDifference A σ b ∈ J)
    (hH : ∀ l ∈ H, twistedDifference (GeneralLinearGroup.map (r : R →+* S) A) τ l = 0)

/-- Inverting a permissible change of frames reverses gauge equivalence. -/
theorem GaugeEquivalent.symm
    {σ : R →ₐ[K] R} {r : R →ₐ[K] S}
    {P : Submodule K (Matrix n n R)} {H : Submodule K (Matrix n n S)}
    {L L' : GL n (DualNumber R)} {U U' : GL n (DualNumber S)}
    (h : GaugeEquivalent σ r P H L L' U U') : GaugeEquivalent σ r P H L' L U' U := by
  obtain ⟨b, l, hb, hl⟩ := h
  refine ⟨-b, -l, ?_, ?_⟩
  · rw [Submodule.coe_neg, ← firstOrderMatrix_one_inv, map_inv, inv_mul_eq_iff_eq_mul,
      ← mul_assoc, hb, mul_inv_cancel_right]
  · rw [Submodule.coe_neg, Submodule.coe_neg, ← firstOrderMatrix_one_inv,
      ← firstOrderMatrix_one_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc,
      hl, inv_mul_cancel_left]

/-- Framed lifts modulo the permitted changes of frames. -/
def gaugeSetoid : Setoid (GL n (DualNumber R) × GL n (DualNumber S)) where
  r x y := GaugeEquivalent σ r P H x.1 y.1 x.2 y.2
  iseqv := ⟨fun _ ↦ GaugeEquivalent.refl σ r P H _ _,
    fun h ↦ GaugeEquivalent.symm h, fun h h' ↦ h.trans h'⟩

@[simp] theorem gaugeSetoid_rel (x y : GL n (DualNumber R) × GL n (DualNumber S)) :
    (gaugeSetoid σ r P H).r x y ↔ GaugeEquivalent σ r P H x.1 y.1 x.2 y.2 :=
  Iff.rfl

/-- Two cocycles represent the same class in degree one exactly when the corresponding
dual-number lifts are related by a change of frames compatible with restriction. -/
theorem class_eq_iff (x y : Cocycles A τ r J) :
    (boundary A σ τ r J P H hr hJ hH).range.mkQ y =
      (boundary A σ τ r J P H hr hJ hH).range.mkQ x ↔
      GaugeEquivalent σ r P H (rightLift A x.val.1) (rightLift A y.val.1)
        (firstOrderMatrix 1 x.val.2) (firstOrderMatrix 1 y.val.2) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨b, l⟩, h⟩
    exact ⟨b, l, (boundary_add_eq_iff A σ τ r J P H hr hJ hH b l x y).mp
      (eq_sub_iff_add_eq.mp h)⟩
  · rintro ⟨b, l, h⟩
    exact ⟨(b, l), eq_sub_iff_add_eq.mpr
      ((boundary_add_eq_iff A σ τ r J P H hr hJ hH b l x y).mpr h)⟩

end Classes

end QPainleve.ToricQConnection.FramedTangent
