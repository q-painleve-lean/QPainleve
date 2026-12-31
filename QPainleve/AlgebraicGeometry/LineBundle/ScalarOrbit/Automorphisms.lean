/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Exact.Prod
public import QPainleve.AlgebraicGeometry.LineBundle.ScalarOrbit.Basic

/-! # The automorphism splitting given by a line of weight one -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidHom
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {Y : Scheme.{u}}
    (L : C ⥤ Core (InvertibleSheaf Y)) (s : Γ(Y, ⊤)ˣ →* Aut (𝟭 C))

variable (X : C)

/-- The character of the automorphism group on a line, without a choice of basis. -/
def lineCharacter : Aut X →* Γ(Y, ⊤)ˣ :=
  (L.obj X).of.unitsGlobalSectionsMulEquivCoreAut.symm.toMonoidHom.comp (L.mapAut X)

@[simp] theorem globalSectionsSmul_lineCharacter (b : Aut X) :
    globalSectionsSmul (L.obj X).of.obj (L.lineCharacter X b) =
      (L.map b.asIso.hom).iso.hom.hom := by
  simp [lineCharacter]
  rfl

variable {L s}

local notation "χ" => lineCharacter L X
local notation "e" => (MonoidHom.comp
  (Functor.mapAut (𝟭 C) (Functor.obj (evaluation C C) X)) s : _ →* Aut X)

/-- Weight one means that the character retracts the given action. -/
theorem HasWeightOne.leftInverse_lineCharacter (h : L.HasWeightOne s) :
    Function.LeftInverse χ e := by
  intro g
  apply Units.ext
  apply globalSectionsSmul_injective (L.obj X).of.obj
  rw [globalSectionsSmul_lineCharacter]
  exact h X g

variable (h : L.HasWeightOne s) {G : Type*} [Group G] {p : Aut X →* G}
    (hp : Function.Surjective p) (hk : p.ker = s.scalarSubgroup X)

/-- The class of an automorphism and its character can be prescribed independently. -/
def HasWeightOne.scalarOrbitAutProdEquiv :
    Aut X ≃* G × Γ(Y, ⊤)ˣ :=
  have hex : Function.MulExact e p := MonoidHom.mulExact_iff.mpr
    (hk.trans (s.scalarSubgroup_def X))
  hex.prodMulEquivOfLeftInverse hp (h.leftInverse_lineCharacter X)

local notation "E" => HasWeightOne.scalarOrbitAutProdEquiv X h hp hk

@[simp] theorem HasWeightOne.scalarOrbitAutProdEquiv_apply (b : Aut X) :
    E b = (p b, χ b) :=
  Function.MulExact.prodMulEquivOfLeftInverse_apply _ _ _ b

@[simp] theorem HasWeightOne.apply_scalarOrbitAutProdEquiv_symm
    (z : G × Γ(Y, ⊤)ˣ) :
    p ((E).symm z) = z.1 :=
  Function.MulExact.apply_prodMulEquivOfLeftInverse_symm_fst _ _ _ z

@[simp] theorem HasWeightOne.lineCharacter_scalarOrbitAutProdEquiv_symm
    (z : G × Γ(Y, ⊤)ˣ) :
    χ ((E).symm z) = z.2 :=
  Function.MulExact.apply_prodMulEquivOfLeftInverse_symm_snd _ _ _ z

/-- To lift a represented class, correct its representative by a single scalar. -/
@[simp] theorem HasWeightOne.scalarOrbitAutProdEquiv_symm_apply (b : Aut X) (u : Γ(Y, ⊤)ˣ) :
    (E).symm (p b, u) = b * (e) ((χ b)⁻¹ * u) :=
  Function.MulExact.prodMulEquivOfLeftInverse_symm_apply _ _ _ b u

/-- Lift an automorphism modulo scalars by requiring trivial action on the line. -/
def HasWeightOne.normalizedLift : G →* Aut X :=
  (E).symm.toMonoidHom.comp (MonoidHom.inl _ _)

local notation "n" => HasWeightOne.normalizedLift X h hp hk

@[simp] theorem HasWeightOne.apply_normalizedLift (b : G) :
    p (n b) = b := by
  simp [normalizedLift]

@[simp] theorem HasWeightOne.lineCharacter_normalizedLift (b : G) :
    χ (n b) = 1 := by
  simp [normalizedLift]

@[simp] theorem HasWeightOne.normalizedLift_apply (b : Aut X) :
    n (p b) = b * (e) ((χ b)⁻¹) := by
  simp [normalizedLift]

/-- The normalized representatives form the kernel of the character. -/
theorem HasWeightOne.range_normalizedLift :
    (n).range = (χ).ker := by
  ext b
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ MonoidHom.mem_ker.mpr
    (h.lineCharacter_normalizedLift X hp hk c), fun hb ↦ ⟨p b, ?_⟩⟩
  simp [MonoidHom.mem_ker.mp hb]

include h in
/-- Scalarity reduces to testing the automorphisms fixing the line. -/
theorem HasWeightOne.scalarSubgroup_eq_top_iff_ker_lineCharacter_eq_bot :
    s.scalarSubgroup X = ⊤ ↔ (χ).ker = ⊥ := by
  rw [scalarSubgroup_def, MonoidHom.range_eq_top, MonoidHom.ker_eq_bot_iff]
  have hi := h.leftInverse_lineCharacter X
  exact ⟨fun hs ↦ (hi.rightInverse_of_surjective hs).injective,
    fun hf ↦ (hi.rightInverse_of_injective hf).surjective⟩

end CategoryTheory.Functor
