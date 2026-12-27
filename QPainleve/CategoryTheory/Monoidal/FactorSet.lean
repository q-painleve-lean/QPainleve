/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Twisting graded multiplication by a factor set

For a lax monoidal functor out of a discrete monoid, a normalized factor set
rescales each multiplication by a unit. The scalars act through endomorphisms
of the tensor unit. Braiding lets them act through either tensor factor.
-/

public noncomputable section

open CategoryTheory Multiplicative MonoidalCategory TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {M C R : Type*} [Category C] [MonoidalCategory C] [CommSemiring R]
    (F : Discrete M ⥤ C) (ρ : R →* End (𝟙_ C)) (a : Multiplicative M → Multiplicative M → Rˣ)

namespace Functor

/-- Keep each homogeneous object and twist the multiplication of degrees `m`
and `n` by the scalar `a m n`. -/
@[expose] def twist (_ρ : R →* End (𝟙_ C)) (_a : Multiplicative M → Multiplicative M → Rˣ) :
    Discrete M ⥤ C := F

/-- The twist preserves each homogeneous object. -/
@[simp] theorem twist_obj (m : Discrete M) : (F.twist ρ a).obj m = F.obj m := rfl

section Multiplication
variable [AddMonoid M] [BraidedCategory C] [IsFactorSet a]

-- For strong functors, prefer the projection of the monoidal structure below.
instance (priority := low) twistLaxMonoidal [F.LaxMonoidal] : (twist F ρ a).LaxMonoidal :=
  show F.LaxMonoidal from {
    ε := ε F
    μ m n := μ F m n ≫ (scalarRightHom (F.obj (m ⊗ n)) (ρ ↑(a (ofAdd m.as) (ofAdd n.as)))).asHom
    μ_natural_left {m n} f x := by
      obtain rfl : m = n := Discrete.ext (Discrete.eq_of_hom f)
      rw [Subsingleton.elim f (𝟙 _)]
      simp
    μ_natural_right {m n} x f := by
      obtain rfl : m = n := Discrete.ext (Discrete.eq_of_hom f)
      rw [Subsingleton.elim f (𝟙 _)]
      simp
    associativity m n l := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        End.whiskerLeft_scalarRightHom, End.scalarRightHom_whiskerRight, Category.assoc]
      rw [End.scalarRightHom_naturality_assoc _ (μ F (m ⊗ n) l),
        End.scalarRightHom_naturality_assoc _ (μ F m (n ⊗ l)),
        End.scalarRightHom_naturality _ (F.map (α_ m n l).hom),
        End.scalarRightHom_naturality_assoc _ (F.map (α_ m n l).hom),
        ← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      have hc : (a (ofAdd (m ⊗ n).as) (ofAdd l.as) : R) * a (ofAdd m.as) (ofAdd n.as) =
          (a (ofAdd m.as) (ofAdd (n ⊗ l).as) : R) * a (ofAdd n.as) (ofAdd l.as) := by
        exact (congrArg Units.val (IsFactorSet.cocycle (α := a)
          (ofAdd m.as) (ofAdd n.as) (ofAdd l.as))).trans
          (mul_comm _ _)
      rw [hc, LaxMonoidal.associativity_assoc]
    left_unitality m := by
      simp only [show ofAdd (𝟙_ (Discrete M)).as = 1 from rfl, IsFactorSet.one_left, Units.val_one,
        map_one, End.one_asHom, Category.comp_id]
      exact left_unitality F m
    right_unitality m := by
      simp only [show ofAdd (𝟙_ (Discrete M)).as = 1 from rfl, IsFactorSet.one_right, Units.val_one,
        map_one, End.one_asHom, Category.comp_id]
      exact right_unitality F m }

instance [F.Monoidal] : (twist F ρ a).Monoidal := by
  have : IsIso (ε (twist F ρ a)) := inferInstanceAs (IsIso (ε F))
  have (m n : Discrete M) : IsIso (μ (twist F ρ a) m n) := by
    let r := a (ofAdd m.as) (ofAdd n.as)
    have : IsIso (scalarRightHom (F.obj (m ⊗ n)) (ρ r)).asHom :=
      (isUnit_iff_isIso _).mp ((r.isUnit.map ρ).map (scalarRightHom _))
    exact inferInstanceAs (IsIso (μ F m n ≫ (scalarRightHom _ (ρ r)).asHom))
  -- Keep the original lax structure definitionally, so its multiplication
  -- also matches the general simp lemmas for monoidal functors.
  let e := Functor.Monoidal.ofLaxMonoidal (F.twist ρ a)
  exact Monoidal.mk (toLaxMonoidal := twistLaxMonoidal F ρ a)
    (toOplaxMonoidal := e.toOplaxMonoidal) e.ε_η e.η_ε e.μ_δ e.δ_μ

/-- Normalization preserves the unit map. -/
@[simp] theorem twist_ε [F.LaxMonoidal] : ε (F.twist ρ a) = ε F := by rfl

/-- Twisted multiplication acts on the target by the scalar of the two weights. -/
-- The base rule already simplifies the reassociated form (checked by simpNF).
@[reassoc, simp] theorem twist_μ [F.LaxMonoidal] (m n : Discrete M) :
    μ (F.twist ρ a) m n =
      μ F m n ≫ (scalarRightHom (F.obj (m ⊗ n)) (ρ ↑(a (ofAdd m.as) (ofAdd n.as)))).asHom := by rfl

/-- The inverse unit map is unchanged by the twist. -/
@[simp] theorem twist_η [F.Monoidal] : η (F.twist ρ a) = η F := by
  apply (cancel_epi (Monoidal.εIso (F.twist ρ a)).hom).mp
  exact (Monoidal.ε_η (F.twist ρ a)).trans (Monoidal.ε_η F).symm

/-- The inverse multiplication uses the inverse unit. -/
-- The base rule already simplifies the reassociated form (checked by simpNF).
@[reassoc, simp] theorem twist_δ [F.Monoidal] (m n : Discrete M) :
    δ (F.twist ρ a) m n =
      (scalarRightHom (F.obj (m ⊗ n)) (ρ ↑(a (ofAdd m.as) (ofAdd n.as))⁻¹)).asHom ≫ δ F m n := by
  apply (cancel_epi (Monoidal.μIso (F.twist ρ a) m n).hom).mp
  erw [Monoidal.μIso_hom, Monoidal.μ_δ, twist_μ, Category.assoc,
    ← Category.assoc (End.asHom _) (End.asHom _),
    ← End.mul_asHom, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, End.one_asHom,
    Category.id_comp, Monoidal.μ_δ]
  rfl

end Multiplication

section Rescale

variable (b : Multiplicative M → Multiplicative M → Rˣ) (c : Multiplicative M → Rˣ)

/-- Rescale each weight by the action of the prescribed unit. -/
def twistRescale : F.twist ρ a ≅ F.twist ρ b :=
  Discrete.natIso fun i ↦
    (Aut.unitsEndEquivAut (F.obj i)
      (Units.map ((scalarRightHom (F.obj i)).comp ρ) (c (ofAdd i.as)))).asIso

@[simp] theorem twistRescale_hom_app (i : Discrete M) :
    (F.twistRescale ρ a b c).hom.app i =
      (scalarRightHom (F.obj i) (ρ ↑(c (ofAdd i.as)))).asHom := by rfl

@[simp] theorem twistRescale_inv_app (i : Discrete M) :
    (F.twistRescale ρ a b c).inv.app i =
      (scalarRightHom (F.obj i) (ρ ↑(c (ofAdd i.as))⁻¹)).asHom := by rfl

variable [AddMonoid M] [BraidedCategory C] [IsFactorSet a]

/-- A coboundary between the two factor sets makes the rescaling monoidal. -/
theorem twistRescale_isMonoidal [F.LaxMonoidal] [IsFactorSet b]
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j)) :
    NatTrans.IsMonoidal (F.twistRescale ρ a b c).hom where
  unit := by
    erw [twistRescale_hom_app, twist_ε, twist_ε, show ofAdd (𝟙_ (Discrete M)).as = 1 from rfl,
      TwistedMonoidAlgebra.eq_one_of_coboundary b a c hc, Units.val_one, map_one, map_one,
      End.one_asHom, Category.comp_id]
  tensor i j := by
    erw [twistRescale_hom_app, twistRescale_hom_app, twistRescale_hom_app, twist_μ, twist_μ,
      tensorHom_def, End.scalarRightHom_whiskerRight, End.whiskerLeft_scalarRightHom,
      ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm (c (ofAdd j.as) : R), Category.assoc,
      End.scalarRightHom_naturality_assoc, ← End.mul_asHom, ← End.mul_asHom,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm (c (ofAdd (i ⊗ j).as) : R)]
    exact congrArg (fun u : Rˣ ↦ μ F i j ≫
      (scalarRightHom (F.obj (i ⊗ j)) (ρ ↑u)).asHom) (hc (ofAdd i.as) (ofAdd j.as))

end Rescale

end Functor

namespace NatTrans

variable {F} {G : Discrete M ⥤ C}

/-- Apply the same factor set to both graded functors, keeping all components. -/
def twist (τ : F ⟶ G) (ρ : R →* End (𝟙_ C)) (a : Multiplicative M → Multiplicative M → Rˣ) :
    F.twist ρ a ⟶ G.twist ρ a := τ

variable (τ : F ⟶ G)

/-- Twisting preserves the component in every degree. -/
@[simp] theorem twist_app (m : Discrete M) : (τ.twist ρ a).app m = τ.app m := by rfl

@[simp] theorem twist_id : twist (𝟙 F) ρ a = 𝟙 (F.twist ρ a) := by
  ext i
  simp

@[simp] theorem twist_comp {H : Discrete M ⥤ C} (σ : G ⟶ H) :
    twist (τ ≫ σ) ρ a = τ.twist ρ a ≫ σ.twist ρ a := by
  ext i
  simp

instance [IsIso τ] : IsIso (τ.twist ρ a) := inferInstanceAs (IsIso τ)

instance [AddMonoid M] [BraidedCategory C] [IsFactorSet a] [F.LaxMonoidal] [G.LaxMonoidal]
    [IsMonoidal τ] : IsMonoidal (τ.twist ρ a) where
  unit := IsMonoidal.unit (τ := τ)
  tensor m n := by
    change (μ F m n ≫ (scalarRightHom _ (ρ ↑(a (ofAdd m.as) (ofAdd n.as)))).asHom) ≫ τ.app (m ⊗ n) =
      (τ.app m ⊗ₘ τ.app n) ≫ μ G m n ≫ (scalarRightHom _ (ρ ↑(a (ofAdd m.as) (ofAdd n.as)))).asHom
    rw [Category.assoc, End.scalarRightHom_naturality, ← Category.assoc, IsMonoidal.tensor,
      Category.assoc]

end NatTrans

end CategoryTheory
