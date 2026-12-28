/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import QPainleve.CategoryTheory.GradedObject.Total.Comparison
public import QPainleve.CategoryTheory.GradedObject.Total.Twist

/-!
# Twisted direct sums of families of modules

For an additive monoid of degrees the total algebra of the twisted family
has its original summands, with multiplication rescaled by global units.
The comparison with pullback is an isomorphism of algebras even for nonflat maps.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Multiplicative TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {M : Type} [AddMonoid M] [DecidableEq M] {X Y : Scheme.{u}}
    (F : Discrete M ⥤ Y.Modules) [F.LaxMonoidal]
    (a : Multiplicative M → Multiplicative M → Γ(Y, ⊤)ˣ) [IsFactorSet a]

local notation "deg" => (fun i : M ↦ Discrete.mk i)

/-- The algebra with the prescribed factor set on the original direct sum. -/
abbrev twistedTotal : Mon Y.Modules := (twist F a).totalMon

/-- A direct sum of quasicoherent weight spaces remains quasicoherent after twisting. -/
instance [∀ m, (F.obj m).IsQuasicoherent] : (twistedTotal F a).X.IsQuasicoherent :=
  inferInstanceAs (∐ fun i : M ↦ F.obj (deg i)).IsQuasicoherent

/-- Inclusion of the unchanged degree-i summand in the twisted algebra. -/
abbrev ιTwistedTotal (i : M) : F.obj (deg i) ⟶ (twistedTotal F a).X :=
  (twist F a).ιTotalMon i

/-- Each weight is a split summand of the twisted total algebra. -/
theorem ιTwistedTotal_isSplitMono (i : M) : IsSplitMono (ιTwistedTotal F a i) :=
  Limits.isSplitMono_sigma_ι («C» := Y.Modules) _ _

/-- Twisting changes only the multiplication on the underlying coproduct. -/
theorem twistedTotal_X : (twistedTotal F a).X = F.totalMon.X :=
  (twist F a).totalMon_X.trans F.totalMon_X.symm

/-- The identification of the coproducts preserves every inclusion. -/
@[reassoc (attr := simp)] theorem ιTwistedTotal_eqToHom (i : M) :
    ιTwistedTotal F a i ≫ eqToHom (twistedTotal_X F a) = F.ιTotalMon i := by
  apply (cancel_mono (eqToHom F.totalMon_X)).mp
  rw [Category.assoc, eqToHom_trans, F.ιTotalMon_eqToHom]
  exact (twist F a).ιTotalMon_eqToHom i

/-- Normalization leaves the unit in degree zero unchanged. -/
theorem twistedTotal_one :
    MonObj.one (X := (twistedTotal F a).X) = ε F ≫ ιTwistedTotal F a 0 := by
  rw [Functor.totalMon_one, Functor.twist_ε]
  rfl

/-- On homogeneous summands the multiplication is the original product
followed by multiplication by the factor of the two weights. -/
@[reassoc (attr := simp)] theorem ιTwistedTotal_tensorHom_ιTwistedTotal_mul (i j : M) :
    (ιTwistedTotal F a i ⊗ₘ ιTwistedTotal F a j) ≫ MonObj.mul (X := (twistedTotal F a).X) =
      μ F (deg i) (deg j) ≫ (F.obj (deg (i + j))).globalSectionsSmul (a (ofAdd i) (ofAdd j)) ≫
        ιTwistedTotal F a (i + j) := by
  erw [(twist F a).ιTotalMon_tensorHom_ιTotalMon_mul i j, twist_μ, Category.assoc]

variable (f : X ⟶ Y)
    (b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet b]
    (h : ∀ i j, f.appTop (a i j) = (b i j : Γ(X, ⊤)))

/-- Pulling back the twisted algebra agrees with twisting the pulled-back
family by the restricted factor set. -/
def pullbackTwistedTotalIso :
    (pullback f).mapMon.obj (twistedTotal F a) ≅ twistedTotal (F ⋙ pullback f) b := by
  letI := pullbackTwistIso_isMonoidal F a f b h
  exact ((twist F a).totalMonCompIso (pullback f)).symm ≪≫
    Functor.totalMonMapIso (pullbackTwistIso F a f b)

/-- The comparison sends each pulled-back summand to the same weight. -/
@[simp] theorem map_ιTwistedTotal_pullbackTwistedTotalIso_hom (i : M) :
    (pullback f).map (ιTwistedTotal F a i) ≫ (pullbackTwistedTotalIso F a f b h).hom.hom =
      ιTwistedTotal (F ⋙ pullback f) b i := by
  let := pullbackTwistIso_isMonoidal F a f b h
  unfold pullbackTwistedTotalIso
  erw [Iso.trans_hom, Iso.symm_hom, Mon.comp_hom, ← Category.assoc,
    (twist F a).map_ιTotalMon_totalMonCompIso_inv (pullback f) i,
    Functor.totalMonMapIso_hom, Functor.ιTotalMon_totalMonMap_hom, pullbackTwistIso_hom_app,
    Category.id_comp]

-- Here `reassoc` leaves the left side left-associated, duplicating the base simp rule.
@[simp] theorem map_ιTwistedTotal_pullbackTwistedTotalIso_hom_assoc (i : M) {Z : X.Modules}
    (g : (twistedTotal (F ⋙ pullback f) b).X ⟶ Z) :
    (pullback f).map (ιTwistedTotal F a i) ≫ (pullbackTwistedTotalIso F a f b h).hom.hom ≫ g =
      ιTwistedTotal (F ⋙ pullback f) b i ≫ g := by
  erw [← Category.assoc, map_ιTwistedTotal_pullbackTwistedTotalIso_hom]

/-- The inverse comparison includes each summand by the pulled-back inclusion. -/
@[reassoc (attr := simp)] theorem ιTwistedTotal_pullbackTwistedTotalIso_inv (i : M) :
    ιTwistedTotal (F ⋙ pullback f) b i ≫ (pullbackTwistedTotalIso F a f b h).inv.hom =
      (pullback f).map (ιTwistedTotal F a i) := by
  let e := (Mon.forget X.Modules).mapIso (pullbackTwistedTotalIso F a f b h)
  change ιTwistedTotal (F ⋙ pullback f) b i ≫ e.inv = _
  erw [Iso.comp_inv_eq]
  exact (map_ιTwistedTotal_pullbackTwistedTotalIso_hom F a f b h i).symm

variable {F} {G : Discrete M ⥤ Y.Modules} [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Twisting both families by the same factor set transports monoidal maps. -/
def twistedTotalMap : twistedTotal F a ⟶ twistedTotal G a :=
  Functor.totalMonMap (τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a)

@[reassoc (attr := simp)] theorem ιTwistedTotal_twistedTotalMap_hom (i : M) :
    ιTwistedTotal F a i ≫ (twistedTotalMap a τ).hom =
      τ.app (deg i) ≫ ιTwistedTotal G a i := by
  erw [twistedTotalMap, Functor.ιTotalMon_totalMonMap_hom, NatTrans.twist_app]
  rfl

@[simp] theorem twistedTotalMap_id :
    twistedTotalMap a (𝟙 F) = 𝟙 (twistedTotal F a) := by
  simp only [twistedTotalMap, NatTrans.twist_id, Functor.totalMonMap_id]

@[simp] theorem twistedTotalMap_comp {H : Discrete M ⥤ Y.Modules}
    [H.LaxMonoidal] (σ : G ⟶ H) [NatTrans.IsMonoidal σ] :
    twistedTotalMap a (τ ≫ σ) = twistedTotalMap a τ ≫ twistedTotalMap a σ := by
  simp only [twistedTotalMap, NatTrans.twist_comp, Functor.totalMonMap_comp]

instance [IsIso τ] : IsIso (twistedTotalMap a τ) := by
  let t := τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a
  exact inferInstanceAs (IsIso (Functor.totalMonMap t))

/-- The comparison commutes with transport of families. -/
@[reassoc] theorem pullbackTwistedTotalIso_naturality :
    twistedTotalMap b (Functor.whiskerRight τ (pullback f)) ≫
        (pullbackTwistedTotalIso G a f b h).inv =
      (pullbackTwistedTotalIso F a f b h).inv ≫ (pullback f).mapMon.map (twistedTotalMap a τ) := by
  let := pullbackTwistIso_isMonoidal F a f b h
  let := pullbackTwistIso_isMonoidal G a f b h
  let t := τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a
  let u := (Functor.whiskerRight τ (pullback f)).twist
    (globalSectionsAction (𝟙_ X.Modules)).toMonoidHom b
  have e : Functor.totalMonMap (u ≫ (pullbackTwistIso G a f b).inv) =
      Functor.totalMonMap
        ((pullbackTwistIso F a f b).inv ≫ Functor.whiskerRight t (pullback f)) := by
    congr 1
    ext i
    simp [u, t]
  unfold twistedTotalMap pullbackTwistedTotalIso
  unfold u t at e
  rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Iso.symm_inv, ← Category.assoc,
    Functor.totalMonMapIso_inv, Functor.totalMonMapIso_inv, ← Functor.totalMonMap_comp, e,
    Functor.totalMonMap_comp, Category.assoc, Functor.totalMonCompIso_naturality, Category.assoc]

section Commutation

variable {N : Type} [AddCommMonoid N] [DecidableEq N]
    (H : Discrete N ⥤ Y.Modules) [H.LaxBraided]
    (α : Multiplicative N → Multiplicative N → Γ(Y, ⊤)ˣ) [IsFactorSet α]

/-- If the original product respects the braiding, the ratio of the two
twisting factors gives the commutation scalar on the corresponding summands. -/
theorem ιTwistedTotal_mul_comm (i j : N) (c : Γ(Y, ⊤)ˣ)
    (hc : α (ofAdd i) (ofAdd j) = c * α (ofAdd j) (ofAdd i)) :
    (ιTwistedTotal H α i ⊗ₘ ιTwistedTotal H α j) ≫ MonObj.mul (X := (twistedTotal H α).X) =
      (β_ _ _).hom ≫ (ιTwistedTotal H α j ⊗ₘ ιTwistedTotal H α i) ≫
        MonObj.mul (X := (twistedTotal H α).X) ≫ (twistedTotal H α).X.globalSectionsSmul c := by
  have h := H.ιTotalMon_twist_mul_comm (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom α i j c hc
  erw [scalarRightHom_globalSectionsAction] at h
  exact h

end Commutation

end AlgebraicGeometry.Scheme.Modules
