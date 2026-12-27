/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import QPainleve.CategoryTheory.GradedObject.TotalComparison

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
    (F : Discrete (Multiplicative M) ⥤ Y.Modules) [F.LaxMonoidal]
    (a : Multiplicative M → Multiplicative M → Γ(Y, ⊤)ˣ) [IsFactorSet a]

local notation "deg" => (fun i : M ↦ Discrete.mk (ofAdd i))

/-- The algebra with the prescribed factor set on the original direct sum. -/
abbrev twistedTotal : Mon Y.Modules := (twist F a).totalMon

/-- A direct sum of quasicoherent weight spaces remains quasicoherent after twisting. -/
instance [∀ m, (F.obj m).IsQuasicoherent] : (twistedTotal F a).X.IsQuasicoherent :=
  inferInstanceAs (∐ fun i : M ↦ F.obj (deg i)).IsQuasicoherent

/-- Inclusion of the unchanged degree-i summand in the twisted algebra. -/
abbrev ιTwistedTotal (i : M) : F.obj (deg i) ⟶ (twistedTotal F a).X :=
  (twist F a).ιTotalMon i

/-- Twisting changes only the multiplication on the underlying coproduct. -/
theorem twistedTotal_X : (twistedTotal F a).X = F.totalMon.X :=
  congrArg (GradedObject.total M Y.Modules).obj
    (show (twist F a).gradedMon.X = F.gradedMon.X from rfl)

/-- The identification of the coproducts preserves every inclusion. -/
@[reassoc (attr := simp)] theorem ιTwistedTotal_eqToHom (i : M) :
    ιTwistedTotal F a i ≫ eqToHom (twistedTotal_X F a) = F.ιTotalMon i := by
  have H (U V : GradedObject M Y.Modules) (e : U = V) :
      GradedObject.ιTotal U i ≫ eqToHom (congrArg (GradedObject.total M _).obj e) =
        eqToHom (congrFun e i) ≫ GradedObject.ιTotal V i := by
    subst V
    simp
  exact (H (twist F a).gradedMon.X F.gradedMon.X rfl).trans (Category.id_comp _)

/-- Normalization leaves the unit in degree zero unchanged. -/
theorem twistedTotal_one :
    MonObj.one (X := (twistedTotal F a).X) = ε F ≫ ιTwistedTotal F a 0 := by
  rw [Functor.totalMon_one, Functor.twist_ε]
  rfl

/-- On homogeneous summands the multiplication is the original product
followed by multiplication by the factor of the two weights. -/
@[reassoc] theorem ιTwistedTotal_tensorHom_ιTwistedTotal_mul (i j : M) :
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
@[reassoc, simp] theorem map_ιTwistedTotal_pullbackTwistedTotalIso_hom (i : M) :
    (pullback f).map (ιTwistedTotal F a i) ≫ (pullbackTwistedTotalIso F a f b h).hom.hom =
      ιTwistedTotal (F ⋙ pullback f) b i := by
  let := pullbackTwistIso_isMonoidal F a f b h
  unfold pullbackTwistedTotalIso
  erw [Iso.trans_hom, Iso.symm_hom, Mon.comp_hom, ← Category.assoc,
    (twist F a).map_ιTotalMon_totalMonCompIso_inv (pullback f) i,
    Functor.totalMonMapIso_hom, Functor.ιTotalMon_totalMonMap_hom, pullbackTwistIso_hom_app,
    Category.id_comp]

/-- The inverse comparison includes each summand by the pulled-back inclusion. -/
@[reassoc (attr := simp)] theorem ιTwistedTotal_pullbackTwistedTotalIso_inv (i : M) :
    ιTwistedTotal (F ⋙ pullback f) b i ≫ (pullbackTwistedTotalIso F a f b h).inv.hom =
      (pullback f).map (ιTwistedTotal F a i) := by
  let e := (Mon.forget X.Modules).mapIso (pullbackTwistedTotalIso F a f b h)
  change ιTwistedTotal (F ⋙ pullback f) b i ≫ e.inv = _
  erw [Iso.comp_inv_eq]
  exact (map_ιTwistedTotal_pullbackTwistedTotalIso_hom F a f b h i).symm

variable {F} {G : Discrete (Multiplicative M) ⥤ Y.Modules} [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Twisting both families by the same factor set transports monoidal maps. -/
def twistedTotalMap : twistedTotal F a ⟶ twistedTotal G a :=
  Functor.totalMonMap (τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a)

@[reassoc (attr := simp)] theorem ιTwistedTotal_twistedTotalMap_hom (i : M) :
    ιTwistedTotal F a i ≫ (twistedTotalMap a τ).hom =
      τ.app (deg i) ≫ ιTwistedTotal G a i :=
  Functor.ιTotalMon_totalMonMap_hom
    (τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a) i

@[simp] theorem twistedTotalMap_id :
    twistedTotalMap a (𝟙 F) = 𝟙 (twistedTotal F a) :=
  Functor.totalMonMap_id (F := twist F a)

@[simp] theorem twistedTotalMap_comp {H : Discrete (Multiplicative M) ⥤ Y.Modules}
    [H.LaxMonoidal] (σ : G ⟶ H) [NatTrans.IsMonoidal σ] :
    twistedTotalMap a (τ ≫ σ) = twistedTotalMap a τ ≫ twistedTotalMap a σ :=
  Functor.totalMonMap_comp (τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a)
    (σ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a)

instance [IsIso τ] : IsIso (twistedTotalMap a τ) := by
  let t := τ.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a
  let : NatTrans.IsMonoidal (asIso t).hom := inferInstanceAs (NatTrans.IsMonoidal t)
  exact inferInstanceAs (IsIso (Functor.totalMonMapIso (asIso t)).hom)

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
    (H : Discrete (Multiplicative N) ⥤ Y.Modules) [H.LaxBraided]
    (α : Multiplicative N → Multiplicative N → Γ(Y, ⊤)ˣ) [IsFactorSet α]

@[reassoc] private theorem map_ιTwistedTotal {i j : N}
    (e : Discrete.mk (ofAdd i) ⟶ Discrete.mk (ofAdd j)) :
    H.map e ≫ ιTwistedTotal H α j = ιTwistedTotal H α i := by
  obtain rfl : i = j := ofAdd.injective (Discrete.eq_of_hom e)
  rw [Subsingleton.elim e (𝟙 _), H.map_id, Category.id_comp]

/-- If the original product respects the braiding, the ratio of the two
twisting factors gives the commutation scalar on the corresponding summands. -/
theorem ιTwistedTotal_mul_comm (i j : N) (c : Γ(Y, ⊤)ˣ)
    (hc : α (ofAdd i) (ofAdd j) = c * α (ofAdd j) (ofAdd i)) :
    (ιTwistedTotal H α i ⊗ₘ ιTwistedTotal H α j) ≫ MonObj.mul (X := (twistedTotal H α).X) =
      (β_ _ _).hom ≫ (ιTwistedTotal H α j ⊗ₘ ιTwistedTotal H α i) ≫
        MonObj.mul (X := (twistedTotal H α).X) ≫ (twistedTotal H α).X.globalSectionsSmul c := by
  let m := Discrete.mk (ofAdd i)
  let n := Discrete.mk (ofAdd j)
  rw [← Category.assoc (ιTwistedTotal H α j ⊗ₘ ιTwistedTotal H α i),
    ιTwistedTotal_tensorHom_ιTwistedTotal_mul, ιTwistedTotal_tensorHom_ιTwistedTotal_mul]
  erw [globalSectionsSmul_naturality (ιTwistedTotal H α (i + j)),
    globalSectionsSmul_naturality (ιTwistedTotal H α (j + i)), hc, Units.val_mul,
    globalSectionsSmul_mul]
  simp only [Category.assoc]
  erw [← Functor.LaxBraided.braided_assoc (F := H) m n,
    map_ιTwistedTotal_assoc H α (i := i + j) (j := j + i)]

end Commutation

end AlgebraicGeometry.Scheme.Modules
