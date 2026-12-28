/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.InGroupoids

/-!
# Composite projections of fibred categories

A lift through the second projection followed by a lift through the
first gives a lift through the composite. This applies when a moduli
problem over configurations is viewed over the underlying schemes.
-/

public section

namespace CategoryTheory.Functor

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    (p : C ⥤ D) (q : D ⥤ S)
    {X Y : C} {U V : S} (f : U ⟶ V) (φ : X ⟶ Y)

/-- Lifts through two projections combine even for arbitrary representatives
of the intermediate objects. -/
theorem IsHomLift.tower {A B : D} (a : A ⟶ B) [p.IsHomLift a φ] [q.IsHomLift f a] :
    (p ⋙ q).IsHomLift f φ := by
  subst_hom_lift p a φ
  exact (isHomLift_precomp_iff q p f φ).mpr inferInstance

private theorem liftThrough [p.IsStronglyCartesian (p.map φ) φ]
    {Z : C} {R : S} (g : R ⟶ U) (ψ : Z ⟶ Y)
    (h : ∃! k : p.obj Z ⟶ p.obj X, q.IsHomLift g k ∧ k ≫ p.map φ = p.map ψ) :
    ∃! l : Z ⟶ X, (p ⋙ q).IsHomLift g l ∧ l ≫ φ = ψ := by
  obtain ⟨k, ⟨hk, hfac⟩, huniq⟩ := h
  obtain ⟨l, ⟨hl, he⟩, h⟩ :=
    IsStronglyCartesian.universal_property p (p.map φ) φ k _ hfac.symm ψ
  refine ⟨l, ⟨?_, he⟩, fun m hm ↦ h m ⟨?_, hm.2⟩⟩
  · rw [isHomLift_precomp_iff, isHomLift_iff_map_eq.mp hl]
    exact hk
  · exact isHomLift_iff_map_eq.mpr (huniq (p.map m)
      ⟨(isHomLift_precomp_iff q p g m).mp hm.1, by rw [← p.map_comp, hm.2]⟩)

/-- A cartesian lift followed by a strongly cartesian lift upstairs
is cartesian for the composite. -/
theorem IsCartesian.tower {A B : D} (a : A ⟶ B) [p.IsStronglyCartesian a φ]
    [q.IsCartesian f a] : (p ⋙ q).IsCartesian f φ := by
  subst_hom_lift p a φ
  refine { toIsHomLift := (isHomLift_precomp_iff q p f φ).mpr inferInstance
           universal_property := ?_ }
  intro Z ψ hψ
  have := (isHomLift_precomp_iff q p _ _).mp hψ
  exact liftThrough p q φ (𝟙 U) ψ
    (IsCartesian.universal_property (p := q) (f := f) (φ := p.map φ) (p.map ψ))

/-- An arrow cartesian at each level is cartesian for the composite. -/
theorem IsStronglyCartesian.tower [p.IsStronglyCartesian (p.map φ) φ]
    [q.IsStronglyCartesian f (p.map φ)] : (p ⋙ q).IsStronglyCartesian f φ where
  toIsHomLift := (isHomLift_precomp_iff q p f φ).mpr inferInstance
  universal_property' {Z} g ψ hψ := by
    have := (isHomLift_precomp_iff q p _ _).mp hψ
    exact liftThrough p q φ g ψ
      (IsStronglyCartesian.universal_property q f (p.map φ) g _ rfl (p.map ψ))

/-- If the image is strongly cartesian, the composite tests cartesianness
of the original arrow. No existence of further lifts is needed. -/
theorem IsStronglyCartesian.of_tower [q.IsStronglyCartesian f (p.map φ)]
    [(p ⋙ q).IsStronglyCartesian f φ] : p.IsStronglyCartesian (p.map φ) φ where
  universal_property' {Z} g ψ hψ := by
    obtain rfl := IsHomLift.domain_eq q f (p.map φ)
    obtain rfl := IsHomLift.codomain_eq q f (p.map φ)
    obtain rfl := IsHomLift.eq_of_isHomLift q f (p.map φ)
    have hmap := isHomLift_iff_map_eq.mp hψ
    have H : (p ⋙ q).IsHomLift (q.map g ≫ q.map (p.map φ)) ψ := by
      rw [isHomLift_iff_map_eq, comp_map, hmap, map_comp]
    obtain ⟨l, ⟨hl, he⟩, h⟩ := IsStronglyCartesian.universal_property (p ⋙ q)
      (q.map (p.map φ)) φ (q.map g) _ rfl ψ
    refine ⟨l, ⟨?_, he⟩, fun m hm ↦ h m ⟨?_, hm.2⟩⟩
    · have := (isHomLift_precomp_iff q p _ _).mp hl
      apply isHomLift_iff_map_eq.mpr
      exact IsStronglyCartesian.ext q (q.map (p.map φ)) (p.map φ) (q.map g)
        (by rw [← p.map_comp, he, hmap])
    · have := hm.1
      infer_instance

private theorem mapLiftThrough [p.IsPreFibered] [(p ⋙ q).IsHomLift f φ]
    {R : S} {A : D} (g : R ⟶ U) (ψ : A ⟶ p.obj Y) [hψ : q.IsHomLift (g ≫ f) ψ]
    (H : ∀ {Z : C} (z : Z ⟶ Y) [_h : (p ⋙ q).IsHomLift (g ≫ f) z],
      ∃! l : Z ⟶ X, (p ⋙ q).IsHomLift g l ∧ l ≫ φ = z) :
    ∃! k : A ⟶ p.obj X, q.IsHomLift g k ∧ k ≫ p.map φ = ψ := by
  obtain ⟨Z, z, hz⟩ := IsPreFibered.exists_isCartesian' (p := p) ψ
  obtain rfl := IsHomLift.domain_eq p ψ z
  obtain rfl := IsHomLift.eq_of_isHomLift p ψ z
  obtain rfl := IsHomLift.domain_eq q (g ≫ f) (p.map z)
  have := (isHomLift_precomp_iff q p _ _).mpr hψ
  obtain ⟨l, ⟨hl, he⟩, -⟩ := H z
  refine ⟨p.map l, ⟨(isHomLift_precomp_iff q p g l).mp hl, by rw [← p.map_comp, he]⟩, ?_⟩
  rintro k ⟨hk, hfac⟩
  obtain ⟨W, w, hw⟩ := IsPreFibered.exists_isCartesian' (p := p) k
  have ht : p.IsHomLift (p.map z) (w ≫ φ) := by
    rw [← hfac]
    infer_instance
  let r := IsCartesian.map p (p.map z) z (w ≫ φ)
  have hr : r ≫ z = w ≫ φ := IsCartesian.fac p (p.map z) z (w ≫ φ)
  have hw' := IsHomLift.tower p q g w k
  have hr' : (p ⋙ q).IsHomLift (𝟙 (q.obj (p.obj Z))) r := by
    rw [← q.map_id]
    exact IsHomLift.map_comp p q _ _
  have hl' : (p ⋙ q).IsHomLift g (r ≫ l) := by
    have h : (p ⋙ q).IsHomLift (𝟙 _ ≫ g) (r ≫ l) := inferInstance
    rwa [Category.id_comp] at h
  have hw'' : w = r ≫ l :=
    (H (w ≫ φ)).unique ⟨hw', rfl⟩ ⟨hl', by rw [Category.assoc, he, hr]⟩
  have hm : p.IsHomLift (p.map l) w := by
    rw [hw'']
    have h : p.IsHomLift (𝟙 _ ≫ p.map l) (r ≫ l) := inferInstance
    rwa [Category.id_comp] at h
  exact (IsHomLift.fac p k w).trans (IsHomLift.fac p (p.map l) w).symm

/-- A prefibred first projection carries cartesian arrows over the base
to cartesian arrows, without any condition on the second projection. -/
theorem IsCartesian.map_of_tower [p.IsPreFibered] [(p ⋙ q).IsCartesian f φ] :
    q.IsCartesian f (p.map φ) where
  toIsHomLift := (isHomLift_precomp_iff q p f φ).mp inferInstance
  universal_property ψ hψ := by
    have H : q.IsHomLift (𝟙 U ≫ f) ψ := by rwa [Category.id_comp]
    refine mapLiftThrough p q f φ (𝟙 U) ψ ?_
    intro Z z hz
    rw [Category.id_comp] at hz
    exact IsCartesian.universal_property (p := p ⋙ q) (f := f) (φ := φ) z

/-- The first projection of a strongly cartesian arrow for the composite
is strongly cartesian for the second projection. Only the first projection
needs to be prefibred. -/
theorem IsStronglyCartesian.map_of_tower [p.IsPreFibered]
    [(p ⋙ q).IsStronglyCartesian f φ] : q.IsStronglyCartesian f (p.map φ) where
  toIsHomLift := (isHomLift_precomp_iff q p f φ).mp inferInstance
  universal_property' {A} g ψ hψ := by
    exact mapLiftThrough p q f φ g ψ fun {_} z _ ↦
      IsStronglyCartesian.universal_property (p ⋙ q) f φ g _ rfl z

/-- For a prefibred first projection, cartesianness over the base can be
checked at the two levels separately. -/
theorem isStronglyCartesian_tower_iff [p.IsPreFibered] :
    (p ⋙ q).IsStronglyCartesian f φ ↔
      p.IsStronglyCartesian (p.map φ) φ ∧ q.IsStronglyCartesian f (p.map φ) := by
  constructor
  · intro h
    have := IsStronglyCartesian.map_of_tower p q f φ
    exact ⟨IsStronglyCartesian.of_tower p q f φ, this⟩
  · rintro ⟨h, h'⟩
    exact IsStronglyCartesian.tower p q f φ

/-- The composite of two fibred categories is fibred. -/
theorem IsFibered.tower [p.IsFibered] [q.IsFibered] : (p ⋙ q).IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro Y U f
  obtain ⟨A, a, ha⟩ := (IsFibered.iff_exists_isStronglyCartesian q).mp inferInstance (p.obj Y) U f
  obtain ⟨X, φ, hφ⟩ := (IsFibered.iff_exists_isStronglyCartesian p).mp inferInstance Y A a
  obtain rfl := IsHomLift.domain_eq p a φ
  obtain rfl := IsHomLift.eq_of_isHomLift p a φ
  exact ⟨X, φ, IsStronglyCartesian.tower p q f φ⟩

/-- A composite projection with groupoid fibres at both levels is fibred in groupoids. -/
theorem IsFiberedInGroupoids.tower [p.IsFiberedInGroupoids] [q.IsFiberedInGroupoids] :
    (p ⋙ q).IsFiberedInGroupoids where
  toIsPreFibered := (IsFibered.tower p q).toIsPreFibered
  isStronglyCartesian f φ h := by
    have := (isHomLift_precomp_iff q p f φ).mp h
    exact IsStronglyCartesian.tower p q f φ

/-- An essentially surjective prefibration is surjective on objects. -/
theorem IsPreFibered.surjective_obj [p.IsPreFibered] [p.EssSurj] :
    Function.Surjective p.obj := by
  intro B
  obtain ⟨Y, y, hy⟩ := IsPreFibered.exists_isCartesian' (p := p) (p.objObjPreimageIso B).inv
  exact ⟨Y, IsHomLift.domain_eq p (p.objObjPreimageIso B).inv y⟩

/-- A prefibration covering the intermediate category detects the
existence of strongly cartesian lifts for the second projection. -/
theorem IsFibered.of_tower [p.IsPreFibered] [p.EssSurj] [(p ⋙ q).IsFibered] :
    q.IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro B U f
  obtain ⟨Y, rfl⟩ := IsPreFibered.surjective_obj p B
  obtain ⟨X, φ, hφ⟩ :=
    (IsFibered.iff_exists_isStronglyCartesian (p ⋙ q)).mp inferInstance Y U f
  exact ⟨p.obj X, p.map φ, IsStronglyCartesian.map_of_tower p q f φ⟩

/-- A prefibred first projection is fibred in groupoids if the composite is.
The intermediate category need not be covered. -/
theorem IsFiberedInGroupoids.of_tower [p.IsPreFibered] [(p ⋙ q).IsFiberedInGroupoids] :
    p.IsFiberedInGroupoids where
  isStronglyCartesian a φ h := by
    subst_hom_lift p a φ
    exact ((isStronglyCartesian_tower_iff p q (q.map (p.map φ)) φ).mp inferInstance).1

/-- A prefibred, essentially surjective first projection detects the groupoid
condition at both levels. -/
theorem isFiberedInGroupoids_tower_iff [p.IsPreFibered] [p.EssSurj] :
    (p ⋙ q).IsFiberedInGroupoids ↔ p.IsFiberedInGroupoids ∧ q.IsFiberedInGroupoids := by
  constructor
  · intro h
    have hp := IsFiberedInGroupoids.of_tower p q
    have := IsFibered.of_tower p q
    refine ⟨hp, { isStronglyCartesian := ?_ }⟩
    intro U V A B f a ha
    obtain ⟨Y, rfl⟩ := IsPreFibered.surjective_obj p B
    obtain ⟨X, φ, hφ⟩ := (IsFibered.iff_exists_isStronglyCartesian p).mp inferInstance Y A a
    obtain rfl := IsHomLift.domain_eq p a φ
    obtain rfl := IsHomLift.eq_of_isHomLift p a φ
    have := (isHomLift_precomp_iff q p f φ).mpr ha
    exact IsStronglyCartesian.map_of_tower p q f φ
  · rintro ⟨h, h'⟩
    exact IsFiberedInGroupoids.tower p q

end CategoryTheory.Functor
