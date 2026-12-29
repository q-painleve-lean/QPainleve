/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact

/-! # Pullback of a Cartier resolution -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {I : Y.IdealSheafData} (f : X ⟶ Y)

local notation "F" => Scheme.Modules.pullback f

/-- The pullback of a Cartier resolution is still exact when the inverse image
is Cartier, including for nonflat pullback. -/
theorem shortExact_map_pullback_toPushforwardSubscheme
    (hI : I.IsEffectiveCartier) (hJ : (I.comap f).IsEffectiveCartier) :
    ((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (F)).ShortExact := by
  have := I.isIso_pullbackSheafHom f hI hJ
  refine ShortComplex.ShortExact.mk'
    (exact_map_pullback f I.shortExact_toPushforwardSubscheme.exact) ?_
    (inferInstanceAs (Epi ((F).map I.toPushforwardSubscheme)))
  change Mono ((F).map I.sheafι)
  apply mono_of_mono_fac (I.pullbackSheafHom_sheafι f).symm

/-- Pulling back the resolution after a vector bundle twist preserves exactness. -/
theorem shortExact_map_pullback_tensor_toPushforwardSubscheme
    (hI : I.IsEffectiveCartier) (hJ : (I.comap f).IsEffectiveCartier)
    (L : Y.Modules) [L.IsLocallyFree] [L.IsFiniteType] :
    (((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map
      (tensorLeft L)).map (F)).ShortExact := by
  have hs := shortExact_map_pullback_toPushforwardSubscheme f hI hJ
  let e : (F) ⋙ tensorLeft ((F).obj L) ≅ tensorLeft L ⋙ (F) :=
    NatIso.ofComponents (Functor.Monoidal.μIso (F) L)
      (fun _ ↦ Functor.LaxMonoidal.μ_natural_right (F) L _)
  let S := ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e)
    (shortExact_map_tensorLeft ((F).obj L) hs)

end AlgebraicGeometry.Scheme.IdealSheafData
