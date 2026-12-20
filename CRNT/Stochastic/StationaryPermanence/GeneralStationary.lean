/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRNT.Stochastic.StationaryPermanence.DiscountedBalance
import CRNT.Stochastic.StationaryPermanence.ResetRowsProof

/-!
# Unconditional large-volume exponential stationary permanence (`GeneralGoal`)

Combines:
* `resetRowsHypothesis_of_weaklyReversible` (Step E: two-mode reset-row test from
  *Sharp Concentration Tails*, Theorem 3.1 / §3.1)
* `general_stationary_permanence_of_resetRows` (Steps A–D bounded-box boundary exclusion +
  Steps F–H discounted balance, stationary upper tail, existence, and uniqueness)

to prove `GeneralGoal` unconditionally for every finite weakly reversible mass-action network `N`
and every positive rate vector `κ`.
-/

namespace CRNT.Network.StationaryPermanence

/-- **Unconditional large-volume exponential stationary permanence** for any finite weakly
reversible mass-action network `N` and positive rate constants `κ`. -/
theorem general_stationary_permanence_network {S : Type} [Fintype S] [DecidableEq S]
    (N : Network S) (hWR : N.WeaklyReversible) (κ : N.RateConstants) :
    Target N κ :=
  general_stationary_permanence_of_resetRows N hWR κ
    (resetRowsHypothesis_of_weaklyReversible N hWR κ)

/-- **Full unconditional `GeneralGoal`**: every finite weakly reversible mass-action network with
positive rate constants satisfies large-volume exponential stationary permanence on every
positively anchored communicating class. -/
theorem general_stationary_permanence : GeneralGoal :=
  fun _ _ _ N hWR κ => general_stationary_permanence_network N hWR κ

end CRNT.Network.StationaryPermanence
