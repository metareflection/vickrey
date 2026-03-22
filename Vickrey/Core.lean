/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Group.Defs

/-!
# Strategy-Proofness of the Vickrey Auction — Core Theorem

We prove that truthful bidding is a weakly dominant strategy in a
second-price sealed-bid (Vickrey) auction by a four-case analysis
on whether the truthful and deviant bids win or lose.

## Main results

* `Vickrey.utility` — payoff for a bidder given their value, the threshold
  (max of others' bids), and their bid.
* `Vickrey.truthful_dominates` — for any value `v`, threshold `m`, and
  alternative bid `b`, bidding `v` yields utility `≥` bidding `b`.

## Proof structure

The proof follows Roughgarden's lecture notes and mirrors the four key lemmas
of the Caminati–Kerber–Lange–Rowat Isabelle/HOL formalization:

1. Both bids win → same payoff (`v - m`)
2. Both bids lose → same payoff (`0`)
3. Truthful wins, deviant loses → `v - m ≥ 0` since `m ≤ v`
4. Truthful loses, deviant wins → `0 ≥ v - m` since `v < m`

The strategy-proofness property is *relational*: it compares two executions
of the mechanism that differ only in one agent's bid (Barthe et al., POPL 2015).

## References

* T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*, Lecture 3
* M. B. Caminati, M. Kerber, C. Lange, C. Rowat, *Sound Auction Specification
  and Implementation*, 2015
* G. Barthe et al., *Higher-Order Approximate Relational Refinement Types
  for Mechanism Design*, POPL 2015
-/

namespace Vickrey

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-! ### Utility -/

/-- Utility of a bidder with private value `v`, facing threshold `m`
(the highest bid among other participants), when submitting bid `b`.

The bidder wins when `b ≥ m`, receiving the item (worth `v`) and paying `m`,
for net utility `v - m`. Otherwise they receive and pay nothing. -/
def utility (v m b : α) : α :=
  if m ≤ b then v - m else 0

/-! ### The four cases -/

omit [IsOrderedAddMonoid α] in
/-- **Case 1 — both win.** When both the truthful bid `v` and the alternative
bid `b` clear the threshold `m`, the payoffs are identical: both equal `v - m`. -/
lemma case_both_win {v m b : α} (hv : m ≤ v) (hb : m ≤ b) :
    utility v m v = utility v m b := by
  simp [utility, hv, hb]

omit [IsOrderedAddMonoid α] in
/-- **Case 2 — both lose.** When neither bid clears the threshold,
both payoffs are zero. -/
lemma case_both_lose {v m b : α} (hv : ¬m ≤ v) (hb : ¬m ≤ b) :
    utility v m v = utility v m b := by
  simp [utility, hv, hb]

/-- **Case 3 — truthful wins, deviant loses.** The truthful bid clears the
threshold (yielding `v - m ≥ 0`) while the alternative does not (yielding `0`).
Truthful is weakly better. -/
lemma case_truthful_wins {v m b : α} (hv : m ≤ v) (hb : ¬m ≤ b) :
    utility v m v ≥ utility v m b := by
  simp [utility, hv, hb, sub_nonneg.mpr hv]

/-- **Case 4 — deviant wins, truthful loses.** The alternative bid clears the
threshold but yields negative utility `v - m` (since `v < m`), while losing
yields `0`. Truthful is weakly better. -/
lemma case_deviant_wins {v m b : α} (hv : ¬m ≤ v) (hb : m ≤ b) :
    utility v m v ≥ utility v m b := by
  simp [utility, hv, hb]
  exact (not_le.mp hv).le

/-! ### The dominance theorem -/

/-- **Truthful bidding dominates.** For any private value `v`, any threshold `m`,
and any alternative bid `b`, the utility from bidding `v` is at least as great
as the utility from bidding `b`.

This is the mathematical core of strategy-proofness: the result holds for
*every* value of `m`, so a bidder maximizes utility by bidding truthfully
regardless of what other bidders do. -/
theorem truthful_dominates (v m b : α) : utility v m v ≥ utility v m b := by
  by_cases hv : m ≤ v <;> by_cases hb : m ≤ b
  · exact (case_both_win hv hb).symm.le
  · exact case_truthful_wins hv hb
  · exact case_deviant_wins hv hb
  · exact (case_both_lose hv hb).symm.le

/-! ### Individual rationality -/

/-- Under truthful bidding, a bidder's utility is always non-negative.
This is the *individual rationality* (participation) constraint: no bidder
is made worse off by participating in the auction. -/
theorem truthful_nonneg (v m : α) : utility v m v ≥ 0 := by
  simp only [utility, ge_iff_le]
  split
  · exact sub_nonneg.mpr ‹_›
  · exact le_refl _

end Vickrey
