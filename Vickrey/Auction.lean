/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Vickrey.Core
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Erase

/-!
# N-Bidder Vickrey Auction and Strategy-Proofness

We formalize an `n`-bidder Vickrey auction and prove strategy-proofness
by lifting the abstract dominance result from `Vickrey.Core`.

## Main results

* `Vickrey.maxBidExcluding` — the maximum bid among all bidders other than `i`.
* `Vickrey.maxBidExcluding_update` — changing bidder `i`'s bid does not affect
  the maximum of the *other* bids (the key structural property).
* `Vickrey.strategyproof` — for any bidder `i` with value `v`, bidding `v`
  yields at least as much utility as any alternative bid `b`, regardless of
  what other bidders do.
-/

namespace Vickrey

variable {α : Type*} {n : ℕ}

section Auction

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The set of bidders other than `i` is nonempty when there are ≥ 2 bidders. -/
lemma others_nonempty (i : Fin n) (hn : 2 ≤ n) :
    (Finset.univ.erase i).Nonempty := by
  have : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
    omega
  exact Finset.card_pos.mp this

/-- The maximum bid among all bidders other than `i`.

This is the *threshold* that bidder `i` must meet to win the auction,
and the price they pay if they win. -/
noncomputable def maxBidExcluding (bids : Fin n → α) (i : Fin n)
    (hn : 2 ≤ n) : α :=
  (Finset.univ.erase i).sup' (others_nonempty i hn) bids

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
/-- **Bid-independence.** The maximum of other bids does not depend on
bidder `i`'s own bid. This is the structural property that makes the
Vickrey mechanism incentive-compatible: the threshold a bidder faces
is determined entirely by the *other* bidders' actions.

Formally: replacing bidder `i`'s entry in a bid profile via
`Function.update` leaves `maxBidExcluding` unchanged. -/
@[simp]
theorem maxBidExcluding_update (bids : Fin n → α) (i : Fin n) (b : α)
    (hn : 2 ≤ n) :
    maxBidExcluding (Function.update bids i b) i hn =
    maxBidExcluding bids i hn := by
  simp only [maxBidExcluding]
  apply le_antisymm
  · exact Finset.sup'_le (others_nonempty i hn) _ fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) b bids]
      exact Finset.le_sup' bids hj
  · exact Finset.sup'_le (others_nonempty i hn) _ fun j hj => by
      have h : bids j = Function.update bids i b j :=
        Eq.symm (Function.update_of_ne (Finset.ne_of_mem_erase hj) b bids)
      rw [h]
      exact Finset.le_sup' (Function.update bids i b) hj

/-- Payoff for bidder `i` with private value `v` under bid profile `bids`. -/
noncomputable def payoff (v : α) (bids : Fin n → α) (i : Fin n)
    (hn : 2 ≤ n) : α :=
  utility v (maxBidExcluding bids i hn) (bids i)

/-- **Strategy-proofness of the Vickrey auction.**

For any bidder `i` with private value `v`, and any bid profile `bids`:
replacing `i`'s bid with their true value `v` yields at least as much
utility as replacing it with any alternative bid `b`.

This is a **dominant strategy** result — it holds for *every* profile of
other bids, with no assumptions on other bidders' rationality or behavior.

The proof combines two ingredients:
1. `truthful_dominates` — the abstract four-case dominance (from `Core`)
2. `maxBidExcluding_update` — bid-independence (the threshold doesn't move)

The relational structure of the property — comparing two runs of the same
mechanism under different inputs from one agent — is made explicit by the
`Function.update` construction (cf. Barthe et al., POPL 2015). -/
theorem strategyproof (v : α) (bids : Fin n → α) (i : Fin n) (b : α)
    (hn : 2 ≤ n) :
    payoff v (Function.update bids i v) i hn ≥
    payoff v (Function.update bids i b) i hn := by
  simp only [payoff, Function.update_self, maxBidExcluding_update]
  exact truthful_dominates v _ b

end Auction

end Vickrey
