# Formalizing Strategy-Proofness of the Vickrey Auction in Lean 4

This tutorial walks through a machine-checked proof that truthful bidding is a
dominant strategy in a Vickrey (second-price sealed-bid) auction. The
formalization builds on Mathlib and compiles against Lean 4 / Mathlib4.

## Background

A **Vickrey auction** sells a single item to the highest bidder, who pays the
*second-highest* bid. William Vickrey showed in 1961 that this mechanism is
**strategy-proof**: every bidder maximizes their expected utility by bidding
their true private value, regardless of what other bidders do.

This is the simplest non-trivial result in mechanism design, and a natural
target for formal verification. The proof is short — a four-case analysis —
but the *design decisions* around how to represent bids, thresholds, and
utilities determine whether the mechanized proof is clean or painful.

### Why formalize this?

Strategy-proofness is a **relational property**: it compares two runs of the
same mechanism under different inputs from one agent (Barthe et al., POPL
2015). This makes it qualitatively different from typical functional
correctness properties. Getting the statement right — not just the proof —
is the interesting part.

## Project structure

```
Vickrey/
  Core.lean       -- Abstract utility, 4-case lemmas, dominance theorem
  Auction.lean    -- N-bidder auction, bid-independence, strategy-proofness
Vickrey.lean      -- Root (imports both)
```

The split mirrors the Caminati et al. Isabelle formalization: separate the
mathematical core (which is about ordered arithmetic) from the auction
infrastructure (which is about finsets and function updates).

## Part 1: The core — abstract utility and dominance

### Representing utility

The central abstraction is `utility v m b`: the payoff for a bidder with
private value `v`, facing threshold `m` (the max of other bids), when
placing bid `b`.

```lean
def utility (v m b : α) : α :=
  if m ≤ b then v - m else 0
```

Three design choices here:

1. **The threshold `m` is a parameter, not computed.** This decouples the
   dominance proof from the auction mechanism. The connection comes later.

2. **The type is generic** over any `[AddCommGroup α] [LinearOrder α]
   [IsOrderedAddMonoid α]` — the unbundled Mathlib replacement for the
   former `LinearOrderedAddCommGroup`. This means the proof works over
   `ℝ`, `ℚ`, `ℤ`, or any linearly ordered abelian group.

3. **Winning condition is `m ≤ b`** (weak inequality). This is an
   optimistic tie-breaking convention: if the bid equals the threshold,
   the bidder wins. The theorem holds under either convention, but `≤`
   makes the `m = v` boundary case (where utility is zero either way)
   fall into the "both win" case, keeping things clean.

### The four cases

The proof that `utility v m v ≥ utility v m b` splits on whether the
truthful bid `v` and the deviant bid `b` each clear the threshold `m`.
We isolate these as four named lemmas:

**Cases 1 & 2: both win / both lose.** Payoffs are equal.

```lean
lemma case_both_win (hv : m ≤ v) (hb : m ≤ b) :
    utility v m v = utility v m b := by
  simp [utility, hv, hb]

lemma case_both_lose (hv : ¬m ≤ v) (hb : ¬m ≤ b) :
    utility v m v = utility v m b := by
  simp [utility, hv, hb]
```

Both are definitional: `simp` unfolds the `if` and the two sides become
syntactically equal. Note that these lemmas don't even need
`IsOrderedAddMonoid` — they hold in any `AddCommGroup` with a
`LinearOrder` (the `omit` annotation makes this explicit).

**Case 3: truthful wins, deviant loses.** The truthful bid gets `v - m ≥ 0`
(since `m ≤ v`), while the deviant gets `0`.

```lean
lemma case_truthful_wins (hv : m ≤ v) (hb : ¬m ≤ b) :
    utility v m v ≥ utility v m b := by
  simp [utility, hv, hb, sub_nonneg.mpr hv]
```

The key lemma from Mathlib: `sub_nonneg.mpr : m ≤ v → 0 ≤ v - m`.

**Case 4: deviant wins, truthful loses.** The deviant bid wins but gets
`v - m < 0` (since `v < m`), worse than the `0` from losing.

```lean
lemma case_deviant_wins (hv : ¬m ≤ v) (hb : m ≤ b) :
    utility v m v ≥ utility v m b := by
  simp [utility, hv, hb]
  exact (not_le.mp hv).le
```

After `simp` resolves the `if` branches, the goal reduces to `v ≤ m`.
We get `v < m` from `not_le.mp hv` and weaken to `≤` with `.le`.

### The dominance theorem

```lean
theorem truthful_dominates (v m b : α) : utility v m v ≥ utility v m b := by
  by_cases hv : m ≤ v <;> by_cases hb : m ≤ b
  · exact (case_both_win hv hb).symm.le
  · exact case_truthful_wins hv hb
  · exact case_deviant_wins hv hb
  · exact (case_both_lose hv hb).symm.le
```

The `by_cases <;> by_cases` gives four goals. Each is closed by the
corresponding lemma. For the equality cases, `.symm.le` converts
`a = b` to `b ≤ a` (since `≥` is `fun a b => b ≤ a`).

### Individual rationality (bonus)

A corollary: truthful utility is always non-negative.

```lean
theorem truthful_nonneg (v m : α) : utility v m v ≥ 0 := by
  simp only [utility, ge_iff_le]
  split
  · exact sub_nonneg.mpr ‹_›
  · exact le_refl _
```

If you win, `v - m ≥ 0`; if you lose, `0 ≥ 0`.

## Part 2: The auction — lifting to n bidders

### Bid profiles and the max-of-others

Bidders are indexed by `Fin n`. A bid profile is `Fin n → α`. The threshold
for bidder `i` is the maximum bid among all other bidders:

```lean
noncomputable def maxBidExcluding (bids : Fin n → α) (i : Fin n)
    (hn : 2 ≤ n) : α :=
  (Finset.univ.erase i).sup' (others_nonempty i hn) bids
```

`Finset.sup'` computes the supremum of a nonempty finset. The
`others_nonempty` lemma proves `Finset.univ.erase i` is nonempty when
`n ≥ 2` (at least one other bidder exists):

```lean
lemma others_nonempty (i : Fin n) (hn : 2 ≤ n) :
    (Finset.univ.erase i).Nonempty := by
  have : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp; omega
  exact Finset.card_pos.mp this
```

The proof: erasing one element from `Fin n` leaves `n - 1` elements;
`n ≥ 2` implies `n - 1 ≥ 1 > 0`, so the set is nonempty. The `omega`
tactic handles the arithmetic.

### Bid-independence

The key structural property of the Vickrey mechanism: the threshold bidder
`i` faces doesn't depend on `i`'s own bid.

```lean
theorem maxBidExcluding_update (bids : Fin n → α) (i : Fin n) (b : α)
    (hn : 2 ≤ n) :
    maxBidExcluding (Function.update bids i b) i hn =
    maxBidExcluding bids i hn
```

The proof shows `≤` in both directions. In each direction, `sup'_le`
reduces the goal to showing each element of the finset is bounded, and
`Function.update_of_ne` tells us `(update bids i b) j = bids j` for
`j ≠ i`. Then `le_sup'` gives the bound from the other `sup'`.

This theorem only needs `[LinearOrder α]` — no group structure. The
`omit` annotation drops the unused typeclasses.

### Strategy-proofness

The payoff for bidder `i` is their utility given the threshold:

```lean
noncomputable def payoff (v : α) (bids : Fin n → α) (i : Fin n)
    (hn : 2 ≤ n) : α :=
  utility v (maxBidExcluding bids i hn) (bids i)
```

The main theorem: replacing bidder `i`'s bid with their true value `v`
yields at least as much utility as any alternative bid `b`.

```lean
theorem strategyproof (v : α) (bids : Fin n → α) (i : Fin n) (b : α)
    (hn : 2 ≤ n) :
    payoff v (Function.update bids i v) i hn ≥
    payoff v (Function.update bids i b) i hn := by
  simp only [payoff, Function.update_self, maxBidExcluding_update]
  exact truthful_dominates v _ b
```

The proof is three lines:

1. **Unfold** `payoff` and simplify `(update bids i v) i` to `v` and
   `(update bids i b) i` to `b` via `Function.update_self`.
2. **Rewrite** both `maxBidExcluding (update ...)` to `maxBidExcluding bids`
   via `maxBidExcluding_update`.
3. **Apply** `truthful_dominates` to close the goal.

The `Function.update` construction makes the relational nature of the
property explicit: we compare two bid profiles that differ only at
position `i`, with everything else held fixed.

## Design notes

### Comparison with the Isabelle formalization

Caminati et al.'s Isabelle formalization uses a similar structure (four
case lemmas + bid-independence), but works with concrete natural-number
bids and a more elaborate auction datatype. Our formalization:

- Is generic over any linearly ordered abelian group
- Uses Lean 4's `Function.update` instead of explicit "bid replacement"
- Factors the proof into `Core` (pure arithmetic) and `Auction` (finset
  infrastructure), making the core theorem reusable

### What's not here

This formalization covers the *single-item* Vickrey auction. Extensions
that would be interesting to formalize:

- **VCG mechanism** (multi-item generalization)
- **Revenue equivalence** with first-price auctions
- **Weak vs. strict dominance** (our proof shows weak dominance; strict
  dominance requires showing the deviation *strictly* hurts in some cases)
- **Tie-breaking** (our `m ≤ b` convention sidesteps ties; a full
  treatment would need an explicit tie-breaking rule)

## Building

```bash
lake update          # resolve dependencies
lake exe cache get   # download pre-built Mathlib (optional but saves hours)
lake build           # compile
```

Requires [elan](https://github.com/leanprover/elan) (the Lean version
manager). The toolchain version is pinned in `lean-toolchain`.
