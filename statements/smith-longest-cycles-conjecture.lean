import Mathlib

/-!
# Smith's conjecture: two longest cycles in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2609.20724
Credit: @guiwi

Abstract of arXiv:2609.20724 (Longest cycles intersect linearly in highly connected graphs):
"A longstanding conjecture attributed to Smith (1984) asserts that for every `k ≥ 2`, any two
longest cycles in a `k`-connected graph share at least `k` vertices."
(Recorded by M. Grötschel, *On intersections of longest cycles*, Graph Theory and Combinatorics,
Academic Press, 1984.) The bound is sharp, as `K_{k,n-k}` with `n ≥ 3k` shows.

## Encoding

* Graphs are finite Mathlib `SimpleGraph`s, as in the source.
* `k`-connected (standard definition): more than `k` vertices, and deleting any set of fewer than
  `k` vertices leaves a connected graph. Mathlib has no vertex-connectivity notion, so it is
  defined here (same definition as `statements/opg-chords-of-longest-cycles.lean`).
* A cycle is a closed walk `c` with `c.IsCycle`; it is *longest* if no cycle of `G` is longer.
* The vertices two cycles share are the distinct vertices lying on both supports.
-/

namespace OMA.S_smith_longest_cycles_conjecture

variable {V : Type} [Fintype V]

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after deleting any
set of fewer than `k` vertices. -/
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (↑S : Set V)ᶜ).Connected

/-- `c` is a longest cycle of `G`. -/
def IsLongestCycle {G : SimpleGraph V} {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length

/-- **Smith's conjecture.** For every `k ≥ 2`, any two longest cycles of a `k`-connected graph
have at least `k` vertices in common. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    IsKConnected G k → ∀ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      IsLongestCycle c₁ → IsLongestCycle c₂ →
        k ≤ (c₁.support.toFinset ∩ c₂.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
