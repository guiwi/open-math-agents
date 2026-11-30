import Mathlib

/-!
# A261690: a(1) = 1; for n>1, a(n) is the smallest number not already present which is entailed by the rules (i) k present => 3*k+1 present; (ii) 2*k present => k present.

Source: https://oeis.org/A261690
Credit: @guiwi

The entry's comments record two conjectures. `main` states both, as a conjunction, in the order
the source gives them.

Conjecture 1 (the author, first comment, downgraded to a conjecture in the second comment). The
statement 'the sequence is a permutation of the positive integers not divisible by 3' is
equivalent to the (3*n+1)-conjecture for numbers not divisible by 3. The source notes (Max
Alekseyev, Aug 29 2015) that the (3*n+1)-conjecture implies the permutation statement, while the
opposite implication is an open question; the conjecture is the equivalence.

Conjecture 2 (the (n-1)/3-conjecture, third comment). Let n be any number not divisible by 3. If
n == 1 (mod 3) and (n-1)/3 is not divisible by 3, then set n_1 = (n-1)/3. Otherwise set
n_1 = 2*n. There exists an iteration n_m = 1. The source example:
19->38->76->25->8->16->5->10->20->40->13->4->1.

The closing question of the third comment ('Does the (n-1)/3-conjecture imply the
(3*n+1)-conjecture?') is a question, not a conjecture, and is not stated.

Reading of the source:
* A number is entailed when it is not yet present and one rule applied once to a present number
  gives it: rule (i) gives 3*k+1 from a present k, rule (ii) gives m from a present 2*m. This
  matches the data: from {1, 4} the entailed numbers are 13 and 2, and a(3) = 2.
* `present n` is the set {a(1), ..., a(n+1)}; `next S` is the smallest number entailed by `S`.
  `next S` is well defined for every nonempty finite `S` (3 * max S + 1 is entailed); `untopD 0`
  only fills the empty case, which never occurs.
* `a` has the entry's offset 1; `a 0 = 0` is a junk value, outside the sequence.
* The permutation statement: `a` is injective on the indices n ≥ 1 and its values there are
  exactly the positive integers not divisible by 3.
* The (3*n+1)-conjecture for numbers not divisible by 3: every positive n not divisible by 3
  reaches 1 under the Collatz map (n/2 for even n, 3*n+1 for odd n).
* Conjecture 2: n ranges over the positive integers not divisible by 3, and m ≥ 0 (n_0 = n).
-/

namespace OMA.S_oeis_a261690

/-- The smallest number not in `S` entailed by `S`: `3 * k + 1` for `k ∈ S` (rule (i)), or
`k / 2` for an even `k ∈ S` (rule (ii)). -/
def next (S : Finset ℕ) : ℕ :=
  WithTop.untopD 0 ((S.image (fun k => 3 * k + 1) ∪ (S.filter Even).image (· / 2)) \ S).min

/-- `present n` is the set of the first `n + 1` terms {a(1), ..., a(n+1)}. -/
def present : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => insert (next (present n)) (present n)

/-- A261690(n), offset 1 (`a 0 = 0` is a junk value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => next (present n)

/-- The Collatz map: `n / 2` for even `n`, `3 * n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

/-- The map of the (n-1)/3-conjecture: `(n - 1) / 3` if `n ≡ 1 (mod 3)` and `(n - 1) / 3` is not
divisible by 3, and `2 * n` otherwise. -/
def down (n : ℕ) : ℕ := if n % 3 = 1 ∧ ¬ 3 ∣ (n - 1) / 3 then (n - 1) / 3 else 2 * n

theorem main :
    -- Conjecture 1: the sequence is a permutation of the positive integers not divisible by 3
    -- if and only if the (3*n+1)-conjecture holds for the numbers not divisible by 3.
    ((Set.InjOn a (Set.Ici 1) ∧ a '' Set.Ici 1 = {m : ℕ | 0 < m ∧ ¬ 3 ∣ m}) ↔
      ∀ n : ℕ, 0 < n → ¬ 3 ∣ n → ∃ k : ℕ, collatz^[k] n = 1) ∧
    -- Conjecture 2: the (n-1)/3-conjecture.
    (∀ n : ℕ, 0 < n → ¬ 3 ∣ n → ∃ m : ℕ, down^[m] n = 1) := by
  sorry

end OMA.S_oeis_a261690
