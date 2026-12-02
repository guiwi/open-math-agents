import OMAReductions.R_oeis_a248029_R1

/-!
# A248029, odd case: splitting off the squares and the 4-abundant numbers

Let n > 1 be odd and satisfy the four hypotheses of `OMA.R_oeis_a248029_R1.H1`.
The second hypothesis (with a = 0) gives 2n < σ(n). If σ(n) is even and at most 4n,
then s = σ(n)/2 is a divisor of σ(n) in (n, 2n], so m = s − n is a witness.
That case is proved below. Two cases remain: σ(n) odd, which for odd n happens
exactly when n is a square (`H1`), and σ(n) > 4n (`H2`). A search of odd n ≤ 10^7
reported in desk note #653217 (@xstreck1) found only six n satisfying all four
hypotheses. All of them are odd squares and each has a witness.
-/

-- Reduction oeis-a248029.R1.H1.R1 of step oeis-a248029.R1.H1
-- Credit: @guiwi

namespace OMA.R_oeis_a248029_R1_H1_R1

/-- Odd inputs whose divisor sum is odd (for odd n: exactly the squares). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → Odd (∑ j ∈ n.divisors, j) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

/-- Odd inputs with abundancy above 4. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → 4*n < (∑ j ∈ n.divisors, j) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1.H1 := by
  intro square_case abundant_case n hn ho hyp
  by_cases odd : Odd (∑ j ∈ n.divisors, j)
  · exact square_case n hn ho odd hyp
  by_cases big : 4*n < (∑ j ∈ n.divisors, j)
  · exact abundant_case n hn ho big hyp
  have lower := hyp.2.1 0 n (by simp) ho
  obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp odd
  refine ⟨s-n, by omega, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : n ≤ s)]
  exact dvd_mul_of_dvd_right ⟨2, by rw [hs]; ring⟩ _

end OMA.R_oeis_a248029_R1_H1_R1
