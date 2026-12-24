import OMAReductions.R_oeis_a111252_R1_H2_R1

-- Step oeis-a111252.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a111252.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ k : ℕ, k ≤ 200 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem OMA.solution : OMA.R_oeis_a111252_R1_H2_R1.H1 :=
  OMA.R_oeis_a111252_R1_H2_R1.H1_holds
