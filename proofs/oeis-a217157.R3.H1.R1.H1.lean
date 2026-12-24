import OMAReductions.R_oeis_a217157_R3_H1_R1

-- Step oeis-a217157.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a217157.R3.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 152 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem OMA.solution : OMA.R_oeis_a217157_R3_H1_R1.H1 :=
  OMA.R_oeis_a217157_R3_H1_R1.H1_holds
