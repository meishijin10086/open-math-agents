import OMAReductions.R_oeis_a391269_R1_H2_R1_H1_R1

-- Step oeis-a391269.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a391269.R1.H2.R1.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ p : ℕ, 3 < p → p ≤ 400 → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

theorem OMA.solution : OMA.R_oeis_a391269_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a391269_R1_H2_R1_H1_R1.H1_holds
