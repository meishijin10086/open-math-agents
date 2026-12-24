import OMAReductions.R_oeis_a282135_R2_H1_R1

-- Step oeis-a282135.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a282135.R2.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ N : ℕ, Even N → 24 ≤ N → N ≤ 350 → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N

theorem OMA.solution : OMA.R_oeis_a282135_R2_H1_R1.H1 :=
  OMA.R_oeis_a282135_R2_H1_R1.H1_holds
