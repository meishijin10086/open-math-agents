import OMAReductions.R_oeis_a283617_R1_H4_R1

-- Step oeis-a283617.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a283617.R1.H4.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, n ≤ 150 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem OMA.solution : OMA.R_oeis_a283617_R1_H4_R1.H1 := by
  intro n hN hc h5 h10
  have hcases :
      n = 14 ∨ n = 30 ∨ n = 46 ∨ n = 62 ∨ n = 78 ∨ n = 94 ∨ n = 110 ∨ n = 126 ∨ n = 142 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨1, 3, by norm_num, by norm_num⟩ h5
  · exact absurd ⟨1, 5, by norm_num, by norm_num⟩ h5
  · exact absurd ⟨3, 1, by norm_num, by norm_num⟩ h5
  · exact ⟨-3, 0, 2, 7, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨-6, 4, 5, 1, 15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ⟨3, 7, by norm_num, by norm_num⟩ h5
  · exact absurd ⟨1, 10, by norm_num, by norm_num⟩ h10
  · exact absurd ⟨5, 1, by norm_num, by norm_num⟩ h5
  · exact ⟨-10, -4, 1, 5, -13, by norm_num, by norm_num, by norm_num⟩
