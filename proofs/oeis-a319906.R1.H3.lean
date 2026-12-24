import OMAReductions.R_oeis_a319906_R1

-- Step oeis-a319906.R1.H3: hypothesis H3 of reduction oeis-a319906.R1
-- Credit: @meishijin10086
-- H3 := ∀ p : ℕ, 3 ≤ p →     let u := (jacobiSym (-163) p:ℝ)/(p-1:ℝ)     0 < 1-u ∧ 0 ≤ -u-Real.log (1-u) ∧ -u-Real.log (1-u) ≤ 8/(p:ℝ)^2

theorem OMA.solution : OMA.R_oeis_a319906_R1.H3 := by
  intro p hp
  dsimp only
  set u : ℝ := (jacobiSym (-163) p : ℝ) / ((p : ℝ) - 1)
  have l : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have a : 0 < (p : ℝ) - 1 := by linarith
  have hjac_abs : |(jacobiSym (-163) p : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (-163) p with e | e | e <;> rw [e] <;> norm_num
  have hjac_le : (jacobiSym (-163) p : ℝ) ≤ 1 := by
    rcases jacobiSym.trichotomy (-163) p with e | e | e <;> rw [e] <;> norm_num
  have abs_u : |u| ≤ 2 / (p : ℝ) := by
    rw [abs_div, abs_of_pos a]
    rw [div_le_div_iff₀ a (by linarith)]
    nlinarith
  have small : u ≤ 1 / 2 := (div_le_iff₀ a).mpr (by linarith)
  have pos : 0 < 1 - u := by linarith
  refine ⟨pos, by linarith [Real.log_le_sub_one_of_pos pos], ?_⟩
  calc
    -u - Real.log (1 - u) ≤ -u - (1 - (1 - u)⁻¹) := by
      linarith [Real.one_sub_inv_le_log_of_pos pos]
    _ = u ^ 2 / (1 - u) := by
      field_simp
      ring
    _ ≤ 2 * |u| ^ 2 := by
      rw [sq_abs, div_le_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_left small (sq_nonneg u)]
    _ ≤ 2 * (2 / (p : ℝ)) ^ 2 := by
      gcongr
    _ = 8 / (p : ℝ) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      norm_num
