import OMAReductions.R_oeis_a258802_R1_H2_R1

-- Step oeis-a258802.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a258802.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 400 → p % 4 = 3 → ¬ (2 * p - 3).Prime → ¬ (3 * p - 8).Prime → ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime

private lemma not_prime_of_dvd {n m : ℕ} (hm : 1 < m) (hmn : m < n) (hd : m ∣ n) : ¬ n.Prime :=
  fun hp => by
    rcases hp.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega

private lemma h1_1 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 25)
    (hp : (4 * k + 3).Prime) (h2 : ¬ (2 * (4 * k + 3) - 3).Prime)
    (h3 : ¬ (3 * (4 * k + 3) - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      4 * k + 3 = c + b * d ∧ (d + b * c).Prime := by
  interval_cases k
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨5, by decide⟩ hp).elim
  · exact ⟨5, 4, 3, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨9, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨7, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨13, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact ⟨7, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨17, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨11, by decide⟩ hp).elim
  · exact ⟨8, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨21, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨25, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨29, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨13, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨19, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨33, by decide⟩ hp).elim
  · exact ⟨11, 4, 9, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩

private lemma h1_2 (k : ℕ) (hlo : 26 ≤ k) (hhi : k ≤ 50)
    (hp : (4 * k + 3).Prime) (h2 : ¬ (2 * (4 * k + 3) - 3).Prime)
    (h3 : ¬ (3 * (4 * k + 3) - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      4 * k + 3 = c + b * d ∧ (d + b * c).Prime := by
  interval_cases k
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨37, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨23, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨17, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨41, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact ⟨13, 1, 10, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨45, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 11) (by decide) (by decide) ⟨13, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨49, by decide⟩ hp).elim
  · exact ⟨17, 15, 8, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨31, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨53, by decide⟩ hp).elim
  · exact ⟨13, 7, 12, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨57, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨35, by decide⟩ hp).elim
  · exact ⟨16, 3, 11, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨61, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 11) (by decide) (by decide) ⟨17, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨65, by decide⟩ hp).elim
  · exact ⟨15, 4, 13, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨29, by decide⟩ hp).elim

private lemma h1_3 (k : ℕ) (hlo : 51 ≤ k) (hhi : k ≤ 75)
    (hp : (4 * k + 3).Prime) (h2 : ¬ (2 * (4 * k + 3) - 3).Prime)
    (h3 : ¬ (3 * (4 * k + 3) - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      4 * k + 3 = c + b * d ∧ (d + b * c).Prime := by
  interval_cases k
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨69, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨43, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨73, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (h3 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨77, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨47, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨81, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 13) (by decide) (by decide) ⟨19, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨85, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨37, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨89, by decide⟩ hp).elim
  · exact ⟨19, 5, 14, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨55, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨93, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨41, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨97, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨59, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 13) (by decide) (by decide) ⟨23, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨101, by decide⟩ hp).elim

private lemma h1_4 (k : ℕ) (hlo : 76 ≤ k) (hhi : k ≤ 99)
    (hp : (4 * k + 3).Prime) (h2 : ¬ (2 * (4 * k + 3) - 3).Prime)
    (h3 : ¬ (3 * (4 * k + 3) - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      4 * k + 3 = c + b * d ∧ (d + b * c).Prime := by
  interval_cases k
  · exact ⟨19, 3, 16, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨105, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 11) (by decide) (by decide) ⟨29, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 17) (by decide) (by decide) ⟨19, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨109, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨67, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨113, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨49, by decide⟩ hp).elim
  · exact (h2 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨117, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨71, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨121, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact (not_prime_of_dvd (m := 7) (by decide) (by decide) ⟨53, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨125, by decide⟩ hp).elim
  · exact (h3 (by norm_num)).elim
  · exact ⟨20, 3, 19, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨129, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 17) (by decide) (by decide) ⟨23, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 5) (by decide) (by decide) ⟨79, by decide⟩ hp).elim
  · exact (not_prime_of_dvd (m := 3) (by decide) (by decide) ⟨133, by decide⟩ hp).elim

theorem OMA.solution : OMA.R_oeis_a258802_R1_H2_R1.H1 := by
  intro p hp h7 h400 hmod h2 h3
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  by_cases h1 : k ≤ 25
  · exact h1_1 k (by omega) h1 hp h2 h3
  · by_cases h2' : k ≤ 50
    · exact h1_2 k (by omega) h2' hp h2 h3
    · by_cases h3' : k ≤ 75
      · exact h1_3 k (by omega) h3' hp h2 h3
      · exact h1_4 k (by omega) (by omega) hp h2 h3
