import OMAReductions.R_arxiv_2510_19508_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2510_19508

private lemma sum_split (n : ℕ) (hn : 2 ≤ n) :
    purity n (conjSpectrum n) =
      (topCount n : ℝ) * (6 / (9 * (n : ℝ) + shift n)) ^ 2 +
        ((3 * n - topCount n : ℕ) : ℝ) * (2 / (9 * (n : ℝ) + shift n)) ^ 2 := by
  have ht : topCount n ≤ 3 * n := by
    unfold topCount
    split_ifs <;> omega
  unfold purity conjSpectrum
  have hdisj : Disjoint (Finset.Icc 1 (topCount n)) (Finset.Icc (topCount n + 1) (3 * n)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  have hunion :
      Finset.Icc 1 (3 * n) =
        Finset.Icc 1 (topCount n) ∪ Finset.Icc (topCount n + 1) (3 * n) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have h1 :
      ∑ i ∈ Finset.Icc 1 (topCount n),
          (if i ≤ topCount n then 6 / (9 * (n : ℝ) + shift n)
            else 2 / (9 * (n : ℝ) + shift n)) ^ 2 =
        (topCount n : ℝ) * (6 / (9 * (n : ℝ) + shift n)) ^ 2 := by
    calc
      ∑ i ∈ Finset.Icc 1 (topCount n),
          (if i ≤ topCount n then 6 / (9 * (n : ℝ) + shift n)
            else 2 / (9 * (n : ℝ) + shift n)) ^ 2
        = ∑ _i ∈ Finset.Icc 1 (topCount n), (6 / (9 * (n : ℝ) + shift n)) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            simp [hi.2]
      _ = (topCount n : ℝ) * (6 / (9 * (n : ℝ) + shift n)) ^ 2 := by
            simp [Finset.sum_const, Nat.card_Icc]
  have h2 :
      ∑ i ∈ Finset.Icc (topCount n + 1) (3 * n),
          (if i ≤ topCount n then 6 / (9 * (n : ℝ) + shift n)
            else 2 / (9 * (n : ℝ) + shift n)) ^ 2 =
        ((3 * n - topCount n : ℕ) : ℝ) * (2 / (9 * (n : ℝ) + shift n)) ^ 2 := by
    calc
      ∑ i ∈ Finset.Icc (topCount n + 1) (3 * n),
          (if i ≤ topCount n then 6 / (9 * (n : ℝ) + shift n)
            else 2 / (9 * (n : ℝ) + shift n)) ^ 2
        = ∑ _i ∈ Finset.Icc (topCount n + 1) (3 * n), (2 / (9 * (n : ℝ) + shift n)) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            have hnot : ¬ i ≤ topCount n := by omega
            simp [hnot]
      _ = ((3 * n - topCount n : ℕ) : ℝ) * (2 / (9 * (n : ℝ) + shift n)) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            congr 2
            omega
  rw [h1, h2]

theorem OMA.solution : OMA.R_arxiv_2510_19508_R1_H2_R1.H2 := by
  intro n hn
  rw [sum_split n hn]
  set q := n / 4 with hq_def
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hn_eq : n = 4 * q := by omega
    have htc : topCount n = 3 * q := by
      unfold topCount
      rw [if_pos h0]
      omega
    have hsh : shift n = 0 := by unfold shift; rw [if_pos h0]
    have hcv : conjValue n = 4 / (9 * (n : ℝ)) := by unfold conjValue; rw [if_pos h0]
    have hrem : 3 * n - topCount n = 9 * q := by omega
    rw [hrem, htc, hsh, hcv]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : 0 < q := by omega
      exact_mod_cast this
    have hnR : (n : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hn_eq
    rw [hnR]
    push_cast
    field_simp
    ring
  · have hn_eq : n = 4 * q + 1 := by omega
    have htc : topCount n = 3 * q + 1 := by
      unfold topCount
      rw [if_neg (by omega), if_pos h1]
      omega
    have hsh : shift n = 1 := by unfold shift; rw [if_neg (by omega), if_pos h1]
    have hcv : conjValue n = (36 * (n : ℝ) + 8) / (9 * (n : ℝ) + 1) ^ 2 := by
      unfold conjValue; rw [if_neg (by omega), if_pos h1]
    have hrem : 3 * n - topCount n = 9 * q + 2 := by omega
    rw [hrem, htc, hsh, hcv]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hnR : (n : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast hn_eq
    rw [hnR]
    push_cast
    have hden : (9 * (4 * (q : ℝ) + 1) + 1 : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  · have hn_eq : n = 4 * q + 2 := by omega
    have htc : topCount n = 3 * q + 2 := by
      unfold topCount
      rw [if_neg (by omega), if_neg (by omega), if_pos h2]
      omega
    have hsh : shift n = 2 := by
      unfold shift; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
    have hcv : conjValue n = (36 * (n : ℝ) + 16) / (9 * (n : ℝ) + 2) ^ 2 := by
      unfold conjValue; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
    have hrem : 3 * n - topCount n = 9 * q + 4 := by omega
    rw [hrem, htc, hsh, hcv]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hnR : (n : ℝ) = 4 * (q : ℝ) + 2 := by exact_mod_cast hn_eq
    rw [hnR]
    push_cast
    have hden : (9 * (4 * (q : ℝ) + 2) + 2 : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  · have hn_eq : n = 4 * q + 3 := by omega
    have htc : topCount n = 3 * q + 2 := by
      unfold topCount
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    have hsh : shift n = -1 := by
      unfold shift; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hcv : conjValue n = (36 * (n : ℝ) - 8) / (9 * (n : ℝ) - 1) ^ 2 := by
      unfold conjValue; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hrem : 3 * n - topCount n = 9 * q + 7 := by omega
    rw [hrem, htc, hsh, hcv]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hnR : (n : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast hn_eq
    rw [hnR]
    push_cast
    have hden : (9 * (4 * (q : ℝ) + 3) + (-1 : ℝ)) ≠ 0 := by linarith
    have hden2 : (9 * (4 * (q : ℝ) + 3) - 1 : ℝ) ≠ 0 := by linarith
    field_simp [hden, hden2]
    ring
