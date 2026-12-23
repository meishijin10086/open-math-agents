import OMAReductions.R_mo_193467_R1
import Mathlib

open Matrix Finset OMA.S_mo_193467

private lemma sum_rev_eq {n : ℕ} (f : Fin n → ℝ) :
    ∑ i : Fin n, f i.rev = ∑ i : Fin n, f i :=
  Fintype.sum_equiv Fin.revPerm (fun i => f i.rev) f (fun _ => rfl)

private lemma const_of_antitone_endpoints {n : ℕ} (hn : 0 < n) {x : Vec n} (hx : Antitone x)
    (heq : x ⟨0, hn⟩ = x ⟨n - 1, by omega⟩) : ∀ i j : Fin n, x i = x j := by
  have hall : ∀ i : Fin n, x i = x ⟨0, hn⟩ := by
    intro i
    have h1 : x i ≤ x ⟨0, hn⟩ := hx (show (⟨0, hn⟩ : Fin n) ≤ i by change 0 ≤ i.val; omega)
    have h2 : x ⟨n - 1, by omega⟩ ≤ x i := hx (show i ≤ ⟨n - 1, by omega⟩ by
      change i.val ≤ n - 1; omega)
    linarith
  intro i j
  rw [hall i, hall j]

private lemma prefixSum_succ {n : ℕ} (x : Vec n) (j : Fin n) :
    prefixSum x (j.val + 1) = prefixSum x j.val + x j := by
  unfold prefixSum
  have hnot : j ∉ univ.filter (fun i : Fin n => i.val < j.val) := by simp
  have heq :
      univ.filter (fun i : Fin n => i.val < j.val + 1) =
        insert j (univ.filter (fun i : Fin n => i.val < j.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases hij : i = j
      · exact Or.inl hij
      · refine Or.inr ?_
        have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        omega
    · rintro (rfl | h) <;> omega
  rw [heq, sum_insert hnot, add_comm]

private lemma card_filter_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have hbij :
      (univ.filter (fun i : Fin n => i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      have hmk : m < k := mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩, by simp [hmk], rfl⟩
  rw [hbij, card_range]

private lemma eq_aligned_of_const_left {n : ℕ} {a b c : Vec n}
    (ha : ∀ i j, a i = a j) (hw : weakBounds a b c) : c = aligned a b := by
  have hpre : ∀ k ≤ n, prefixSum c k = prefixSum (aligned a b) k := by
    intro k hk
    apply le_antisymm (hw.2 k)
    let S : Finset (Fin n) := univ.filter (fun i : Fin n => i.rev.val < k)
    have hcard : S.card = k := by
      have hbij : S.card = (univ.filter (fun i : Fin n => i.val < k)).card := by
        refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
        · intro i hi
          simp only [S, mem_filter, mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h
          exact Fin.rev_injective h
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨j.rev, by simp only [S, mem_filter, mem_univ, true_and, Fin.rev_rev]; exact hj,
            Fin.rev_rev j⟩
      rw [hbij, card_filter_lt k hk]
    have hsum : ∑ i ∈ S, opposite a b i = prefixSum (aligned a b) k := by
      unfold prefixSum aligned opposite
      refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [S, mem_filter, mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact Fin.rev_injective h
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        exact ⟨j.rev, by simp only [S, mem_filter, mem_univ, true_and, Fin.rev_rev]; exact hj,
          Fin.rev_rev j⟩
      · intro i _
        rw [ha i i.rev]
    have hlow := hw.1 S
    rw [hcard, hsum] at hlow
    exact hlow
  funext j
  have h1 := hpre (j.val + 1) (by omega)
  have h2 := hpre j.val (by omega)
  rw [prefixSum_succ, prefixSum_succ, h2] at h1
  linarith

private lemma eq_aligned_of_const_right {n : ℕ} {a b c : Vec n}
    (hb : ∀ i j, b i = b j) (hw : weakBounds a b c) : c = aligned a b := by
  have hpre : ∀ k ≤ n, prefixSum c k = prefixSum (aligned a b) k := by
    intro k hk
    apply le_antisymm (hw.2 k)
    let S : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < k)
    have hcard : S.card = k := card_filter_lt k hk
    have hsum : ∑ i ∈ S, opposite a b i = prefixSum (aligned a b) k := by
      unfold prefixSum aligned opposite
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i.rev i]
    have hlow := hw.1 S
    rw [hcard, hsum] at hlow
    exact hlow
  funext j
  have h1 := hpre (j.val + 1) (by omega)
  have h2 := hpre j.val (by omega)
  rw [prefixSum_succ, prefixSum_succ, h2] at h1
  linarith

private lemma realizes_aligned {n : ℕ} (a b : Vec n) : realizes a b (aligned a b) := by
  refine ⟨1, fun t => ?_⟩
  have hmat :
      t • (1 : Mat n) -
          (((1 : unitary (Mat n)) : Mat n) * diagonal a * ((1 : unitary (Mat n)) : Mat n)ᵀ) *
            diagonal b =
        diagonal (fun i => t - aligned a b i) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Submonoid.coe_one, one_mul, transpose_one, mul_one, diagonal_mul_diagonal,
      diagonal_apply, aligned]
    split_ifs <;> ring
  rw [hmat, det_diagonal]

theorem OMA.solution : OMA.R_mo_193467_R1.H1 := by
  intro n a b c ha hb _ _ _ _ hs
  have hsum_eq : (∑ i : Fin n, a i * b i) = ∑ i : Fin n, a i * b i.rev := by
    have h1 : (∑ i : Fin n, opposite a b i) = ∑ i : Fin n, aligned a b i :=
      hs.2.1.trans hs.2.2
    exact h1.symm
  have hdiff_zero : ∑ i : Fin n, (a i - a i.rev) * (b i - b i.rev) = 0 := by
    have h1 : (∑ i : Fin n, a i.rev * b i.rev) = ∑ i : Fin n, a i * b i :=
      sum_rev_eq (fun i => a i * b i)
    have h2 : (∑ i : Fin n, a i.rev * b i) = ∑ i : Fin n, a i * b i.rev := by
      have h := sum_rev_eq (fun i => a i * b i.rev)
      simpa [Fin.rev_rev] using h
    have hexp :
        (∑ i : Fin n, (a i - a i.rev) * (b i - b i.rev)) =
          (∑ i : Fin n, a i * b i) - (∑ i : Fin n, a i * b i.rev) -
            (∑ i : Fin n, a i.rev * b i) + (∑ i : Fin n, a i.rev * b i.rev) := by
      calc
        (∑ i : Fin n, (a i - a i.rev) * (b i - b i.rev))
          = ∑ i : Fin n, (a i * b i - a i * b i.rev - a i.rev * b i + a i.rev * b i.rev) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = (∑ i : Fin n, a i * b i) - (∑ i : Fin n, a i * b i.rev) -
              (∑ i : Fin n, a i.rev * b i) + (∑ i : Fin n, a i.rev * b i.rev) := by
              simp only [sum_add_distrib, sum_sub_distrib]
    rw [hexp, h1, h2, hsum_eq]
    ring
  have hterm_nn : ∀ i : Fin n, 0 ≤ (a i - a i.rev) * (b i - b i.rev) := by
    intro i
    rcases le_total i i.rev with h | h
    · have ha' : a i.rev ≤ a i := ha h
      have hb' : b i.rev ≤ b i := hb h
      nlinarith
    · have ha' : a i ≤ a i.rev := ha h
      have hb' : b i ≤ b i.rev := hb h
      nlinarith
  have hconst : (∀ i j, a i = a j) ∨ (∀ i j, b i = b j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (fun i => i.elim0)
    · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hdiff_zero
      let i0 : Fin n := ⟨0, hn⟩
      have h0 := hall0 i0 (mem_univ i0)
      have hrev : i0.rev = ⟨n - 1, by omega⟩ := by
        ext
        simp [i0, Fin.val_rev]
      rw [hrev] at h0
      rcases mul_eq_zero.mp h0 with ha0 | hb0
      · exact Or.inl (const_of_antitone_endpoints hn ha (sub_eq_zero.mp ha0))
      · exact Or.inr (const_of_antitone_endpoints hn hb (sub_eq_zero.mp hb0))
  have hc_eq : c = aligned a b := by
    rcases hconst with hca | hcb
    · exact eq_aligned_of_const_left hca hs.1
    · exact eq_aligned_of_const_right hcb hs.1
  exact ⟨hconst, hc_eq, hc_eq ▸ realizes_aligned a b⟩
