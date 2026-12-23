import OMAReductions.R_oeis_a357506_R1_H2_R1
import Mathlib

/-!
# Jacobsthal-Kazandzidis supercongruence (`oeis-a357506.R1.H2.R1.H3`)

Proves that for every prime `p ≥ 5` and every `r ≥ 1`,
`(2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)]`.

Setting `M = p ^ r`, `m = p ^ (r - 1)`, and `S = {j ∈ (0, M) | ¬ p ∣ j}`, separating
multiples and non-multiples of `p` in `(2 * M)! / (M! * M!)` gives the exact `ℕ` identity
`(2 * M).choose M * ∏ j ∈ S, j = (2 * m).choose m * ∏ j ∈ S, (M + j)`.
Working in `ZMod (p ^ (3 * r))` (where `M ^ 3 = 0`), expanding `2 * ∏ j ∈ S, (1 + M * j⁻¹)`
yields `2 + 2 * M * S1 + M ^ 2 * (S1 ^ 2 - S2)`. Reindexing by `j ↦ (2 * j) % M` gives
`3 * S2 = 0` in `ZMod M` (hence `M ^ 2 * S2 = 0` in `ZMod (p ^ (3 * r))`), and pairing
`j` with `M - j` yields `2 * M * S1 = - M ^ 2 * S2 = 0` and `M ^ 2 * S1 ^ 2 = 0`.
Cancelling the units `2` and `∏ j ∈ S, j` completes the congruence.
-/

namespace OMA.P_oeis_a357506_R1_H2_R1_H3

private lemma prod_Ioc_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.Ioc 0 n, j = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hIoc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma factorial_mul_split (p n : ℕ) (hp : 0 < p) :
    (p * n).factorial =
      p ^ n * n.factorial * ∏ j ∈ (Finset.Ioc 0 (p * n)).filter (fun j => ¬ p ∣ j), j := by
  rw [← prod_Ioc_eq_factorial (p * n),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Ioc 0 (p * n)) (fun j => p ∣ j)]
  congr 1
  have hbij : ∏ j ∈ (Finset.Ioc 0 (p * n)).filter (fun j => p ∣ j), j =
      ∏ i ∈ Finset.Ioc 0 n, (p * i) := by
    symm
    refine Finset.prod_nbij (fun i => p * i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨Nat.mul_pos hp hi.1, Nat.mul_le_mul_left p hi.2⟩, dvd_mul_right p i⟩
    · intro i1 _ i2 _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hj
      rcases hj.2 with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_Ioc]
      exact ⟨Nat.pos_of_mul_pos_left hj.1.1, Nat.le_of_mul_le_mul_left hj.1.2 hp⟩
    · intro _ _
      rfl
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc, Nat.sub_zero,
    prod_Ioc_eq_factorial]

private lemma choose_mul_prod_eq {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    let M := p ^ r
    let m := p ^ (r - 1)
    let S := (Finset.Ioc 0 M).filter (fun j => ¬ p ∣ j)
    (2 * M).choose M * (∏ j ∈ S, j) = (2 * m).choose m * (∏ j ∈ S, (M + j)) := by
  intro M m S
  have hM : M = p * m := by
    change p ^ r = p * p ^ (r - 1)
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2M : 2 * M = p * (2 * m) := by rw [hM]; ring
  have hpM : p ∣ M := by rw [hM]; exact dvd_mul_right p m
  have hS_split :
      ∏ j ∈ (Finset.Ioc 0 (2 * M)).filter (fun j => ¬ p ∣ j), j =
        (∏ j ∈ S, j) * (∏ j ∈ S, (M + j)) := by
    let T := S.image (fun j => M + j)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [S, T, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image] at hxS hxT
      rcases hxT with ⟨y, hy, rfl⟩
      omega
    have hunion : (Finset.Ioc 0 (2 * M)).filter (fun j => ¬ p ∣ j) = S ∪ T := by
      ext j
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hj0, hj2M⟩, hnd⟩
        by_cases hle : j ≤ M
        · exact Or.inl ⟨⟨hj0, hle⟩, hnd⟩
        · right
          refine ⟨j - M, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          intro hdvd
          apply hnd
          have heq : j = M + (j - M) := by omega
          rw [heq]
          exact dvd_add hpM hdvd
      · rintro (⟨⟨hj0, hjM⟩, hnd⟩ | ⟨y, ⟨⟨hy0, hyM⟩, hnd⟩, rfl⟩)
        · exact ⟨⟨hj0, by omega⟩, hnd⟩
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro hdvd
          exact hnd ((Nat.dvd_add_right hpM).mp hdvd)
    rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => by omega)]
  have hfac2M := factorial_mul_split p (2 * m) hp.pos
  rw [← h2M, hS_split] at hfac2M
  have hfacM := factorial_mul_split p m hp.pos
  rw [← hM] at hfacM
  have hchM : (2 * M).choose M * M.factorial * M.factorial = (2 * M).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    simpa [show 2 * M - M = M by omega] using h
  have hchm : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using h
  set P := ∏ j ∈ S, j
  set Q := ∏ j ∈ S, (M + j)
  have hPpos : 0 < P := Finset.prod_pos fun j hj => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).1
  have hcancel_pos : 0 < p ^ (2 * m) * m.factorial * m.factorial * P := by
    have h1 : 0 < p ^ (2 * m) := pow_pos hp.pos _
    have h2 : 0 < m.factorial := Nat.factorial_pos _
    positivity
  apply Nat.eq_of_mul_eq_mul_right hcancel_pos
  have hpow : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
  calc ((2 * M).choose M * P) * (p ^ (2 * m) * m.factorial * m.factorial * P)
      = (2 * M).choose M * (p ^ m * m.factorial * P) * (p ^ m * m.factorial * P) := by
          rw [hpow]; ring
    _ = (2 * M).choose M * M.factorial * M.factorial := by rw [← hfacM]
    _ = (2 * M).factorial := hchM
    _ = p ^ (2 * m) * (2 * m).factorial * (P * Q) := hfac2M
    _ = p ^ (2 * m) * ((2 * m).choose m * m.factorial * m.factorial) * (P * Q) := by rw [← hchm]
    _ = ((2 * m).choose m * Q) * (p ^ (2 * m) * m.factorial * m.factorial * P) := by ring

private lemma two_mul_prod_one_add_mul {α R : Type*} [DecidableEq α] [CommRing R]
    (c : R) (hc : c ^ 3 = 0) (f : α → R) (T : Finset α) :
    2 * ∏ i ∈ T, (1 + c * f i) =
      2 + 2 * c * (∑ i ∈ T, f i) + c ^ 2 * ((∑ i ∈ T, f i) ^ 2 - ∑ i ∈ T, (f i) ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep : 2 * ((1 + c * f a) * ∏ i ∈ T, (1 + c * f i)) =
        (1 + c * f a) * (2 * ∏ i ∈ T, (1 + c * f i)) := by ring
    rw [hstep, ih]
    linear_combination (f a * ((∑ i ∈ T, f i) ^ 2 - ∑ i ∈ T, (f i) ^ 2)) * hc

private lemma isUnit_of_not_dvd_prime_pow {p k j : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ j) :
    IsUnit (j : ZMod (p ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right k

private lemma zmod_inv_mul_eq {n : ℕ} {a b : ZMod n} (ha : IsUnit a) (hb : IsUnit b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  apply (ha.mul hb).mul_left_cancel
  calc a * b * (a * b)⁻¹ = 1 := ZMod.mul_inv_of_unit (a * b) (ha.mul hb)
    _ = (a * a⁻¹) * (b * b⁻¹) := by
        rw [ZMod.mul_inv_of_unit a ha, ZMod.mul_inv_of_unit b hb, mul_one]
    _ = a * b * (a⁻¹ * b⁻¹) := by ring

private lemma sum_inv_sq_eq_zero_zmod {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    let M := p ^ r
    let S := (Finset.Ioc 0 M).filter (fun j => ¬ p ∣ j)
    ∑ j ∈ S, ((j : ZMod M)⁻¹) ^ 2 = 0 := by
  intro M S
  have hMpos : 0 < M := pow_pos hp.pos r
  have h2nd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3nd : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h2u : IsUnit (2 : ZMod M) := by
    simpa using isUnit_of_not_dvd_prime_pow (k := r) hp h2nd
  have h3u : IsUnit (3 : ZMod M) := by
    simpa using isUnit_of_not_dvd_prime_pow (k := r) hp h3nd
  have h2cop : Nat.Coprime 2 M := (hp.coprime_iff_not_dvd.mpr h2nd).symm.pow_right r
  have hpM : p ∣ M := dvd_pow_self p (by omega)
  have hsum_eq : ∑ j ∈ S, ((j : ZMod M)⁻¹) ^ 2 =
      ∑ j ∈ S, ((((2 * j) % M : ℕ) : ZMod M)⁻¹) ^ 2 := by
    symm
    refine Finset.sum_nbij (fun j => (2 * j) % M) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
      have hnd2j : ¬ p ∣ (2 * j) := fun hd =>
        (hp.dvd_mul.mp hd).elim h2nd hj.2
      have hndmod : ¬ p ∣ ((2 * j) % M) := by
        intro hd
        have hdiv : p ∣ M * (2 * j / M) + (2 * j) % M :=
          dvd_add (dvd_mul_of_dvd_left hpM _) hd
        rw [Nat.div_add_mod] at hdiv
        exact hnd2j hdiv
      have hpos : 0 < (2 * j) % M := by
        by_contra h0
        have heq0 : (2 * j) % M = 0 := by omega
        exact hndmod (by rw [heq0]; exact dvd_zero p)
      exact ⟨⟨hpos, (Nat.mod_lt _ hMpos).le⟩, hndmod⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hj1 hj2
      have hmod : 2 * j1 ≡ 2 * j2 [MOD M] := heq
      have hmod' : j1 ≡ j2 [MOD M] := Nat.ModEq.cancel_left_of_coprime h2cop.symm hmod
      have hlt1 : j1 < M := by
        rcases lt_or_eq_of_le hj1.1.2 with h | rfl
        · exact h
        · exact (hj1.2 hpM).elim
      have hlt2 : j2 < M := by
        rcases lt_or_eq_of_le hj2.1.2 with h | rfl
        · exact h
        · exact (hj2.2 hpM).elim
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod'
      exact hmod'
    · intro y hy
      have himg : (S.image (fun j => (2 * j) % M)).card = S.card := by
        rw [Finset.card_image_of_injOn]
        intro j1 hj1 j2 hj2 heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hj1 hj2
        have hmod' : j1 ≡ j2 [MOD M] := Nat.ModEq.cancel_left_of_coprime h2cop.symm heq
        have hlt1 : j1 < M := lt_of_le_of_ne hj1.1.2 (fun h => hj1.2 (h ▸ hpM))
        have hlt2 : j2 < M := lt_of_le_of_ne hj2.1.2 (fun h => hj2.2 (h ▸ hpM))
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod'
        exact hmod'
      have hsub : S.image (fun j => (2 * j) % M) ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
        have hnd2j : ¬ p ∣ (2 * j) := fun hd => (hp.dvd_mul.mp hd).elim h2nd hj.2
        have hndmod : ¬ p ∣ ((2 * j) % M) := by
          intro hd
          have hdiv : p ∣ M * (2 * j / M) + (2 * j) % M :=
            dvd_add (dvd_mul_of_dvd_left hpM _) hd
          rw [Nat.div_add_mod] at hdiv
          exact hnd2j hdiv
        have hpos : 0 < (2 * j) % M := by
          by_contra h0
          exact hndmod (by rw [show (2 * j) % M = 0 by omega]; exact dvd_zero p)
        exact ⟨⟨hpos, (Nat.mod_lt _ hMpos).le⟩, hndmod⟩
      have heq_set : S.image (fun j => (2 * j) % M) = S :=
        Finset.eq_of_subset_of_card_le hsub himg.ge
      rw [← heq_set] at hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · intro _ _
      rfl
  have hscale : ∑ j ∈ S, ((((2 * j) % M : ℕ) : ZMod M)⁻¹) ^ 2 =
      ((2 : ZMod M)⁻¹) ^ 2 * ∑ j ∈ S, ((j : ZMod M)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hju : IsUnit (j : ZMod M) :=
      isUnit_of_not_dvd_prime_pow hp (Finset.mem_filter.mp hj).2
    have hcast : (((2 * j) % M : ℕ) : ZMod M) = (2 : ZMod M) * (j : ZMod M) := by
      have hmod : (2 * j) % M ≡ 2 * j [MOD M] := Nat.mod_modEq (2 * j) M
      rw [← ZMod.natCast_eq_natCast_iff] at hmod
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hmod
      exact hmod
    rw [hcast, zmod_inv_mul_eq h2u hju, mul_pow]
  set S2 := ∑ j ∈ S, ((j : ZMod M)⁻¹) ^ 2
  have h1 : S2 = ((2 : ZMod M)⁻¹) ^ 2 * S2 := hsum_eq.trans hscale
  have h4 : (4 : ZMod M) * S2 = S2 := by
    have h2inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2u
    calc (4 : ZMod M) * S2
        = (4 : ZMod M) * (((2 : ZMod M)⁻¹) ^ 2 * S2) := by rw [← h1]
      _ = ((2 : ZMod M) * (2 : ZMod M)⁻¹) ^ 2 * S2 := by ring
      _ = S2 := by rw [h2inv]; ring
  have h3zero : (3 : ZMod M) * S2 = 0 := by linear_combination h4
  exact h3u.mul_left_cancel (by rw [h3zero, mul_zero])

end OMA.P_oeis_a357506_R1_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a357506_R1_H2_R1.H3 := by
  intro p r hp h5 hr
  set M := p ^ r
  set m := p ^ (r - 1)
  set S := (Finset.Ioc 0 M).filter (fun j => ¬ p ∣ j)
  have hM3 : p ^ (3 * r) = M ^ 3 := by
    change p ^ (3 * r) = (p ^ r) ^ 3
    rw [← pow_mul, mul_comm]
  rw [← ZMod.natCast_eq_natCast_iff]
  set R := ZMod (p ^ (3 * r))
  have hpM : p ∣ M := dvd_pow_self p (by omega)
  have hM_cube : (M : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hM3]
  have h2nd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h2u : IsUnit (2 : R) := by
    simpa using OMA.P_oeis_a357506_R1_H2_R1_H3.isUnit_of_not_dvd_prime_pow (k := 3 * r) hp h2nd
  have hju : ∀ j ∈ S, IsUnit (j : R) := fun j hj =>
    OMA.P_oeis_a357506_R1_H2_R1_H3.isUnit_of_not_dvd_prime_pow (k := 3 * r) hp
      (Finset.mem_filter.mp hj).2
  have hPu : IsUnit (∏ j ∈ S, (j : R)) :=
    Finset.prod_induction _ (fun x : R => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one hju
  -- Lift S2 = 0 from ZMod M to M^2 * S2 = 0 in R
  set S1 : R := ∑ j ∈ S, (j : R)⁻¹
  set S2 : R := ∑ j ∈ S, ((j : R)⁻¹) ^ 2
  have hM2_S2 : (M : R) ^ 2 * S2 = 0 := by
    have hdiv : M ∣ p ^ (3 * r) := by rw [hM3]; exact dvd_pow_self M (by decide)
    let φ : R →+* ZMod M := ZMod.castHom hdiv (ZMod M)
    have hφ_S2 : φ S2 = 0 := by
      simp only [S2, map_sum, map_pow]
      have hcongr : ∑ j ∈ S, (φ (j : R)⁻¹) ^ 2 = ∑ j ∈ S, ((j : ZMod M)⁻¹) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        have hjuM : IsUnit (j : ZMod M) :=
          OMA.P_oeis_a357506_R1_H2_R1_H3.isUnit_of_not_dvd_prime_pow (k := r) hp
            (Finset.mem_filter.mp hj).2
        apply hjuM.mul_left_cancel
        have h1 : φ ((j : R) * (j : R)⁻¹) = 1 := by
          rw [ZMod.mul_inv_of_unit (j : R) (hju j hj), map_one]
        rw [map_mul, map_natCast] at h1
        rw [h1, ZMod.mul_inv_of_unit (j : ZMod M) hjuM]
      rw [hcongr]
      exact OMA.P_oeis_a357506_R1_H2_R1_H3.sum_inv_sq_eq_zero_zmod hp h5 hr
    have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hval : ((S2.val : ℕ) : ZMod M) = 0 := by
      have hcast : φ (S2.val : R) = ((S2.val : ℕ) : ZMod M) := map_natCast φ S2.val
      rw [← hcast, ZMod.natCast_zmod_val S2, hφ_S2]
    have hdvdM : M ∣ S2.val := (ZMod.natCast_eq_zero_iff S2.val M).mp hval
    have hdvdM3 : p ^ (3 * r) ∣ M ^ 2 * S2.val := by
      rcases hdvdM with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc M ^ 2 * S2.val = M ^ 2 * (M * t) := by rw [ht]
        _ = M ^ 3 * t := by ring
        _ = p ^ (3 * r) * t := by rw [hM3]
    have hzero : ((M ^ 2 * S2.val : ℕ) : R) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvdM3
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at hzero
    exact hzero
  -- Pairing j with M - j gives 2 * M * S1 = - M^2 * S2 = 0
  have h2M_S1 : 2 * (M : R) * S1 = 0 := by
    have hS1_pair : S1 = ∑ j ∈ S, ((M - j : ℕ) : R)⁻¹ := by
      refine Finset.sum_nbij (fun j => M - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
        have hlt : j < M := lt_of_le_of_ne hj.1.2 (fun h => hj.2 (h ▸ hpM))
        refine ⟨⟨by omega, by omega⟩, fun hd => hj.2 ?_⟩
        exact (Nat.dvd_sub_iff_right hlt.le hpM).mp hd
      · intro j1 hj1 j2 hj2 heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hj1 hj2
        dsimp at heq
        omega
      · intro y hy
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hy
        have hlt : y < M := lt_of_le_of_ne hy.1.2 (fun h => hy.2 (h ▸ hpM))
        refine ⟨M - y, ?_, by dsimp; omega⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, fun hd => hy.2 ?_⟩
        exact (Nat.dvd_sub_iff_right hlt.le hpM).mp hd
      · intro j hj
        have hle : j ≤ M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).2
        rw [Nat.sub_sub_self hle]
    have h2S1 : 2 * (M : R) * S1 =
        ∑ j ∈ S, (M : R) * ((j : R)⁻¹ + ((M - j : ℕ) : R)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hS1_pair]
      ring
    rw [h2S1]
    have hterm : ∀ j ∈ S,
        (M : R) * ((j : R)⁻¹ + ((M - j : ℕ) : R)⁻¹) = -((M : R) ^ 2 * ((j : R)⁻¹) ^ 2) := by
      intro j hj
      have hle : j ≤ M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).2
      have hlt : j < M := lt_of_le_of_ne hle (fun h => (Finset.mem_filter.mp hj).2 (h ▸ hpM))
      have hMj_nd : ¬ p ∣ (M - j) := fun hd =>
        (Finset.mem_filter.mp hj).2 ((Nat.dvd_sub_iff_right hlt.le hpM).mp hd)
      have hMju : IsUnit ((M - j : ℕ) : R) :=
        OMA.P_oeis_a357506_R1_H2_R1_H3.isUnit_of_not_dvd_prime_pow (k := 3 * r) hp hMj_nd
      have hcast : ((M - j : ℕ) : R) = (M : R) - (j : R) := Nat.cast_sub hle
      have hinv1 : (j : R) * (j : R)⁻¹ = 1 := ZMod.mul_inv_of_unit (j : R) (hju j hj)
      have hinv2 : ((M : R) - (j : R)) * ((M - j : ℕ) : R)⁻¹ = 1 := by
        rw [← hcast]
        exact ZMod.mul_inv_of_unit _ hMju
      have hM2_inv : (M : R) ^ 2 * ((M - j : ℕ) : R)⁻¹ = -((M : R) ^ 2 * (j : R)⁻¹) := by
        apply (hju j hj).mul_left_cancel
        apply (hcast ▸ hMju).mul_left_cancel
        linear_combination ((M : R) ^ 2 * (j : R)) * hinv2 +
          ((M : R) ^ 2 * ((M : R) - (j : R))) * hinv1 + hM_cube
      have hsum_inv : (j : R)⁻¹ + ((M - j : ℕ) : R)⁻¹ =
          (M : R) * (j : R)⁻¹ * ((M - j : ℕ) : R)⁻¹ := by
        apply (hju j hj).mul_left_cancel
        apply (hcast ▸ hMju).mul_left_cancel
        linear_combination ((M : R) - (j : R)) * hinv1 + (j : R) * hinv2 -
          (M : R) * ((j : R) * (j : R)⁻¹) * hinv2 - (M : R) * hinv1
      rw [hsum_inv]
      calc (M : R) * ((M : R) * (j : R)⁻¹ * ((M - j : ℕ) : R)⁻¹)
          = (j : R)⁻¹ * ((M : R) ^ 2 * ((M - j : ℕ) : R)⁻¹) := by ring
        _ = (j : R)⁻¹ * (-((M : R) ^ 2 * (j : R)⁻¹)) := by rw [hM2_inv]
        _ = -((M : R) ^ 2 * ((j : R)⁻¹) ^ 2) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, hM2_S2, neg_zero]
  have hM2_S1_sq : (M : R) ^ 2 * S1 ^ 2 = 0 := by
    have h4 : (2 : R) * (2 : R) * ((M : R) ^ 2 * S1 ^ 2) = 0 := by
      linear_combination (2 * (M : R) * S1) * h2M_S1
    exact (h2u.mul h2u).mul_left_cancel (by rw [h4, mul_zero])
  -- Expand 2 * ∏ j ∈ S, (1 + M * j⁻¹) = 2
  have hprod1 : ∏ j ∈ S, (1 + (M : R) * (j : R)⁻¹) = 1 := by
    have hexp := OMA.P_oeis_a357506_R1_H2_R1_H3.two_mul_prod_one_add_mul
      (M : R) hM_cube (fun j : ℕ => (j : R)⁻¹) S
    have h2eq : (2 : R) * ∏ j ∈ S, (1 + (M : R) * (j : R)⁻¹) = (2 : R) * 1 := by
      rw [hexp]
      linear_combination h2M_S1 + hM2_S1_sq - hM2_S2
    exact h2u.mul_left_cancel h2eq
  -- Deduce ∏ j ∈ S, (M + j) = ∏ j ∈ S, j in R
  have hprod_eq : ∏ j ∈ S, ((M + j : ℕ) : R) = ∏ j ∈ S, (j : R) := by
    calc ∏ j ∈ S, ((M + j : ℕ) : R)
        = ∏ j ∈ S, ((j : R) * (1 + (M : R) * (j : R)⁻¹)) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hinv : (j : R) * (j : R)⁻¹ = 1 := ZMod.mul_inv_of_unit (j : R) (hju j hj)
            push_cast
            linear_combination -(M : R) * hinv
      _ = (∏ j ∈ S, (j : R)) * (∏ j ∈ S, (1 + (M : R) * (j : R)⁻¹)) := Finset.prod_mul_distrib
      _ = ∏ j ∈ S, (j : R) := by rw [hprod1, mul_one]
  -- Finish by casting the exact ℕ identity and cancelling ∏ j ∈ S, j
  have hnat := OMA.P_oeis_a357506_R1_H2_R1_H3.choose_mul_prod_eq hp hr
  have hcast : (((2 * M).choose M : ℕ) : R) * (∏ j ∈ S, (j : R)) =
      (((2 * m).choose m : ℕ) : R) * (∏ j ∈ S, ((M + j : ℕ) : R)) := by
    have h : (((2 * M).choose M * ∏ j ∈ S, j : ℕ) : R) =
        (((2 * m).choose m * ∏ j ∈ S, (M + j) : ℕ) : R) := congrArg Nat.cast hnat
    rwa [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_prod] at h
  rw [hprod_eq] at hcast
  exact hPu.mul_right_cancel hcast
