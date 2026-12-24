import OMAReductions.R_mo_332255_R1_H2_R1

private def Good (p : ℕ) : Prop :=
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ m ^ 2 < p ∧ q * m ^ 2 ≡ 1 [MOD p]

private def noDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivOdd n (d + 2) k

private lemma noDivOdd_sound {n d k : ℕ}
    (hodd : d % 2 = 1)
    (hcov : n < (d + 2 * k) * (d + 2 * k))
    (h : noDivOdd n d k = true) :
    ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ n → ¬ m ∣ n := by
  induction k generalizing d with
  | zero =>
    intro m hm _ hsq _
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hcov
    omega
  | succ k ih =>
    unfold noDivOdd at h
    by_cases hgt : d * d > n
    · intro m hm _ hsq _
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d == 0
      · simp [hdvd] at h
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
        intro m hm hm_odd hsq hmdvd
        by_cases heq : m = d
        · subst heq
          have : n % m = 0 := Nat.mod_eq_zero_of_dvd hmdvd
          simp [this] at hdvd
        · have hm2 : d + 2 ≤ m := by omega
          have hcov' : n < (d + 2 + 2 * k) * (d + 2 + 2 * k) := by
            have : d + 2 + 2 * k = d + 2 * (k + 1) := by omega
            rwa [this]
          exact ih (by omega) hcov' h m hm2 hm_odd hsq hmdvd

private def isPrimeB (n : ℕ) : Bool :=
  (2 ≤ n) && ((n == 2) || ((n % 2 != 0) && noDivOdd n 3 32))

private lemma isPrimeB_sound {n : ℕ} (hn : n < 4489) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨hge2, heq2 | ⟨hodd, hnd⟩⟩ := h
  · subst heq2; norm_num
  · by_contra hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      intro h2
      rw [h2] at hmdvd
      exact hodd (Nat.mod_eq_zero_of_dvd hmdvd)
    have hm_odd : n.minFac % 2 = 1 := by
      rcases hmp.eq_two_or_odd with h2 | ho
      · exact absurd h2 hm_ne2
      · exact ho
    have hm_ge3 : 3 ≤ n.minFac := by have := hmp.two_le; omega
    have hmsq' : n.minFac * n.minFac ≤ n := by simpa [pow_two] using hmsq
    exact noDivOdd_sound (by omega : 3 % 2 = 1) (by omega) hnd n.minFac hm_ge3 hm_odd hmsq' hmdvd

private def coprimeSmall (n : ℕ) : Bool :=
  (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) &&
  (n % 7 != 0) && (n % 11 != 0) && (n % 13 != 0)

private lemma coprimeSmall_of_prime {p : ℕ} (hp : p.Prime) (hgt : 15000 < p) :
    coprimeSmall p = true := by
  unfold coprimeSmall
  have hd (d : ℕ) (hd_lt : d < p) (hd_gt : 1 < d) : p % d ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0)
    omega
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨hd 2 (by omega) (by omega), hd 3 (by omega) (by omega)⟩,
    hd 5 (by omega) (by omega)⟩, hd 7 (by omega) (by omega)⟩,
    hd 11 (by omega) (by omega)⟩, hd 13 (by omega) (by omega)⟩

private def checkEntry (p q m : ℕ) : Bool :=
  if q == 0 then
    (1 < m) && (m < p) && (p % m == 0)
  else
    (q < 4489) && (q < p) && (m * m < p) && ((q * (m * m)) % p == 1) && isPrimeB q

private lemma checkEntry_sound (p q m : ℕ) (hp : p.Prime)
    (h : checkEntry p q m = true) : Good p := by
  unfold checkEntry at h
  by_cases hq : q == 0
  · simp only [hq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hm1, hmp⟩, hmod⟩ := h
    have := hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hqlt, hqp⟩, hmsq⟩, hmod⟩, hqpr⟩ := h
    refine ⟨q, m, isPrimeB_sound hqlt hqpr, hqp, ?_, ?_⟩
    · simpa [pow_two] using hmsq
    · rw [Nat.ModEq, pow_two, Nat.mod_eq_of_lt hp.one_lt]
      exact hmod

private def checkCover (p : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | k + 1, cs =>
    if coprimeSmall p then
      match cs with
      | (p', q, m) :: rest =>
        (p' == p) && checkEntry p q m && checkCover (p + 1) k rest
      | [] => false
    else
      checkCover (p + 1) k cs

private lemma checkCover_sound (p k : ℕ) (cs : List (ℕ × ℕ × ℕ))
    (h : checkCover p k cs = true)
    (n : ℕ) (hn_prime : n.Prime) (hlo : p ≤ n) (hhi : n < p + k)
    (hcop : coprimeSmall n = true) : Good n := by
  induction k generalizing p cs with
  | zero => omega
  | succ k ih =>
    unfold checkCover at h
    by_cases hc : coprimeSmall p = true
    · simp only [hc, ↓reduceIte] at h
      cases cs with
      | nil => simp at h
      | cons hd rest =>
        rcases hd with ⟨p', q, m⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨_, hce⟩, hrest⟩ := h
        by_cases heq : n = p
        · subst heq
          exact checkEntry_sound n q m hn_prime hce
        · exact ih (p + 1) rest hrest (by omega) (by omega)
    · simp only [hc, ↓reduceIte] at h
      by_cases heq : n = p
      · subst heq; exact absurd hcop hc
      · exact ih (p + 1) cs h (by omega) (by omega)

private def cert_0 : List (ℕ × ℕ × ℕ) :=
  [(15007, 0, 43), (15011, 0, 17), (15013, 367, 47), (15017, 421, 106), (15019, 0, 23), (15023, 0, 83), (15031, 409, 122), (15047, 0, 41), (15049, 0, 101), (15053, 2351, 77), (15061, 1423, 64), (15073, 149, 56), (15077, 2801, 121), (15079, 0, 17), (15083, 157, 74), (15089, 0, 79), (15091, 131, 24), (15097, 0, 31)]

private lemma chunk_0 {n : ℕ} (hn : n.Prime) (hlo : 15001 ≤ n) (hhi : n ≤ 15100)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15001 100 cert_0 (by decide) n hn hlo (by omega) hcop

private def cert_1 : List (ℕ × ℕ × ℕ) :=
  [(15101, 239, 49), (15107, 1553, 50), (15109, 0, 29), (15121, 2083, 14), (15131, 269, 15), (15133, 0, 37), (15137, 2, 87), (15139, 313, 113), (15143, 0, 19), (15149, 631, 55), (15151, 0, 109), (15157, 0, 23), (15161, 421, 55), (15163, 0, 59), (15167, 0, 29), (15173, 79, 110), (15179, 0, 43), (15181, 0, 17), (15187, 1109, 56), (15193, 23, 68), (15199, 193, 122)]

private lemma chunk_1 {n : ℕ} (hn : n.Prime) (hlo : 15101 ≤ n) (hhi : n ≤ 15200)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15101 100 cert_1 (by decide) n hn hlo (by omega) hcop

private def cert_2 : List (ℕ × ℕ × ℕ) :=
  [(15203, 0, 23), (15209, 0, 67), (15217, 1291, 115), (15221, 0, 31), (15227, 47, 18), (15229, 0, 97), (15233, 269, 104), (15241, 1667, 8), (15247, 0, 79), (15251, 0, 101), (15259, 641, 69), (15263, 109, 71), (15269, 109, 41), (15271, 1087, 24), (15277, 107, 91), (15283, 0, 17), (15287, 67, 37), (15289, 151, 122), (15293, 0, 41), (15299, 17, 30)]

private lemma chunk_2 {n : ℕ} (hn : n.Prime) (hlo : 15201 ≤ n) (hhi : n ≤ 15300)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15201 100 cert_2 (by decide) n hn hlo (by omega) hcop

private def cert_3 : List (ℕ × ℕ × ℕ) :=
  [(15307, 349, 50), (15311, 0, 61), (15313, 1031, 114), (15317, 0, 17), (15319, 263, 72), (15329, 757, 9), (15331, 293, 44), (15341, 0, 23), (15343, 0, 67), (15347, 0, 103), (15349, 379, 9), (15359, 601, 123), (15361, 3229, 34), (15371, 0, 19), (15373, 503, 122), (15377, 61, 55), (15383, 29, 103), (15391, 2969, 89), (15397, 0, 89)]

private lemma chunk_3 {n : ℕ} (hn : n.Prime) (hlo : 15301 ≤ n) (hhi : n ≤ 15400)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15301 100 cert_3 (by decide) n hn hlo (by omega) hcop

private def cert_4 : List (ℕ × ℕ × ℕ) :=
  [(15401, 5, 111), (15403, 0, 73), (15409, 0, 19), (15413, 37, 54), (15419, 0, 17), (15427, 1061, 70), (15437, 0, 43), (15439, 601, 34), (15443, 2137, 98), (15451, 109, 122), (15461, 107, 17), (15467, 1163, 83), (15469, 0, 31), (15473, 13, 69), (15479, 0, 23), (15481, 0, 113), (15487, 0, 17), (15493, 283, 79), (15497, 379, 123)]

private lemma chunk_4 {n : ℕ} (hn : n.Prime) (hlo : 15401 ≤ n) (hhi : n ≤ 15500)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15401 100 cert_4 (by decide) n hn hlo (by omega) hcop

private def cert_5 : List (ℕ × ℕ × ℕ) :=
  [(15503, 0, 37), (15511, 151, 43), (15517, 0, 59), (15523, 0, 19), (15527, 617, 79), (15529, 0, 53), (15539, 0, 41), (15541, 89, 98), (15551, 3, 72), (15553, 0, 103), (15557, 0, 47), (15559, 431, 19), (15563, 0, 79), (15569, 293, 120), (15571, 0, 23), (15577, 0, 37), (15581, 277, 15), (15583, 1453, 105), (15593, 0, 31), (15599, 0, 19)]

private lemma chunk_5 {n : ℕ} (hn : n.Prime) (hlo : 15501 ≤ n) (hhi : n ≤ 15600)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15501 100 cert_5 (by decide) n hn hlo (by omega) hcop

private def cert_6 : List (ℕ × ℕ × ℕ) :=
  [(15601, 113, 47), (15607, 139, 80), (15611, 0, 67), (15619, 251, 37), (15623, 0, 17), (15629, 31, 55), (15637, 0, 19), (15641, 61, 100), (15643, 317, 115), (15647, 853, 95), (15649, 97, 22), (15661, 59, 95), (15667, 283, 69), (15671, 241, 51), (15677, 0, 61), (15679, 5, 56), (15683, 29, 52), (15689, 0, 29)]

private lemma chunk_6 {n : ℕ} (hn : n.Prime) (hlo : 15601 ≤ n) (hhi : n ≤ 15700)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15601 100 cert_6 (by decide) n hn hlo (by omega) hcop

private def cert_7 : List (ℕ × ℕ × ℕ) :=
  [(15703, 0, 41), (15707, 0, 113), (15709, 0, 23), (15713, 0, 19), (15721, 0, 79), (15727, 983, 4), (15731, 709, 124), (15733, 239, 48), (15737, 617, 67), (15739, 1867, 28), (15749, 127, 125), (15751, 0, 19), (15761, 1619, 65), (15767, 181, 28), (15773, 1187, 28), (15779, 0, 31), (15781, 0, 43), (15787, 2447, 73), (15791, 569, 56), (15793, 0, 17), (15797, 227, 76)]

private lemma chunk_7 {n : ℕ} (hn : n.Prime) (hlo : 15701 ≤ n) (hhi : n ≤ 15800)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15701 100 cert_7 (by decide) n hn hlo (by omega) hcop

private def cert_8 : List (ℕ × ℕ × ℕ) :=
  [(15803, 37, 62), (15809, 673, 78), (15811, 0, 97), (15817, 1117, 47), (15823, 17, 110), (15833, 0, 71), (15839, 0, 47), (15853, 0, 83), (15857, 0, 101), (15859, 1499, 123), (15863, 0, 29), (15871, 0, 59), (15877, 2293, 96), (15881, 193, 24), (15887, 107, 113), (15889, 19, 112), (15893, 0, 23)]

private lemma chunk_8 {n : ℕ} (hn : n.Prime) (hlo : 15801 ≤ n) (hhi : n ≤ 15900)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15801 100 cert_8 (by decide) n hn hlo (by omega) hcop

private def cert_9 : List (ℕ × ℕ × ℕ) :=
  [(15901, 521, 87), (15907, 1321, 17), (15913, 3, 103), (15919, 347, 72), (15923, 311, 16), (15929, 0, 17), (15931, 0, 89), (15937, 1277, 125), (15941, 0, 19), (15943, 0, 107), (15947, 0, 37), (15949, 0, 41), (15959, 769, 42), (15971, 1279, 110), (15973, 1451, 121), (15979, 0, 19), (15989, 0, 59), (15991, 617, 56), (15997, 0, 17)]

private lemma chunk_9 {n : ℕ} (hn : n.Prime) (hlo : 15901 ≤ n) (hhi : n ≤ 16000)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 15901 100 cert_9 (by decide) n hn hlo (by omega) hcop

private def cert_10 : List (ℕ × ℕ × ℕ) :=
  [(16001, 383, 125), (16007, 97, 89), (16013, 0, 67), (16019, 0, 83), (16021, 0, 37), (16031, 0, 17), (16033, 3527, 86), (16039, 0, 43), (16043, 0, 61), (16057, 281, 20), (16061, 137, 112), (16063, 191, 29), (16067, 1571, 15), (16069, 3571, 3), (16073, 307, 85), (16087, 373, 66), (16091, 191, 74), (16097, 1213, 51), (16099, 0, 17)]

private lemma chunk_10 {n : ℕ} (hn : n.Prime) (hlo : 16001 ≤ n) (hhi : n ≤ 16100)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 16001 100 cert_10 (by decide) n hn hlo (by omega) hcop

private def cert_11 : List (ℕ × ℕ × ℕ) :=
  [(16103, 1283, 88), (16109, 0, 89), (16111, 617, 63), (16117, 0, 71), (16123, 0, 23), (16127, 7, 48), (16129, 0, 127), (16139, 151, 67), (16141, 137, 36), (16147, 0, 67), (16151, 0, 31), (16153, 0, 29), (16157, 0, 107), (16169, 0, 19), (16171, 0, 103), (16183, 29, 125), (16187, 457, 101), (16189, 3109, 27), (16193, 643, 82), (16199, 0, 97)]

private lemma chunk_11 {n : ℕ} (hn : n.Prime) (hlo : 16101 ≤ n) (hhi : n ≤ 16200)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 16101 100 cert_11 (by decide) n hn hlo (by omega) hcop

private def cert_12 : List (ℕ × ℕ × ℕ) :=
  [(16201, 0, 17), (16207, 0, 19), (16213, 0, 31), (16217, 491, 34), (16223, 683, 48), (16229, 839, 36), (16231, 53, 35), (16241, 0, 109), (16243, 0, 37), (16249, 373, 72), (16253, 263, 91), (16259, 0, 71), (16267, 83, 14), (16271, 0, 53), (16273, 67, 101), (16277, 0, 41), (16279, 0, 73), (16283, 0, 19), (16297, 0, 43)]

private lemma chunk_12 {n : ℕ} (hn : n.Prime) (hlo : 16201 ≤ n) (hhi : n ≤ 16300)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 16201 100 cert_12 (by decide) n hn hlo (by omega) hcop

private def cert_13 : List (ℕ × ℕ × ℕ) :=
  [(16301, 617, 119), (16307, 0, 23), (16309, 0, 47), (16319, 593, 113), (16321, 0, 19), (16327, 0, 29), (16333, 409, 110), (16337, 0, 17), (16339, 349, 53), (16343, 0, 59), (16349, 11, 102), (16351, 0, 83), (16361, 197, 70), (16363, 1289, 58), (16369, 3691, 99), (16381, 271, 114), (16391, 0, 37), (16397, 0, 19), (16399, 0, 23)]

private lemma chunk_13 {n : ℕ} (hn : n.Prime) (hlo : 16301 ≤ n) (hhi : n ≤ 16400)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 16301 100 cert_13 (by decide) n hn hlo (by omega) hcop

private def cert_14 : List (ℕ × ℕ × ℕ) :=
  [(16403, 0, 47), (16409, 0, 61), (16411, 173, 114), (16417, 859, 57), (16421, 3079, 4), (16427, 3, 74)]

private lemma chunk_14 {n : ℕ} (hn : n.Prime) (hlo : 16401 ≤ n) (hhi : n ≤ 16427)
    (hcop : coprimeSmall n = true) : Good n :=
  checkCover_sound 16401 27 cert_14 (by decide) n hn hlo (by omega) hcop

theorem OMA.solution : OMA.R_mo_332255_R1_H2_R1.H1 := by
  intro p hp hlow hhigh
  have hcop := coprimeSmall_of_prime hp hlow
  by_cases h0 : p ≤ 15100
  · exact chunk_0 hp (by omega) h0 hcop
  by_cases h1 : p ≤ 15200
  · exact chunk_1 hp (by omega) h1 hcop
  by_cases h2 : p ≤ 15300
  · exact chunk_2 hp (by omega) h2 hcop
  by_cases h3 : p ≤ 15400
  · exact chunk_3 hp (by omega) h3 hcop
  by_cases h4 : p ≤ 15500
  · exact chunk_4 hp (by omega) h4 hcop
  by_cases h5 : p ≤ 15600
  · exact chunk_5 hp (by omega) h5 hcop
  by_cases h6 : p ≤ 15700
  · exact chunk_6 hp (by omega) h6 hcop
  by_cases h7 : p ≤ 15800
  · exact chunk_7 hp (by omega) h7 hcop
  by_cases h8 : p ≤ 15900
  · exact chunk_8 hp (by omega) h8 hcop
  by_cases h9 : p ≤ 16000
  · exact chunk_9 hp (by omega) h9 hcop
  by_cases h10 : p ≤ 16100
  · exact chunk_10 hp (by omega) h10 hcop
  by_cases h11 : p ≤ 16200
  · exact chunk_11 hp (by omega) h11 hcop
  by_cases h12 : p ≤ 16300
  · exact chunk_12 hp (by omega) h12 hcop
  by_cases h13 : p ≤ 16400
  · exact chunk_13 hp (by omega) h13 hcop
  exact chunk_14 hp (by omega) hhigh hcop
