import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Label-24 placement reduction for the fourth-corner case q 41 = 56 of the antipodal 8x8 Delacorte subcase (q 59 = 0, q 29 = 63, q 47 = 7, q 41 = 56, target 550468). A coupled divisor-chain LP dual certificate with sliding-window 1D dynamic programming and exact 2D pair bounds eliminates all 58 placements with q 23 not in {57, 48} with integer margin 389, leaving H1 (q 23 = 57) and H2 (q 23 = 48). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

private def X (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
private def Y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
private def R (s : Fin 64) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def xIdx (s : Fin 64) : Fin 8 := ⟨s.val / 8, by omega⟩
private def yIdx (s : Fin 64) : Fin 8 := ⟨s.val % 8, by omega⟩

private lemma xIdx_coord (s : Fin 64) : 2 * ((xIdx s).val : ℤ) - 7 = X s := rfl
private lemma yIdx_coord (s : Fin 64) : 2 * ((yIdx s).val : ℤ) - 7 = Y s := rfl

private def f8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) (xi : Fin 8) : ℤ := match xi.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

private def f64 (r0 r1 r2 r3 r4 r5 r6 r7 : Fin 8 → ℤ) (s : Fin 64) : ℤ :=
  match s.val / 8 with
  | 0 => r0 (yIdx s) | 1 => r1 (yIdx s) | 2 => r2 (yIdx s) | 3 => r3 (yIdx s)
  | 4 => r4 (yIdx s) | 5 => r5 (yIdx s) | 6 => r6 (yIdx s) | _ => r7 (yIdx s)

private def W (k : Fin 64) : ℤ := match k.val with
  | 0 => 64 | 1 => 96 | 2 => 106 | 3 => 128 | 4 => 112 | 5 => 158 | 6 => 118 | 7 => 160 | 8 => 148 | 9 => 168 | 10 => 114 | 11 => 210 | 12 => 112 | 13 => 174 | 14 => 186 | 15 => 192 | 16 => 112 | 17 => 218 | 18 => 118 | 19 => 224 | 20 => 196 | 21 => 166 | 22 => 108 | 23 => 258 | 24 => 152 | 25 => 168 | 26 => 184 | 27 => 230 | 28 => 120 | 29 => 278 | 30 => 124 | 31 => 224 | 32 => 156 | 33 => 144 | 34 => 166 | 35 => 270 | 36 => 64 | 37 => 150 | 38 => 154 | 39 => 256 | 40 => 64 | 41 => 272 | 42 => 64 | 43 => 198 | 44 => 228 | 45 => 140 | 46 => 64 | 47 => 290 | 48 => 118 | 49 => 208 | 50 => 154 | 51 => 200 | 52 => 64 | 53 => 254 | 54 => 162 | 55 => 262 | 56 => 160 | 57 => 152 | 58 => 64 | 59 => 354 | 60 => 64 | 61 => 156 | 62 => 238
  | _ => 224

private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | 25 => 20 | 26 => 12 | 27 => 18 | 28 => 12 | 29 => 28 | 30 => 8 | 31 => 30 | 32 => 16
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 32, (d.totient : ℤ) = phiFast d := by
  decide +kernel

private lemma card_labels_eq : ∀ d ∈ Icc 1 32,
    ((univ.filter (fun i : Fin 64 => d ∣ i.val + 1)).card : ℤ) = (64 / d : ℕ) := by
  decide +kernel

private lemma W_eq (i : Fin 64) :
    (∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  have hrew : (∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) =
    ∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then phiFast d * ((64 / d : ℕ) : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs
    · rw [phiFast_eq d hd, card_labels_eq d hd]
    · rfl
  rw [hrew]
  revert i
  decide +kernel

private lemma X_odd (s : Fin 64) : X s % 2 = 1 := by unfold X; omega
private lemma Y_odd (s : Fin 64) : Y s % 2 = 1 := by unfold Y; omega

private lemma sum_odd_mod_two (f : Fin 64 → ℤ) (hf : ∀ i, f i % 2 = 1) (S : Finset (Fin 64)) :
    (∑ i ∈ S, f i) % 2 = (S.card : ℤ) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a
    push_cast
    omega

private lemma sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  have h : 1 ≤ z ∨ z ≤ -1 := by omega
  rcases h with h | h <;> nlinarith

private def Sx (q : Equiv.Perm (Fin 64)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), X (q i)

private def Sy (q : Equiv.Perm (Fin 64)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), Y (q i)

private lemma d3_bound (q : Equiv.Perm (Fin 64)) :
    4 ≤ 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) := by
  have hcard : (univ.filter (fun j : Fin 64 => 3 ∣ j.val + 1)).card = 21 := by decide +kernel
  have hx := sum_odd_mod_two (fun i => X (q i)) (fun i => X_odd (q i)) (univ.filter (fun j : Fin 64 => 3 ∣ j.val + 1))
  have hy := sum_odd_mod_two (fun i => Y (q i)) (fun i => Y_odd (q i)) (univ.filter (fun j : Fin 64 => 3 ∣ j.val + 1))
  rw [hcard] at hx hy
  have hx2 := sq_ge_one_of_ne_zero (by omega : ∑ i ∈ univ.filter (fun j : Fin 64 => 3 ∣ j.val + 1), X (q i) ≠ 0)
  have hy2 := sq_ge_one_of_ne_zero (by omega : ∑ i ∈ univ.filter (fun j : Fin 64 => 3 ∣ j.val + 1), Y (q i) ≠ 0)
  unfold Sx Sy
  linarith

private structure ChainStep where
  lbl : Fin 64
  fd : ℤ
  wPen : ℤ
  M : Fin 8 → ℤ

private def chainVal (coord : Fin 64 → Fin 8) : List ChainStep → ℤ → ℤ
  | [], _ => 0
  | st :: rest, s =>
    let xi := coord st.lbl
    let s' := s + st.fd + (2 * (xi.val : ℤ) - 7)
    st.M xi - st.wPen * s' ^ 2 + chainVal coord rest s'

private def max8v (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ :=
  max (max (max a0 a1) (max a2 a3)) (max (max a4 a5) (max a6 a7))

private lemma le_max8v_0 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a0 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_1 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a1 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_2 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a2 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_3 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a3 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_4 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a4 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_5 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a5 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_6 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a6 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega
private lemma le_max8v_7 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : a7 ≤ max8v a0 a1 a2 a3 a4 a5 a6 a7 := by unfold max8v; omega

private def stepCell (M : Fin 8 → ℤ) (wPen : ℤ) (base : ℤ) (l : List ℤ) : ℤ :=
  match l with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: _ =>
    max8v
      (M 0 - wPen * base ^ 2 + x0)
      (M 1 - wPen * (base + 2) ^ 2 + x1)
      (M 2 - wPen * (base + 4) ^ 2 + x2)
      (M 3 - wPen * (base + 6) ^ 2 + x3)
      (M 4 - wPen * (base + 8) ^ 2 + x4)
      (M 5 - wPen * (base + 10) ^ 2 + x5)
      (M 6 - wPen * (base + 12) ^ 2 + x6)
      (M 7 - wPen * (base + 14) ^ 2 + x7)
  | _ => 0

private def stepList (M : Fin 8 → ℤ) (wPen : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, base, l =>
    stepCell M wPen base l :: stepList M wPen n (base + 2) l.tail

private def dpList : List ChainStep → ℤ → ℕ → List ℤ
  | [], _, len => List.replicate len 0
  | st :: rest, lo, len =>
    let lo' := lo + st.fd - 7
    let nxt := dpList rest lo' (len + 7)
    stepList st.M st.wPen len lo' nxt

private lemma stepList_length (M : Fin 8 → ℤ) (wPen : ℤ) :
    ∀ (n : ℕ) (base : ℤ) (l : List ℤ), (stepList M wPen n base l).length = n
  | 0, _, _ => rfl
  | n + 1, base, l => by simp [stepList, stepList_length M wPen n]

private lemma dpList_length : ∀ (steps : List ChainStep) (lo : ℤ) (len : ℕ),
    (dpList steps lo len).length = len
  | [], _, len => List.length_replicate
  | st :: rest, lo, len => by simp [dpList, stepList_length]

private lemma stepCell_ge (M : Fin 8 → ℤ) (wPen : ℤ) (base : ℤ) (l : List ℤ) (xi : Fin 8)
    (hl : 7 < l.length) :
    M xi - wPen * (base + 2 * (xi.val : ℤ)) ^ 2 + l.getD xi.val 0 ≤ stepCell M wPen base l := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · unfold stepCell
    fin_cases xi
    · simpa using le_max8v_0 _ _ _ _ _ _ _ _
    · simpa using le_max8v_1 _ _ _ _ _ _ _ _
    · simpa using le_max8v_2 _ _ _ _ _ _ _ _
    · simpa using le_max8v_3 _ _ _ _ _ _ _ _
    · simpa using le_max8v_4 _ _ _ _ _ _ _ _
    · simpa using le_max8v_5 _ _ _ _ _ _ _ _
    · simpa using le_max8v_6 _ _ _ _ _ _ _ _
    · simpa using le_max8v_7 _ _ _ _ _ _ _ _

private lemma stepList_getD_ge (M : Fin 8 → ℤ) (wPen : ℤ) :
    ∀ (n k : ℕ) (base : ℤ) (l : List ℤ) (xi : Fin 8),
      k < n → k + 7 < l.length →
      M xi - wPen * (base + 2 * (k : ℤ) + 2 * (xi.val : ℤ)) ^ 2 + l.getD (k + xi.val) 0 ≤
        (stepList M wPen n base l).getD k 0
  | 0, _, _, _, _, hk, _ => by omega
  | n + 1, 0, base, l, xi, _, hl => by
    simp only [stepList, List.getD_cons_zero, Nat.cast_zero, mul_zero, add_zero, zero_add]
    exact stepCell_ge M wPen base l xi (by omega)
  | n + 1, k + 1, base, l, xi, hk, hl => by
    rcases l with _ | ⟨hd, tl⟩
    · simp at hl
    · simp only [stepList, List.tail_cons, List.getD_cons_succ]
      have hidx : k + 1 + xi.val = (k + xi.val) + 1 := by omega
      rw [hidx, List.getD_cons_succ]
      have heq : base + 2 * ((k + 1 : ℕ) : ℤ) + 2 * (xi.val : ℤ) =
          base + 2 + 2 * (k : ℤ) + 2 * (xi.val : ℤ) := by push_cast; ring
      rw [heq]
      exact stepList_getD_ge M wPen n k (base + 2) tl xi (by omega) (by simp at hl; omega)

private lemma chainVal_le_dpList (coord : Fin 64 → Fin 8) :
    ∀ (steps : List ChainStep) (lo : ℤ) (len k : ℕ), k < len →
      chainVal coord steps (lo + 2 * (k : ℤ)) ≤ (dpList steps lo len).getD k 0
  | [], lo, len, k, hk => by
    simp only [chainVal, dpList, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      if_pos hk, Option.getD_some, le_refl]
  | st :: rest, lo, len, k, hk => by
    simp only [chainVal, dpList]
    set xi := coord st.lbl
    set lo' := lo + st.fd - 7
    have hk' : k + xi.val < len + 7 := by have := xi.isLt; omega
    have ih := chainVal_le_dpList coord rest lo' (len + 7) (k + xi.val) hk'
    have hs' : lo + 2 * (k : ℤ) + st.fd + (2 * (xi.val : ℤ) - 7) =
        lo' + 2 * ((k + xi.val : ℕ) : ℤ) := by
      dsimp only [lo']; push_cast; ring
    have hs'' : lo' + 2 * (k : ℤ) + 2 * (xi.val : ℤ) =
        lo' + 2 * ((k + xi.val : ℕ) : ℤ) := by
      push_cast; ring
    have hlen : k + 7 < (dpList rest lo' (len + 7)).length := by
      rw [dpList_length]; omega
    have hstep := stepList_getD_ge st.M st.wPen len k lo' (dpList rest lo' (len + 7)) xi hk hlen
    rw [hs']
    rw [hs''] at hstep
    linarith only [ih, hstep]

private lemma chainVal_zero_le_dpList (coord : Fin 64 → Fin 8) (steps : List ChainStep) (B : ℤ)
    (hB : (dpList steps 0 1).getD 0 0 ≤ B) :
    chainVal coord steps 0 ≤ B := by
  have h := chainVal_le_dpList coord steps 0 1 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact h.trans hB

private lemma sum_fin64 (f : Fin 64 → ℤ) :
    (∑ i : Fin 64, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 := by
  rw [Fin.sum_univ_def]
  have hr : List.finRange 64 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by decide +kernel
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma sum_Icc32_phi (q : Equiv.Perm (Fin 64)) :
    (∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)) = 1 * (Sx q 1 ^ 2 + Sy q 1 ^ 2) + 1 * (Sx q 2 ^ 2 + Sy q 2 ^ 2) + 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) + 2 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 26 ^ 2 + Sy q 26 ^ 2) + 18 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 16 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) := by
  have hu : Icc 1 32 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} := by decide +kernel
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [phiFast]
  abel

private def obj (q : Equiv.Perm (Fin 64)) : ℤ :=
  (∑ i : Fin 64, W i * R (q i)) - ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)

private lemma obj_eq_target (q : Equiv.Perm (Fin 64)) :
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1)
      then (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) *
      ((2 * (((q i).val / 8 : ℕ) : ℤ) - 7) ^ 2 + (2 * (((q i).val % 8 : ℕ) : ℤ) - 7) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val / 8 : ℕ) : ℤ) - 7)) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val % 8 : ℕ) : ℤ) - 7)) ^ 2)) =
    obj q := by
  unfold obj Sx Sy R X Y
  have h1 : (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1)
      then (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) *
      ((2 * (((q i).val / 8 : ℕ) : ℤ) - 7) ^ 2 + (2 * (((q i).val % 8 : ℕ) : ℤ) - 7) ^ 2)) =
      ∑ i : Fin 64, W i * ((2 * (((q i).val / 8 : ℕ) : ℤ) - 7) ^ 2 + (2 * (((q i).val % 8 : ℕ) : ℤ) - 7) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using W_eq i
  have h2 : (∑ d ∈ Icc 1 32, (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val / 8 : ℕ) : ℤ) - 7)) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val % 8 : ℕ) : ℤ) - 7)) ^ 2)) =
      ∑ d ∈ Icc 1 32, phiFast d *
      ((∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val / 8 : ℕ) : ℤ) - 7)) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), (2 * (((q i).val % 8 : ℕ) : ℤ) - 7)) ^ 2) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [phiFast_eq d hd]
  rw [h1, h2]

private lemma labels_6 : univ.filter (fun j : Fin 64 => 6 ∣ j.val + 1) = {5, 11, 17, 23, 29, 35, 41, 47, 53, 59} := by decide +kernel
private lemma Sx_6 (q : Equiv.Perm (Fin 64)) : Sx q 6 = X (q 5) + X (q 11) + X (q 17) + X (q 23) + X (q 29) + X (q 35) + X (q 41) + X (q 47) + X (q 53) + X (q 59) := by
  unfold Sx; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_6 (q : Equiv.Perm (Fin 64)) : Sy q 6 = Y (q 5) + Y (q 11) + Y (q 17) + Y (q 23) + Y (q 29) + Y (q 35) + Y (q 41) + Y (q 47) + Y (q 53) + Y (q 59) := by
  unfold Sy; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_7 : univ.filter (fun j : Fin 64 => 7 ∣ j.val + 1) = {6, 13, 20, 27, 34, 41, 48, 55, 62} := by decide +kernel
private lemma Sx_7 (q : Equiv.Perm (Fin 64)) : Sx q 7 = X (q 6) + X (q 13) + X (q 20) + X (q 27) + X (q 34) + X (q 41) + X (q 48) + X (q 55) + X (q 62) := by
  unfold Sx; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_7 (q : Equiv.Perm (Fin 64)) : Sy q 7 = Y (q 6) + Y (q 13) + Y (q 20) + Y (q 27) + Y (q 34) + Y (q 41) + Y (q 48) + Y (q 55) + Y (q 62) := by
  unfold Sy; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_8 : univ.filter (fun j : Fin 64 => 8 ∣ j.val + 1) = {7, 15, 23, 31, 39, 47, 55, 63} := by decide +kernel
private lemma Sx_8 (q : Equiv.Perm (Fin 64)) : Sx q 8 = X (q 7) + X (q 15) + X (q 23) + X (q 31) + X (q 39) + X (q 47) + X (q 55) + X (q 63) := by
  unfold Sx; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_8 (q : Equiv.Perm (Fin 64)) : Sy q 8 = Y (q 7) + Y (q 15) + Y (q 23) + Y (q 31) + Y (q 39) + Y (q 47) + Y (q 55) + Y (q 63) := by
  unfold Sy; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_9 : univ.filter (fun j : Fin 64 => 9 ∣ j.val + 1) = {8, 17, 26, 35, 44, 53, 62} := by decide +kernel
private lemma Sx_9 (q : Equiv.Perm (Fin 64)) : Sx q 9 = X (q 8) + X (q 17) + X (q 26) + X (q 35) + X (q 44) + X (q 53) + X (q 62) := by
  unfold Sx; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_9 (q : Equiv.Perm (Fin 64)) : Sy q 9 = Y (q 8) + Y (q 17) + Y (q 26) + Y (q 35) + Y (q 44) + Y (q 53) + Y (q 62) := by
  unfold Sy; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_10 : univ.filter (fun j : Fin 64 => 10 ∣ j.val + 1) = {9, 19, 29, 39, 49, 59} := by decide +kernel
private lemma Sx_10 (q : Equiv.Perm (Fin 64)) : Sx q 10 = X (q 9) + X (q 19) + X (q 29) + X (q 39) + X (q 49) + X (q 59) := by
  unfold Sx; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_10 (q : Equiv.Perm (Fin 64)) : Sy q 10 = Y (q 9) + Y (q 19) + Y (q 29) + Y (q 39) + Y (q 49) + Y (q 59) := by
  unfold Sy; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_11 : univ.filter (fun j : Fin 64 => 11 ∣ j.val + 1) = {10, 21, 32, 43, 54} := by decide +kernel
private lemma Sx_11 (q : Equiv.Perm (Fin 64)) : Sx q 11 = X (q 10) + X (q 21) + X (q 32) + X (q 43) + X (q 54) := by
  unfold Sx; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_11 (q : Equiv.Perm (Fin 64)) : Sy q 11 = Y (q 10) + Y (q 21) + Y (q 32) + Y (q 43) + Y (q 54) := by
  unfold Sy; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_12 : univ.filter (fun j : Fin 64 => 12 ∣ j.val + 1) = {11, 23, 35, 47, 59} := by decide +kernel
private lemma Sx_12 (q : Equiv.Perm (Fin 64)) : Sx q 12 = X (q 11) + X (q 23) + X (q 35) + X (q 47) + X (q 59) := by
  unfold Sx; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_12 (q : Equiv.Perm (Fin 64)) : Sy q 12 = Y (q 11) + Y (q 23) + Y (q 35) + Y (q 47) + Y (q 59) := by
  unfold Sy; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_13 : univ.filter (fun j : Fin 64 => 13 ∣ j.val + 1) = {12, 25, 38, 51} := by decide +kernel
private lemma Sx_13 (q : Equiv.Perm (Fin 64)) : Sx q 13 = X (q 12) + X (q 25) + X (q 38) + X (q 51) := by
  unfold Sx; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_13 (q : Equiv.Perm (Fin 64)) : Sy q 13 = Y (q 12) + Y (q 25) + Y (q 38) + Y (q 51) := by
  unfold Sy; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_14 : univ.filter (fun j : Fin 64 => 14 ∣ j.val + 1) = {13, 27, 41, 55} := by decide +kernel
private lemma Sx_14 (q : Equiv.Perm (Fin 64)) : Sx q 14 = X (q 13) + X (q 27) + X (q 41) + X (q 55) := by
  unfold Sx; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_14 (q : Equiv.Perm (Fin 64)) : Sy q 14 = Y (q 13) + Y (q 27) + Y (q 41) + Y (q 55) := by
  unfold Sy; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_15 : univ.filter (fun j : Fin 64 => 15 ∣ j.val + 1) = {14, 29, 44, 59} := by decide +kernel
private lemma Sx_15 (q : Equiv.Perm (Fin 64)) : Sx q 15 = X (q 14) + X (q 29) + X (q 44) + X (q 59) := by
  unfold Sx; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_15 (q : Equiv.Perm (Fin 64)) : Sy q 15 = Y (q 14) + Y (q 29) + Y (q 44) + Y (q 59) := by
  unfold Sy; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_16 : univ.filter (fun j : Fin 64 => 16 ∣ j.val + 1) = {15, 31, 47, 63} := by decide +kernel
private lemma Sx_16 (q : Equiv.Perm (Fin 64)) : Sx q 16 = X (q 15) + X (q 31) + X (q 47) + X (q 63) := by
  unfold Sx; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_16 (q : Equiv.Perm (Fin 64)) : Sy q 16 = Y (q 15) + Y (q 31) + Y (q 47) + Y (q 63) := by
  unfold Sy; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_17 : univ.filter (fun j : Fin 64 => 17 ∣ j.val + 1) = {16, 33, 50} := by decide +kernel
private lemma Sx_17 (q : Equiv.Perm (Fin 64)) : Sx q 17 = X (q 16) + X (q 33) + X (q 50) := by
  unfold Sx; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_17 (q : Equiv.Perm (Fin 64)) : Sy q 17 = Y (q 16) + Y (q 33) + Y (q 50) := by
  unfold Sy; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_18 : univ.filter (fun j : Fin 64 => 18 ∣ j.val + 1) = {17, 35, 53} := by decide +kernel
private lemma Sx_18 (q : Equiv.Perm (Fin 64)) : Sx q 18 = X (q 17) + X (q 35) + X (q 53) := by
  unfold Sx; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_18 (q : Equiv.Perm (Fin 64)) : Sy q 18 = Y (q 17) + Y (q 35) + Y (q 53) := by
  unfold Sy; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_19 : univ.filter (fun j : Fin 64 => 19 ∣ j.val + 1) = {18, 37, 56} := by decide +kernel
private lemma Sx_19 (q : Equiv.Perm (Fin 64)) : Sx q 19 = X (q 18) + X (q 37) + X (q 56) := by
  unfold Sx; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_19 (q : Equiv.Perm (Fin 64)) : Sy q 19 = Y (q 18) + Y (q 37) + Y (q 56) := by
  unfold Sy; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_20 : univ.filter (fun j : Fin 64 => 20 ∣ j.val + 1) = {19, 39, 59} := by decide +kernel
private lemma Sx_20 (q : Equiv.Perm (Fin 64)) : Sx q 20 = X (q 19) + X (q 39) + X (q 59) := by
  unfold Sx; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_20 (q : Equiv.Perm (Fin 64)) : Sy q 20 = Y (q 19) + Y (q 39) + Y (q 59) := by
  unfold Sy; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_21 : univ.filter (fun j : Fin 64 => 21 ∣ j.val + 1) = {20, 41, 62} := by decide +kernel
private lemma Sx_21 (q : Equiv.Perm (Fin 64)) : Sx q 21 = X (q 20) + X (q 41) + X (q 62) := by
  unfold Sx; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_21 (q : Equiv.Perm (Fin 64)) : Sy q 21 = Y (q 20) + Y (q 41) + Y (q 62) := by
  unfold Sy; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_22 : univ.filter (fun j : Fin 64 => 22 ∣ j.val + 1) = {21, 43} := by decide +kernel
private lemma Sx_22 (q : Equiv.Perm (Fin 64)) : Sx q 22 = X (q 21) + X (q 43) := by
  unfold Sx; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_22 (q : Equiv.Perm (Fin 64)) : Sy q 22 = Y (q 21) + Y (q 43) := by
  unfold Sy; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_23 : univ.filter (fun j : Fin 64 => 23 ∣ j.val + 1) = {22, 45} := by decide +kernel
private lemma Sx_23 (q : Equiv.Perm (Fin 64)) : Sx q 23 = X (q 22) + X (q 45) := by
  unfold Sx; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_23 (q : Equiv.Perm (Fin 64)) : Sy q 23 = Y (q 22) + Y (q 45) := by
  unfold Sy; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_24 : univ.filter (fun j : Fin 64 => 24 ∣ j.val + 1) = {23, 47} := by decide +kernel
private lemma Sx_24 (q : Equiv.Perm (Fin 64)) : Sx q 24 = X (q 23) + X (q 47) := by
  unfold Sx; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_24 (q : Equiv.Perm (Fin 64)) : Sy q 24 = Y (q 23) + Y (q 47) := by
  unfold Sy; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_25 : univ.filter (fun j : Fin 64 => 25 ∣ j.val + 1) = {24, 49} := by decide +kernel
private lemma Sx_25 (q : Equiv.Perm (Fin 64)) : Sx q 25 = X (q 24) + X (q 49) := by
  unfold Sx; rw [labels_25]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_25 (q : Equiv.Perm (Fin 64)) : Sy q 25 = Y (q 24) + Y (q 49) := by
  unfold Sy; rw [labels_25]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_26 : univ.filter (fun j : Fin 64 => 26 ∣ j.val + 1) = {25, 51} := by decide +kernel
private lemma Sx_26 (q : Equiv.Perm (Fin 64)) : Sx q 26 = X (q 25) + X (q 51) := by
  unfold Sx; rw [labels_26]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_26 (q : Equiv.Perm (Fin 64)) : Sy q 26 = Y (q 25) + Y (q 51) := by
  unfold Sy; rw [labels_26]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_27 : univ.filter (fun j : Fin 64 => 27 ∣ j.val + 1) = {26, 53} := by decide +kernel
private lemma Sx_27 (q : Equiv.Perm (Fin 64)) : Sx q 27 = X (q 26) + X (q 53) := by
  unfold Sx; rw [labels_27]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_27 (q : Equiv.Perm (Fin 64)) : Sy q 27 = Y (q 26) + Y (q 53) := by
  unfold Sy; rw [labels_27]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_28 : univ.filter (fun j : Fin 64 => 28 ∣ j.val + 1) = {27, 55} := by decide +kernel
private lemma Sx_28 (q : Equiv.Perm (Fin 64)) : Sx q 28 = X (q 27) + X (q 55) := by
  unfold Sx; rw [labels_28]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_28 (q : Equiv.Perm (Fin 64)) : Sy q 28 = Y (q 27) + Y (q 55) := by
  unfold Sy; rw [labels_28]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_29 : univ.filter (fun j : Fin 64 => 29 ∣ j.val + 1) = {28, 57} := by decide +kernel
private lemma Sx_29 (q : Equiv.Perm (Fin 64)) : Sx q 29 = X (q 28) + X (q 57) := by
  unfold Sx; rw [labels_29]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_29 (q : Equiv.Perm (Fin 64)) : Sy q 29 = Y (q 28) + Y (q 57) := by
  unfold Sy; rw [labels_29]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_30 : univ.filter (fun j : Fin 64 => 30 ∣ j.val + 1) = {29, 59} := by decide +kernel
private lemma Sx_30 (q : Equiv.Perm (Fin 64)) : Sx q 30 = X (q 29) + X (q 59) := by
  unfold Sx; rw [labels_30]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_30 (q : Equiv.Perm (Fin 64)) : Sy q 30 = Y (q 29) + Y (q 59) := by
  unfold Sy; rw [labels_30]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_31 : univ.filter (fun j : Fin 64 => 31 ∣ j.val + 1) = {30, 61} := by decide +kernel
private lemma Sx_31 (q : Equiv.Perm (Fin 64)) : Sx q 31 = X (q 30) + X (q 61) := by
  unfold Sx; rw [labels_31]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_31 (q : Equiv.Perm (Fin 64)) : Sy q 31 = Y (q 30) + Y (q 61) := by
  unfold Sy; rw [labels_31]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_32 : univ.filter (fun j : Fin 64 => 32 ∣ j.val + 1) = {31, 63} := by decide +kernel
private lemma Sx_32 (q : Equiv.Perm (Fin 64)) : Sx q 32 = X (q 31) + X (q 63) := by
  unfold Sx; rw [labels_32]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_32 (q : Equiv.Perm (Fin 64)) : Sy q 32 = Y (q 31) + Y (q 63) := by
  unfold Sy; rw [labels_32]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Xf_0 : X 0 = -7 := by decide
private lemma Yf_0 : Y 0 = -7 := by decide
private lemma Xf_1 : X 1 = -7 := by decide
private lemma Yf_1 : Y 1 = -5 := by decide
private lemma Xf_2 : X 2 = -7 := by decide
private lemma Yf_2 : Y 2 = -3 := by decide
private lemma Xf_3 : X 3 = -7 := by decide
private lemma Yf_3 : Y 3 = -1 := by decide
private lemma Xf_4 : X 4 = -7 := by decide
private lemma Yf_4 : Y 4 = 1 := by decide
private lemma Xf_5 : X 5 = -7 := by decide
private lemma Yf_5 : Y 5 = 3 := by decide
private lemma Xf_6 : X 6 = -7 := by decide
private lemma Yf_6 : Y 6 = 5 := by decide
private lemma Xf_7 : X 7 = -7 := by decide
private lemma Yf_7 : Y 7 = 7 := by decide
private lemma Xf_8 : X 8 = -5 := by decide
private lemma Yf_8 : Y 8 = -7 := by decide
private lemma Xf_9 : X 9 = -5 := by decide
private lemma Yf_9 : Y 9 = -5 := by decide
private lemma Xf_10 : X 10 = -5 := by decide
private lemma Yf_10 : Y 10 = -3 := by decide
private lemma Xf_11 : X 11 = -5 := by decide
private lemma Yf_11 : Y 11 = -1 := by decide
private lemma Xf_12 : X 12 = -5 := by decide
private lemma Yf_12 : Y 12 = 1 := by decide
private lemma Xf_13 : X 13 = -5 := by decide
private lemma Yf_13 : Y 13 = 3 := by decide
private lemma Xf_14 : X 14 = -5 := by decide
private lemma Yf_14 : Y 14 = 5 := by decide
private lemma Xf_15 : X 15 = -5 := by decide
private lemma Yf_15 : Y 15 = 7 := by decide
private lemma Xf_16 : X 16 = -3 := by decide
private lemma Yf_16 : Y 16 = -7 := by decide
private lemma Xf_17 : X 17 = -3 := by decide
private lemma Yf_17 : Y 17 = -5 := by decide
private lemma Xf_18 : X 18 = -3 := by decide
private lemma Yf_18 : Y 18 = -3 := by decide
private lemma Xf_19 : X 19 = -3 := by decide
private lemma Yf_19 : Y 19 = -1 := by decide
private lemma Xf_20 : X 20 = -3 := by decide
private lemma Yf_20 : Y 20 = 1 := by decide
private lemma Xf_21 : X 21 = -3 := by decide
private lemma Yf_21 : Y 21 = 3 := by decide
private lemma Xf_22 : X 22 = -3 := by decide
private lemma Yf_22 : Y 22 = 5 := by decide
private lemma Xf_23 : X 23 = -3 := by decide
private lemma Yf_23 : Y 23 = 7 := by decide
private lemma Xf_24 : X 24 = -1 := by decide
private lemma Yf_24 : Y 24 = -7 := by decide
private lemma Xf_25 : X 25 = -1 := by decide
private lemma Yf_25 : Y 25 = -5 := by decide
private lemma Xf_26 : X 26 = -1 := by decide
private lemma Yf_26 : Y 26 = -3 := by decide
private lemma Xf_27 : X 27 = -1 := by decide
private lemma Yf_27 : Y 27 = -1 := by decide
private lemma Xf_28 : X 28 = -1 := by decide
private lemma Yf_28 : Y 28 = 1 := by decide
private lemma Xf_29 : X 29 = -1 := by decide
private lemma Yf_29 : Y 29 = 3 := by decide
private lemma Xf_30 : X 30 = -1 := by decide
private lemma Yf_30 : Y 30 = 5 := by decide
private lemma Xf_31 : X 31 = -1 := by decide
private lemma Yf_31 : Y 31 = 7 := by decide
private lemma Xf_32 : X 32 = 1 := by decide
private lemma Yf_32 : Y 32 = -7 := by decide
private lemma Xf_33 : X 33 = 1 := by decide
private lemma Yf_33 : Y 33 = -5 := by decide
private lemma Xf_34 : X 34 = 1 := by decide
private lemma Yf_34 : Y 34 = -3 := by decide
private lemma Xf_35 : X 35 = 1 := by decide
private lemma Yf_35 : Y 35 = -1 := by decide
private lemma Xf_36 : X 36 = 1 := by decide
private lemma Yf_36 : Y 36 = 1 := by decide
private lemma Xf_37 : X 37 = 1 := by decide
private lemma Yf_37 : Y 37 = 3 := by decide
private lemma Xf_38 : X 38 = 1 := by decide
private lemma Yf_38 : Y 38 = 5 := by decide
private lemma Xf_39 : X 39 = 1 := by decide
private lemma Yf_39 : Y 39 = 7 := by decide
private lemma Xf_40 : X 40 = 3 := by decide
private lemma Yf_40 : Y 40 = -7 := by decide
private lemma Xf_41 : X 41 = 3 := by decide
private lemma Yf_41 : Y 41 = -5 := by decide
private lemma Xf_42 : X 42 = 3 := by decide
private lemma Yf_42 : Y 42 = -3 := by decide
private lemma Xf_43 : X 43 = 3 := by decide
private lemma Yf_43 : Y 43 = -1 := by decide
private lemma Xf_44 : X 44 = 3 := by decide
private lemma Yf_44 : Y 44 = 1 := by decide
private lemma Xf_45 : X 45 = 3 := by decide
private lemma Yf_45 : Y 45 = 3 := by decide
private lemma Xf_46 : X 46 = 3 := by decide
private lemma Yf_46 : Y 46 = 5 := by decide
private lemma Xf_47 : X 47 = 3 := by decide
private lemma Yf_47 : Y 47 = 7 := by decide
private lemma Xf_48 : X 48 = 5 := by decide
private lemma Yf_48 : Y 48 = -7 := by decide
private lemma Xf_49 : X 49 = 5 := by decide
private lemma Yf_49 : Y 49 = -5 := by decide
private lemma Xf_50 : X 50 = 5 := by decide
private lemma Yf_50 : Y 50 = -3 := by decide
private lemma Xf_51 : X 51 = 5 := by decide
private lemma Yf_51 : Y 51 = -1 := by decide
private lemma Xf_52 : X 52 = 5 := by decide
private lemma Yf_52 : Y 52 = 1 := by decide
private lemma Xf_53 : X 53 = 5 := by decide
private lemma Yf_53 : Y 53 = 3 := by decide
private lemma Xf_54 : X 54 = 5 := by decide
private lemma Yf_54 : Y 54 = 5 := by decide
private lemma Xf_55 : X 55 = 5 := by decide
private lemma Yf_55 : Y 55 = 7 := by decide
private lemma Xf_56 : X 56 = 7 := by decide
private lemma Yf_56 : Y 56 = -7 := by decide
private lemma Xf_57 : X 57 = 7 := by decide
private lemma Yf_57 : Y 57 = -5 := by decide
private lemma Xf_58 : X 58 = 7 := by decide
private lemma Yf_58 : Y 58 = -3 := by decide
private lemma Xf_59 : X 59 = 7 := by decide
private lemma Yf_59 : Y 59 = -1 := by decide
private lemma Xf_60 : X 60 = 7 := by decide
private lemma Yf_60 : Y 60 = 1 := by decide
private lemma Xf_61 : X 61 = 7 := by decide
private lemma Yf_61 : Y 61 = 3 := by decide
private lemma Xf_62 : X 62 = 7 := by decide
private lemma Yf_62 : Y 62 = 5 := by decide
private lemma Xf_63 : X 63 = 7 := by decide
private lemma Yf_63 : Y 63 = 7 := by decide

namespace L0
private def U := f64 (f8 (-1418) (-1098) (-998) (-570) (-938) 130 0 6190) (f8 (-2833) 0 (-1102) 0 (-986) 0 (-198) 2718) (f8 (-938) 9168 (-848) 4348 6704 986 (-978) 0) (f8 (-1482) 790 8124 5623 (-778) 27244 (-914) 3818) (f8 244 (-154) 690 9842 (-1418) 50 0 14866) (f8 (-1418) 26656 (-1418) 2194 0 (-346) (-1418) 28420) (f8 (-830) 2830 154 2446 (-1418) 14 458 0) (f8 372 54 (-1418) 34692 (-1418) (-1234) 0 3858)
private def V := f64 (f8 0 12738 9154 7610 7610 9154 12738 0) (f8 12730 7626 5050 3898 3898 5050 7649 12738) (f8 9154 5050 2954 2058 2058 2954 5050 9154) (f8 7610 3898 2058 1546 1546 2058 3898 7610) (f8 7610 3898 2058 1546 1546 2058 3898 7610) (f8 9154 5050 2954 2058 2058 2954 5050 9154) (f8 12738 7650 5050 3898 3898 5050 7642 12746) (f8 0 12738 9154 7610 7610 9154 12746 0)
private def okI (i : Fin 64) : Bool := i.val != 29 && i.val != 41 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 23 && s.val == 48) && !(i.val == 23 && s.val == 57)
private def m0 := f64 (f8 0 1840 1864 1888 1920 1864 1832 0) (f8 1840 1872 1896 1856 1136 1856 1856 1824) (f8 1864 1896 1864 0 1792 1824 1856 1856) (f8 1896 1928 1896 1800 1768 1792 1824 1888) (f8 1928 1960 0 1888 1792 0 1136 1888) (f8 1848 1880 1912 1920 0 1792 1824 1856) (f8 1816 1848 1472 1136 1920 1888 1856 1824) (f8 0 1224 1848 1888 1920 1864 1832 0)
private def m1 := f64 (f8 0 (-1832) (-1888) (-1920) (-1888) (-1856) (-1816) 0) (f8 (-1824) (-1856) (-1888) (-1920) (-1888) (-1880) (-1848) (-1816)) (f8 (-1856) (-1824) (-1856) (-1888) (-5744) (-1912) (-1928) (-1896)) (f8 (-2176) (-1856) (-1760) (-1856) (-1888) (-5744) (-1960) (-1928)) (f8 (-1888) (-1856) (-1792) (-1768) (-7056) (-1896) (-3936) (-1896)) (f8 (-1856) (-1856) (-1824) (-1792) (-1832) (-1864) (-3264) (-1864)) (f8 (-1824) (-1856) (-1856) (-1888) (-1864) (-1896) (-1872) (-1840)) (f8 0 (-1832) (-1888) (-1920) (-1888) (-1864) (-1840) 0)
private def m2 := f64 (f8 0 (-176) (-264) (-1232) (-1232) (-1912) (-296) 0) (f8 0 (-88) (-176) (-88) (-88) (-120) (-1271) (-472)) (f8 (-1912) (-56) 0 0 0 (-32) (-296) (-384)) (f8 (-112) (-88) 0 176 88 0 (-88) (-120)) (f8 (-1232) (-112) 0 88 176 0 (-88) (-1232)) (f8 (-384) (-296) (-32) 0 0 (-32) (-120) (-1912)) (f8 (-3768) (-1272) (-120) (-88) (-88) (-120) (-32) 56) (f8 0 (-3768) (-1912) 0 0 (-32) 0 0)
private def m3 := f64 (f8 0 0 32 0 (-264) (-688) (-2032) 0) (f8 (-2024) (-280) 120 88 88 120 (-303) 472) (f8 32 120 0 (-88) 0 32 56 (-688)) (f8 176 88 (-88) (-920) (-88) 0 88 200) (f8 (-264) 88 0 (-88) (-920) (-312) 88 (-264)) (f8 208 120 32 0 (-312) 0 56 (-688)) (f8 472 208 120 88 88 56 (-296) (-2040)) (f8 0 296 208 176 176 264 (-2040) 0)
private def m4 := f64 (f8 0 1576 1520 1520 1600 1520 1600 0) (f8 0 1656 1600 1600 1680 1600 1520 1440) (f8 1520 1600 1536 1520 1600 1264 1600 1520) (f8 1520 1536 1616 1536 1536 1456 1536 1520) (f8 1472 1536 1696 1536 240 944 1536 1600) (f8 1520 1600 1616 944 944 1616 1600 1520) (f8 1440 1520 1600 1600 1680 1600 1520 1440) (f8 0 1440 1520 1472 1600 1520 1440 0)
private def m5 := f64 (f8 0 176 96 16 96 96 176 0) (f8 176 96 16 (-64) 16 16 96 176) (f8 96 16 0 16 80 (-2008) 16 96) (f8 16 80 80 160 0 (-80) 0 144) (f8 96 80 160 (-3768) 80 0 80 96) (f8 96 (-656) 96 16 96 80 (-776) 96) (f8 176 96 (-776) (-1248) 16 (-776) (-40) (-168)) (f8 0 (-40) 96 16 96 96 40 0)
private def m6 := f64 (f8 0 (-64) 48 0 (-832) (-1416) (-112) 0) (f8 (-288) (-176) (-64) 0 0 (-112) 0 (-3080)) (f8 (-1416) (-64) 48 0 112 0 (-64) 48) (f8 (-112) 0 (-80) 0 0 0 0 64) (f8 0 0 0 112 0 112 0 64) (f8 0 (-112) 0 112 112 0 (-64) 48) (f8 (-112) (-224) (-112) 0 0 (-112) 0 112) (f8 0 (-112) (-224) (-112) (-832) (-1416) (-112) 0)
private def m7 := f64 (f8 0 112 (-392) 112 112 224 (-1544) 0) (f8 (-1536) 0 112 0 0 112 224 (-1544)) (f8 (-392) 64 0 (-592) (-592) 0 112 (-392)) (f8 (-64) 0 (-592) 0 (-1296) (-592) 0 (-64)) (f8 (-64) 0 0 (-1296) (-1296) 64 0 112) (f8 (-392) 64 (-272) (-112) 0 (-48) 64 176) (f8 (-1544) 0 112 0 0 64 176 288) (f8 0 112 (-392) 112 0 (-392) (-1552) 0)
private def m8 := f64 (f8 0 80 240 120 (-496) 24 144 0) (f8 (-2640) (-512) 144 240 240 144 240 (-2648)) (f8 (-1048) 80 192 312 360 240 80 (-1048)) (f8 (-496) 240 96 (-384) 720 360 240 (-496)) (f8 (-496) 240 360 360 480 360 240 120) (f8 (-1048) 120 240 240 360 240 120 (-1048)) (f8 (-2648) 0 80 240 240 120 (-528) (-120)) (f8 0 120 (-1048) (-496) 120 (-1048) 120 0)
private def m9 := f64 (f8 0 40 1632 1512 1512 1632 40 0) (f8 1752 1632 1512 1392 1392 1512 1632 40) (f8 1632 1512 1392 736 1392 1392 1512 1632) (f8 1512 1392 736 0 0 1272 1392 1512) (f8 1512 1392 736 0 1032 1392 1392 1512) (f8 1128 1512 1088 736 736 1440 1512 1632) (f8 1512 1384 1488 1392 1392 1488 1608 1792) (f8 0 1488 1608 1512 1512 1128 32 0)
private def m10 := f64 (f8 0 8 4 0 4 0 (-4) 0) (f8 24 12 8 4 (-1904) (-4) 0 (-4)) (f8 20 (-1256) 12 8 4 0 4 0) (f8 24 20 16 (-4920) (-4920) 4 8 4) (f8 20 16 12 16 4 0 4 0) (f8 24 20 16 12 (-3640) 4 8 4) (f8 28 24 20 16 12 (-1256) 4 0) (f8 0 28 24 20 24 20 8 0)
private def m11 := f64 (f8 0 (-16) (-20) (-24) (-20) (-24) (-28) 0) (f8 0 (-12) (-16) (-20) (-16) (-20) (-24) (-28)) (f8 (-4) (-1280) (-4) (-8) (-12) (-16) (-20) (-24)) (f8 0 (-4) 0 (-4944) (-16) (-12) (-16) (-20)) (f8 (-4) (-8) (-3420) 0 (-12) (-16) (-20) (-24)) (f8 0 (-4) 0 (-4) (-8) (-12) (-16) (-20)) (f8 4 0 4 (-1916) (-4) (-1280) (-20) (-24)) (f8 0 4 0 (-4) 0 (-4) (-16) 0)
private def a0 := f8 16 12 8 4 8 4 0 (-4)
private def a1 := f8 0 (-4) (-8) (-12) (-256) (-12) (-16) (-20)
private def a2 := f8 244 (-44) (-268) (-444) (-604) (-700) (-764) (-796)
private def a3 := f8 (-5832) (-5832) (-5832) (-5832) (-5832) (-5832) (-5832) (-5832)
private def a4 := f8 472 472 472 472 472 472 0 472
private def a5 := f8 384 384 0 (-424) (-424) 0 384 384
private def a6 := f8 5432 5432 5432 5416 4296 5416 5432 5432
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,15,a1⟩,⟨15,(-7),8,a2⟩,⟨7,0,0,a3⟩,⟨23,0,0,a4⟩,⟨39,0,0,a5⟩,⟨55,0,4,a6⟩]
private def a7 := f8 632 648 768 440 216 96 0 8
private def a8 := f8 32 32 (-8) (-48) (-48) (-8) (-8) 32
private def a9 := f8 (-40) (-40) (-80) (-120) (-120) (-80) (-80) (-40)
private def a10 := f8 92 116 116 108 116 116 124 124
private def a11 := f8 (-72) (-72) (-64) (-72) (-72) (-64) (-64) (-56)
private def a12 := f8 0 (-8) (-8) (-8) 0 8 32 32
private def sx1 : List ChainStep := [⟨23,(-7),8,a7⟩,⟨11,(-7),0,a8⟩,⟨35,0,4,a9⟩,⟨5,14,0,a10⟩,⟨17,0,0,a11⟩,⟨53,0,2,a12⟩]
private def a13 := f8 (-753) (-749) (-737) (-733) (-773) (-769) (-757) (-753)
private def a14 := f8 588 592 (-16) (-552) 568 0 584 588
private def a15 := f8 (-717) (-675) (-651) (-579) (-555) (-512) (-440) (-397)
private def a16 := f8 864 864 864 864 864 864 864 864
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 6 6 6 6 6 6 6 6
private def sx2 : List ChainStep := [⟨27,0,0,a13⟩,⟨55,0,5,a14⟩,⟨13,7,6,a15⟩,⟨6,0,0,a16⟩,⟨20,0,0,a17⟩,⟨34,0,0,a18⟩,⟨48,0,0,a19⟩,⟨62,0,6,a20⟩]
private def a21 := f8 345 153 57 0 0 57 281 345
private def a22 := f8 0 (-57) (-249) (-345) (-345) (-281) (-57) 0
private def a23 := f8 12 12 12 12 12 12 12 12
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def a27 := f8 0 0 0 0 0 0 0 0
private def a28 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,7,0,a21⟩,⟨62,0,12,a22⟩,⟨6,0,0,a23⟩,⟨13,0,0,a24⟩,⟨27,0,0,a25⟩,⟨34,0,0,a26⟩,⟨48,0,0,a27⟩,⟨55,0,0,a28⟩]
private def a29 := f8 256 160 96 0 (-96) 96 144 240
private def a30 := f8 (-2512) (-2608) (-2704) (-2768) (-2864) (-2672) (-2576) (-2528)
private def a31 := f8 320 256 160 64 0 160 208 304
private def a32 := f8 2166 2166 2166 2166 2166 2166 2166 2166
private def a33 := f8 0 0 0 0 0 0 0 0
private def a34 := f8 0 0 0 0 0 0 0 0
private def a35 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,0,0,a29⟩,⟨35,0,0,a30⟩,⟨53,0,6,a31⟩,⟨8,0,0,a32⟩,⟨26,0,0,a33⟩,⟨44,0,0,a34⟩,⟨62,0,6,a35⟩]
private def a36 := f8 (-6663) (-6548) (-6477) (-6378) (-6278) (-6491) (-6562) (-6633)
private def a37 := f8 6562 6491 6278 6207 6278 6378 6477 6548
private def a38 := f8 71 71 71 71 71 71 71 71
private def a39 := f8 0 0 0 0 0 0 0 0
private def a40 := f8 0 0 0 0 0 0 0 0
private def a41 := f8 0 0 0 0 0 0 0 0
private def a42 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a36⟩,⟨53,0,17,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,0,a42⟩]
private def a43 := f8 280 208 80 0 0 80 96 280
private def a44 := f8 104 (-72) (-200) (-280) (-280) (-200) (-80) 0
private def a45 := f8 (-8) (-16) (-24) (-8) (-8) (-120) (-24) (-8)
private def a46 := f8 0 (-16) (-16) (-16) (-136) (-16) (-16) 0
private def sx6 : List ChainStep := [⟨19,(-7),0,a43⟩,⟨39,0,8,a44⟩,⟨9,7,0,a45⟩,⟨49,0,4,a46⟩]
private def a47 := f8 (-136) (-96) (-80) (-40) (-40) (-176) (-112) (-136)
private def a48 := f8 96 72 40 0 0 40 56 96
private def a49 := f8 40 40 40 40 40 40 40 40
private def a50 := f8 0 0 0 0 0 0 0 0
private def a51 := f8 32 32 32 32 32 32 0 32
private def sx7 : List ChainStep := [⟨21,0,0,a47⟩,⟨43,0,10,a48⟩,⟨10,0,0,a49⟩,⟨32,0,0,a50⟩,⟨54,0,10,a51⟩]
private def a52 := f8 0 0 0 0 0 0 0 0
private def a53 := f8 0 0 0 0 0 0 0 0
private def a54 := f8 0 (-48) 0 0 48 0 (-48) (-96)
private def a55 := f8 0 48 0 (-48) (-48) 0 48 0
private def sx8 : List ChainStep := [⟨25,0,0,a52⟩,⟨51,0,12,a53⟩,⟨12,0,0,a54⟩,⟨38,0,12,a55⟩]
private def a56 := f8 (-96) (-48) 0 0 0 0 0 0
private def a57 := f8 (-48) 0 0 0 0 0 0 0
private def a58 := f8 (-80) 16 16 16 16 16 16 16
private def sx9 : List ChainStep := [⟨16,0,0,a56⟩,⟨33,0,0,a57⟩,⟨50,0,16,a58⟩]
private def a59 := f8 0 0 0 0 0 0 0 0
private def a60 := f8 0 0 0 0 0 0 0 0
private def a61 := f8 18 18 18 18 18 18 18 18
private def sx10 : List ChainStep := [⟨18,0,0,a59⟩,⟨37,0,0,a60⟩,⟨56,0,18,a61⟩]
private def b0 := f8 (-8) (-4) 0 0 0 4 8 12
private def b1 := f8 (-8) (-4) 0 0 0 4 8 12
private def b2 := f8 (-36) (-4) 60 156 316 380 444 508
private def b3 := f8 32 32 32 32 32 32 32 32
private def b4 := f8 8268 8268 8268 8268 8268 8268 8268 8268
private def b5 := f8 (-9052) (-9052) (-9052) (-9860) (-9860) (-9052) (-9052) (-9052)
private def b6 := f8 32 32 16 0 (-16) 0 32 32
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,15,b1⟩,⟨15,7,8,b2⟩,⟨7,0,0,b3⟩,⟨23,0,0,b4⟩,⟨39,0,0,b5⟩,⟨55,0,4,b6⟩]
private def b7 := f8 (-3026) (-3018) (-2938) (-3458) (-2594) (-2298) (-2402) (-1922)
private def b8 := f8 3042 3010 2994 2970 2962 2994 3026 3034
private def b9 := f8 0 (-32) (-48) (-72) (-80) (-72) (-40) (-8)
private def b10 := f8 76 76 76 68 68 76 76 76
private def b11 := f8 0 0 0 0 0 0 0 8
private def b12 := f8 (-16) (-8) (-24) (-32) (-24) (-16) (-8) (-8)
private def sy1 : List ChainStep := [⟨23,7,8,b7⟩,⟨11,(-7),0,b8⟩,⟨35,0,4,b9⟩,⟨5,0,0,b10⟩,⟨17,0,0,b11⟩,⟨53,0,2,b12⟩]
private def b13 := f8 (-584) (-588) (-592) (-589) (-593) (-591) (-588) (-592)
private def b14 := f8 596 592 0 591 593 16 592 588
private def b15 := f8 1937 1913 1889 1831 1807 1750 1726 1669
private def b16 := f8 (-2586) (-1706) (-1706) (-1706) (-1706) (-1706) (-1706) (-1706)
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 0 0 0 0
private def b20 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b13⟩,⟨55,0,5,b14⟩,⟨13,(-7),6,b15⟩,⟨6,0,0,b16⟩,⟨20,0,0,b17⟩,⟨34,0,0,b18⟩,⟨48,0,0,b19⟩,⟨62,0,0,b20⟩]
private def b21 := f8 (-4514) (-4571) (-4763) (-4859) (-4859) (-4802) (-4706) (-4514)
private def b22 := f8 5006 4814 4622 4278 4526 4590 4814 4871
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 (-233) 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 0 0 0 0 0 0 0 0
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 6 6 6 6 6 6 6 6
private def sy3 : List ChainStep := [⟨20,(-7),0,b21⟩,⟨62,0,12,b22⟩,⟨6,0,0,b23⟩,⟨13,0,0,b24⟩,⟨27,0,0,b25⟩,⟨34,0,0,b26⟩,⟨48,0,0,b27⟩,⟨55,0,6,b28⟩]
private def b29 := f8 304 56 152 56 0 152 208 296
private def b30 := f8 56 0 (-96) (-1312) (-1304) (-96) 0 56
private def b31 := f8 (-448) (-536) (-632) (-680) (-1206) (-632) (-544) (-448)
private def b32 := f8 294 294 294 294 294 294 294 294
private def b33 := f8 0 0 0 0 0 0 0 0
private def b34 := f8 (-48) (-48) (-48) (-48) (-48) (-48) (-48) (-48)
private def b35 := f8 6 54 54 6 6 54 54 54
private def sy4 : List ChainStep := [⟨17,0,0,b29⟩,⟨35,0,0,b30⟩,⟨53,0,6,b31⟩,⟨8,0,0,b32⟩,⟨26,0,0,b33⟩,⟨44,0,0,b34⟩,⟨62,0,6,b35⟩]
private def b36 := f8 (-71) 0 71 284 280 67 (-4) (-111)
private def b37 := f8 (-209) (-280) (-494) (-565) (-569) (-498) (-284) (-213)
private def b38 := f8 284 284 284 284 284 284 284 284
private def b39 := f8 (-6014) (-6014) (-6014) (-6014) (-6014) (-6014) (-6014) (-6014)
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 6014 6014 6014 6014 6014 6014 6014 6014
private def b42 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b36⟩,⟨53,0,17,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,0,b42⟩]
private def b43 := f8 (-590) (-662) (-790) (-870) (-870) (-790) (-790) (-590)
private def b44 := f8 88 8 (-504) (-200) (-200) (-120) 0 80
private def b45 := f8 798 790 782 798 798 782 782 798
private def b46 := f8 0 (-136) (-16) (-56) (-8) (-16) (-16) 0
private def sy6 : List ChainStep := [⟨19,(-7),0,b43⟩,⟨39,0,8,b44⟩,⟨9,7,0,b45⟩,⟨49,0,4,b46⟩]
private def b47 := f8 (-256) (-216) (-200) (-160) (-160) (-200) (-216) (-256)
private def b48 := f8 96 56 40 0 0 40 56 96
private def b49 := f8 160 160 160 160 160 160 160 160
private def b50 := f8 10 10 10 10 10 10 10 10
private def b51 := f8 0 0 0 0 0 0 0 0
private def sy7 : List ChainStep := [⟨21,0,0,b47⟩,⟨43,0,10,b48⟩,⟨10,0,0,b49⟩,⟨32,0,0,b50⟩,⟨54,0,10,b51⟩]
private def b52 := f8 0 0 0 0 0 0 0 0
private def b53 := f8 0 0 0 0 0 0 0 0
private def b54 := f8 48 0 48 48 96 48 0 (-48)
private def b55 := f8 138 186 138 90 138 138 186 138
private def sy8 : List ChainStep := [⟨25,0,0,b52⟩,⟨51,0,12,b53⟩,⟨12,0,0,b54⟩,⟨38,0,12,b55⟩]
private def b56 := f8 0 0 0 0 0 0 0 0
private def b57 := f8 0 0 0 0 0 0 0 0
private def b58 := f8 16 16 16 16 16 16 16 16
private def sy9 : List ChainStep := [⟨16,0,0,b56⟩,⟨33,0,0,b57⟩,⟨50,0,16,b58⟩]
private def b59 := f8 18 18 18 18 18 18 18 18
private def b60 := f8 0 0 0 (-48) 0 0 0 0
private def b61 := f8 0 0 0 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b59⟩,⟨37,0,0,b60⟩,⟨56,0,18,b61⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a10 (xIdx s) + b10 (yIdx s)
  | 6 => a16 (xIdx s) + a23 (xIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a32 (xIdx s) + a38 (xIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 9 => a45 (xIdx s) + b45 (yIdx s)
  | 10 => a49 (xIdx s) + b49 (yIdx s)
  | 11 => a8 (xIdx s) + b8 (yIdx s)
  | 12 => a54 (xIdx s) + b54 (yIdx s)
  | 13 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a56 (xIdx s) + b56 (yIdx s)
  | 17 => a11 (xIdx s) + a29 (xIdx s) + a39 (xIdx s) + b11 (yIdx s) + b29 (yIdx s) + b39 (yIdx s)
  | 18 => a59 (xIdx s) + b59 (yIdx s)
  | 19 => a43 (xIdx s) + b43 (yIdx s)
  | 20 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 21 => a47 (xIdx s) + b47 (yIdx s)
  | 22 => m2 s
  | 23 => a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 24 => m4 s
  | 25 => a52 (xIdx s) + b52 (yIdx s)
  | 26 => a33 (xIdx s) + a36 (xIdx s) + b33 (yIdx s) + b36 (yIdx s)
  | 27 => a13 (xIdx s) + a25 (xIdx s) + b13 (yIdx s) + b25 (yIdx s)
  | 28 => m6 s
  | 30 => m8 s
  | 31 => m10 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a50 (xIdx s) + b50 (yIdx s)
  | 33 => a57 (xIdx s) + b57 (yIdx s)
  | 34 => a18 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b26 (yIdx s)
  | 35 => a9 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b9 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 37 => a60 (xIdx s) + b60 (yIdx s)
  | 38 => a55 (xIdx s) + b55 (yIdx s)
  | 39 => a5 (xIdx s) + a44 (xIdx s) + b5 (yIdx s) + b44 (yIdx s)
  | 43 => a48 (xIdx s) + b48 (yIdx s)
  | 44 => m1 s + a34 (xIdx s) + a41 (xIdx s) + b34 (yIdx s) + b41 (yIdx s)
  | 45 => m3 s
  | 48 => a19 (xIdx s) + a27 (xIdx s) + b19 (yIdx s) + b27 (yIdx s)
  | 49 => m5 s + a46 (xIdx s) + b46 (yIdx s)
  | 50 => a58 (xIdx s) + b58 (yIdx s)
  | 51 => a53 (xIdx s) + b53 (yIdx s)
  | 53 => a12 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b12 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 54 => a51 (xIdx s) + b51 (yIdx s)
  | 55 => a6 (xIdx s) + a14 (xIdx s) + a28 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b28 (yIdx s)
  | 56 => a61 (xIdx s) + b61 (yIdx s)
  | 57 => m7 s
  | 61 => m9 s
  | 62 => a20 (xIdx s) + a22 (xIdx s) + a35 (xIdx s) + a42 (xIdx s) + b20 (yIdx s) + b22 (yIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 63 => m11 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 547753 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m4 s1 + m5 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1616 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m6 s1 + m7 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m8 s1 + m9 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1632 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m10 s1 + m11 s2 - 1 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -344 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -32 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 12 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -16 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 22 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -752 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 12 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 186 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq29 : q 29 = 63) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) (hne_23_48 : q 23 ≠ 48) (hne_23_57 : q 23 ≠ 57) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 23 then Or.inr (fun e => hne_23_48 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 23 then Or.inr (fun e => hne_23_57 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk29 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 547753 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m2 (q 22) + m3 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m4 (q 24) + m5 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 1616 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m6 (q 28) + m7 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m8 (q 30) + m9 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 1632 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m10 (q 31) + m11 (q 63) - 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 0 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39) + a6 (xq 55)) - (15 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -344 := by
    convert chainVal_zero_le_dpList xq sx0 (-344) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq47, Xf_7]; ring
  have hcx_1 : (a7 (xq 23) + a8 (xq 11) + a9 (xq 35) + a10 (xq 5) + a11 (xq 17) + a12 (xq 53)) - (8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ -32 := by
    convert chainVal_zero_le_dpList xq sx1 (-32) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_24, Sx_12, Sx_6, hq29, hq41, hq47, hq59, Xf_63, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) - (5 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq41, Xf_56]; ring
  have hcx_3 : (a21 (xq 20) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) - (12 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq41, Xf_56]; ring
  have hcx_4 : (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) - (6 * Sx q 18 ^ 2 + 6 * Sx q 9 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList xq sx4 (-6) dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (17 * Sx q 27 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx5 12 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList xq sx6 (-16) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 22 := by
    convert chainVal_zero_le_dpList xq sx7 22 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a52 (xq 25) + a53 (xq 51) + a54 (xq 12) + a55 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a56 (xq 16) + a57 (xq 33) + a58 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a59 (xq 18) + a60 (xq 37) + a61 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39) + b6 (yq 55)) - (15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -752 := by
    convert chainVal_zero_le_dpList yq sy0 (-752) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq47, Yf_7]; ring
  have hcy_1 : (b7 (yq 23) + b8 (yq 11) + b9 (yq 35) + b10 (yq 5) + b11 (yq 17) + b12 (yq 53)) - (8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_24, Sy_12, Sy_6, hq29, hq41, hq47, hq59, Yf_63, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) - (5 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, hq41, Yf_56]; ring
  have hcy_3 : (b21 (yq 20) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) - (12 * Sy q 21 ^ 2 + 6 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_56]; ring
  have hcy_4 : (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) - (6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (17 * Sy q 27 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy5 12 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ 186 := by
    convert chainVal_zero_le_dpList yq sy8 186 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 24) + m5 (q 49)) + (m6 (q 28) + m7 (q 57)) + (m8 (q 30) + m9 (q 61)) + (m10 (q 31) + m11 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39) + a6 (xq 55)) + (a7 (xq 23) + a8 (xq 11) + a9 (xq 35) + a10 (xq 5) + a11 (xq 17) + a12 (xq 53)) + (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) + (a21 (xq 20) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) + (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) + (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) + (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) + (a52 (xq 25) + a53 (xq 51) + a54 (xq 12) + a55 (xq 38)) + (a56 (xq 16) + a57 (xq 33) + a58 (xq 50)) + (a59 (xq 18) + a60 (xq 37) + a61 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39) + b6 (yq 55)) + (b7 (yq 23) + b8 (yq 11) + b9 (yq 35) + b10 (yq 5) + b11 (yq 17) + b12 (yq 53)) + (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) + (b21 (yq 20) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) + (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) + (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) + (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) + (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) + (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) + (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a10 (xq 5) + b10 (yq 5)) + (a16 (xq 6) + a23 (xq 6) + b16 (yq 6) + b23 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a32 (xq 8) + a38 (xq 8) + b32 (yq 8) + b38 (yq 8)) + (a45 (xq 9) + b45 (yq 9)) + (a49 (xq 10) + b49 (yq 10)) + (a8 (xq 11) + b8 (yq 11)) + (a54 (xq 12) + b54 (yq 12)) + (a15 (xq 13) + a24 (xq 13) + b15 (yq 13) + b24 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a56 (xq 16) + b56 (yq 16)) + (a11 (xq 17) + a29 (xq 17) + a39 (xq 17) + b11 (yq 17) + b29 (yq 17) + b39 (yq 17)) + (a59 (xq 18) + b59 (yq 18)) + (a43 (xq 19) + b43 (yq 19)) + (a17 (xq 20) + a21 (xq 20) + b17 (yq 20) + b21 (yq 20)) + (a47 (xq 21) + b47 (yq 21)) + (m2 (q 22)) + (a4 (xq 23) + a7 (xq 23) + b4 (yq 23) + b7 (yq 23)) + (m4 (q 24)) + (a52 (xq 25) + b52 (yq 25)) + (a33 (xq 26) + a36 (xq 26) + b33 (yq 26) + b36 (yq 26)) + (a13 (xq 27) + a25 (xq 27) + b13 (yq 27) + b25 (yq 27)) + (m6 (q 28)) + 0 + (m8 (q 30)) + (m10 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a50 (xq 32) + b50 (yq 32)) + (a57 (xq 33) + b57 (yq 33)) + (a18 (xq 34) + a26 (xq 34) + b18 (yq 34) + b26 (yq 34)) + (a9 (xq 35) + a30 (xq 35) + a40 (xq 35) + b9 (yq 35) + b30 (yq 35) + b40 (yq 35)) + 0 + (a60 (xq 37) + b60 (yq 37)) + (a55 (xq 38) + b55 (yq 38)) + (a5 (xq 39) + a44 (xq 39) + b5 (yq 39) + b44 (yq 39)) + 0 + 0 + 0 + (a48 (xq 43) + b48 (yq 43)) + (m1 (q 44) + a34 (xq 44) + a41 (xq 44) + b34 (yq 44) + b41 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a19 (xq 48) + a27 (xq 48) + b19 (yq 48) + b27 (yq 48)) + (m5 (q 49) + a46 (xq 49) + b46 (yq 49)) + (a58 (xq 50) + b58 (yq 50)) + (a53 (xq 51) + b53 (yq 51)) + 0 + (a12 (xq 53) + a31 (xq 53) + a37 (xq 53) + b12 (yq 53) + b31 (yq 53) + b37 (yq 53)) + (a51 (xq 54) + b51 (yq 54)) + (a6 (xq 55) + a14 (xq 55) + a28 (xq 55) + b6 (yq 55) + b14 (yq 55) + b28 (yq 55)) + (a61 (xq 56) + b61 (yq 56)) + (m7 (q 57)) + 0 + 0 + 0 + (m9 (q 61)) + (a20 (xq 62) + a22 (xq 62) + a35 (xq 62) + a42 (xq 62) + b20 (yq 62) + b22 (yq 62) + b35 (yq 62) + b42 (yq 62)) + (m11 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 15 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 5 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 6 * Sx q 9 ^ 2 + 17 * Sx q 27 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 5 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 7 ^ 2 + 6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2 + 17 * Sy q 27 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 4 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L0

/-- Subcase q 23 = 57 (label 24 at site 57). -/
def H1 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 41 = 56 → q 23 = 57 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

/-- Subcase q 23 = 48 (label 24 at site 48). -/
def H2 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 41 = 56 → q 23 = 48 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 q h59 h29 h47 h41
  by_cases h57 : q 23 = 57
  · exact h1 q h59 h29 h47 h41 h57
  by_cases h48 : q 23 = 48
  · exact h2 q h59 h29 h47 h41 h48
  dsimp only
  rw [obj_eq_target q]
  exact L0.bound q h29 h41 h47 h59 h48 h57

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
