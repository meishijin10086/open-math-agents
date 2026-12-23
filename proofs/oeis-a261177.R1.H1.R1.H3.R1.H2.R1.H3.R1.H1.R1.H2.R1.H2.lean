import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Proof of subcase q 55 = 56 of oeis-a261177 H2.R1 via coupled divisor-chain LP dual certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_h2_r1_h2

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
private def U := f64 (f8 (-4393) (-4073) (-3973) (-3545) (-3913) (-2682) 0 (-2517)) (f8 1 0 (-3957) 0 0 (-15023) (-3173) (-824)) (f8 (-3929) 0 (-3805) 0 2963 (-2237) (-3953) 19092) (f8 (-2897) 0 2006 0 (-3833) 27244 (-3769) 819) (f8 0 (-3129) (-2277) 19980 (-4393) (-2943) (-2789) 1347) (f8 (-4393) 4768 (-4393) (-637) 0 (-3321) (-4393) 28420) (f8 (-3805) 0 0 0 (-4393) 0 0 25676) (f8 (-2595) (-2841) (-4393) 34692 (-4393) (-2697) 0 927)
private def V := f64 (f8 0 15725 12121 10577 10577 12121 15817 0) (f8 15635 10577 8025 6873 6873 8025 10623 15921) (f8 12121 8025 5929 5033 5033 5929 8025 12121) (f8 10577 6873 5033 4521 4521 5033 6873 10577) (f8 10577 6873 5033 4521 4521 5033 6873 10577) (f8 12121 8025 5929 5033 5033 5929 8025 12121) (f8 15665 10593 8025 6873 6873 8025 10633 0) (f8 0 0 12121 10577 10577 12121 15711 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 55 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 360 328 328 360 424 520 0) (f8 296 232 200 200 232 296 392 520) (f8 200 136 104 104 136 200 296 424) (f8 136 72 40 40 72 136 232 360) (f8 104 40 8 8 40 104 200 328) (f8 104 40 8 8 40 104 200 328) (f8 136 72 40 40 72 136 232 0) (f8 0 0 104 104 136 200 296 0)
private def m1 := f64 (f8 0 1864 1896 1928 1896 1864 1882 0) (f8 1928 1896 1928 1960 1928 1472 1850 1016) (f8 1896 1864 592 0 0 592 1882 1850) (f8 1896 1864 1864 (-976) (-976) 0 1928 1896) (f8 1896 1136 0 (-976) (-976) 0 1136 1896) (f8 1916 1948 1980 0 0 592 1472 1840) (f8 1948 1980 1948 1916 1884 1916 1840 0) (f8 0 0 1916 1948 1916 1884 1872 0)
private def m2 := f64 (f8 0 (-1872) (-1884) (-1916) (-1948) (-1916) (-1948) 0) (f8 (-1808) (-2222) (-3318) (-1884) (-1916) (-1948) (-2268) (-1948)) (f8 (-1864) (-3292) (-4844) (-1852) (-5772) (-1980) (-1948) (-1916)) (f8 (-1896) (-1896) (-5772) (-1820) (-7084) (-5772) (-1916) (-1896)) (f8 (-1896) (-1928) (-1896) (-1800) (-1832) (-5770) (-1864) (-1896)) (f8 (-1864) (-1896) (-1864) (-5770) (-1928) (-4842) (-1864) (-1896)) (f8 (-1818) (-1850) (-1896) (-1928) (-3970) (-3298) (-1896) 0) (f8 0 0 (-1864) (-1896) (-1928) (-1896) (-1864) 0)
private def m3 := f64 (f8 0 (-3780) (-1904) (-1224) (-1224) (-1904) (-3872) 0) (f8 88 (-1224) (-56) (-88) (-88) (-120) (-1270) (-3976)) (f8 32 (-56) 32 0 0 (-32) (-400) (-1904)) (f8 (-1224) (-88) 0 0 (-352) 0 (-88) (-176)) (f8 (-1224) (-88) 0 (-352) 0 0 (-112) (-200)) (f8 (-1904) (-120) (-32) 0 0 (-32) (-400) (-288)) (f8 (-3720) (-1240) (-120) (-88) (-88) (-120) (-208) 0) (f8 0 0 (-1904) (-88) (-176) (-88) (-3766) 0)
private def m4 := f64 (f8 0 (-2044) 88 176 88 176 296 0) (f8 296 208 120 88 88 120 208 (-2240)) (f8 288 120 32 (-312) (-312) (-88) 120 208) (f8 200 88 (-312) (-920) 88 (-312) 88 176) (f8 176 88 (-312) 88 0 0 88 56) (f8 264 120 32 0 (-312) (-32) 56 (-680)) (f8 (-1984) 208 120 88 88 56 0 0) (f8 0 0 (-680) (-256) 176 144 (-2030) 0)
private def m5 := f64 (f8 0 (-1580) (-40) (-80) 0 (-40) 40 0) (f8 0 (-40) 40 0 80 40 (-40) (-120)) (f8 (-40) 40 0 (-80) 0 80 40 (-40)) (f8 40 120 80 (-1320) (-1320) (-616) (-24) (-80)) (f8 0 80 320 200 0 (-616) 56 (-24)) (f8 (-40) 40 120 120 (-616) 120 40 (-40)) (f8 (-120) (-40) 40 120 120 40 (-40) 0) (f8 0 0 (-40) 40 40 (-40) (-120) 0)
private def m6 := f64 (f8 0 120 40 (-40) (-40) 40 (-170) 0) (f8 120 40 (-40) (-1376) (-1360) (-40) 40 120) (f8 40 (-40) (-2072) (-40) (-160) (-240) (-160) 40) (f8 24 (-1144) (-40) (-120) (-3896) (-320) (-1098) 0) (f8 80 24 (-2784) 80 (-3936) (-2784) (-1138) (-40)) (f8 40 (-40) (-2072) (-2856) 80 (-2072) (-682) 40) (f8 120 40 (-40) (-1366) 0 (-838) 40 0) (f8 0 0 40 0 80 40 120 0)
private def m7 := f64 (f8 0 2883 2355 1923 1587 1347 1203 0) (f8 3555 2931 2403 1971 1635 1395 1251 1203) (f8 3699 3075 2547 2115 1779 1539 1395 1347) (f8 3939 3315 2787 2355 2019 1779 1635 1587) (f8 4275 3651 3123 2691 2355 2115 1971 1923) (f8 4707 4083 3555 3123 2787 2547 2403 2355) (f8 5235 4611 4083 3651 3315 3075 2931 0) (f8 0 0 4707 4275 3939 3699 3555 0)
private def m8 := f64 (f8 0 224 0 80 (-32) 80 (-3104) 0) (f8 16 112 0 80 80 (-32) (-224) (-3208)) (f8 (-1328) 16 112 0 112 64 (-112) (-224)) (f8 (-744) 80 112 112 (-448) 112 80 (-32)) (f8 136 80 0 0 112 0 80 (-32)) (f8 80 (-32) 80 0 0 80 (-112) (-1328)) (f8 (-2952) (-144) (-32) 80 80 (-32) (-800) 0) (f8 0 0 (-1328) (-744) (-744) 80 (-2998) 0)
private def m9 := f64 (f8 0 (-1636) (-80) 32 (-136) (-464) (-1728) 0) (f8 336 144 32 (-80) (-80) 32 144 (-1832)) (f8 144 32 (-80) 0 0 (-352) 32 (-464)) (f8 32 (-80) 0 (-1376) 0 0 (-80) (-136)) (f8 32 (-80) (-672) 0 (-1376) (-672) (-80) (-136)) (f8 144 32 (-352) (-112) 0 (-112) (-16) 96) (f8 336 144 32 (-80) (-80) 0 (-112) 0) (f8 0 0 (-80) 32 (-80) (-112) (-224) 0)
private def m10 := f64 (f8 0 (-2780) 120 0 0 (-1160) (-2872) 0) (f8 (-2690) (-120) (-40) 120 120 0 (-654) (-240)) (f8 120 0 120 (-24) 240 120 0 (-120)) (f8 (-608) 120 240 (-504) (-504) (-24) 120 0) (f8 80 120 (-24) (-504) (-504) (-24) 120 0) (f8 (-96) 24 120 (-24) 24 144 0 (-1160)) (f8 (-2720) (-96) 0 120 120 (-40) 80 0) (f8 0 0 120 80 (-608) 144 (-2766) 0)
private def m11 := f64 (f8 0 (-24) (-144) (-24) (-80) (-120) 0 0) (f8 (-1394) (-80) (-24) (-120) (-120) 0 96 216) (f8 120 (-24) (-144) (-776) 0 (-120) (-24) 40) (f8 0 (-120) (-24) 96 0 (-120) (-120) (-80)) (f8 0 (-120) (-776) (-1512) (-120) (-240) (-120) 0) (f8 120 0 (-120) (-240) (-120) (-120) 0 (-376)) (f8 240 120 0 (-120) (-120) 0 120 0) (f8 0 0 120 0 0 (-120) 0 0)
private def m12 := f64 (f8 0 21 0 (-55) 0 (-55) 0 0) (f8 131 76 55 0 (-55) (-110) (-55) (-110)) (f8 76 130 0 (-3643) (-3658) (-165) (-110) (-55)) (f8 131 185 (-3601) 0 (-55) (-3656) (-55) 0) (f8 186 240 185 130 0 (-55) 0 (-55)) (f8 131 185 130 75 130 75 55 0) (f8 186 130 (-1172) 20 75 55 0 0) (f8 0 0 130 75 130 75 55 0)
private def m13 := f64 (f8 0 (-110) (-130) (-185) (-130) (-185) (-131) 0) (f8 0 (-55) (-110) (-130) (-75) (-130) (-186) (-241)) (f8 (-55) (-1349) (-2861) (-3772) (-130) (-185) (-240) (-186)) (f8 0 (-55) (-75) (-130) (-185) (-3797) (-295) (-241)) (f8 (-55) 0 55 0 (-130) (-185) (-2052) (-186)) (f8 0 55 110 55 0 (-130) (-185) (-131)) (f8 55 0 55 0 (-55) (-110) (-131) 0) (f8 0 0 0 (-55) 0 (-55) (-76) 0)
private def a0 := f8 108 85 70 45 (-178) 15 0 (-23)
private def a1 := f8 38 15 0 (-15) (-30) (-55) (-70) (-93)
private def a2 := f8 41 25 1 (-15) (-31) (-47) (-71) (-87)
private def a3 := f8 (-168) (-152) (-136) (-88) (-72) 0 144 320
private def a4 := f8 66 82 (-59) (-510) 218 0 410 509
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,2,a1⟩,⟨15,(-7),8,a2⟩,⟨7,14,0,a3⟩,⟨39,0,4,a4⟩]
private def a5 := f8 (-216) (-128) (-96) (-72) (-40) 0 0 8
private def a6 := f8 (-40) (-8) (-8) 0 0 8 32 72
private def a7 := f8 8 (-4) 16 16 24 48 80 100
private def a8 := f8 (-192) (-192) (-184) (-184) (-176) (-152) (-120) (-80)
private def a9 := f8 (-40) (-32) (-32) (-24) 0 32 72 72
private def sx1 : List ChainStep := [⟨11,(-2),0,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,2,a9⟩]
private def a10 := f8 0 (-68) (-92) (-628) (-964) (-1100) (-1124) (-1148)
private def a11 := f8 (-53) (-29) 24 77 53 (-15) (-39) (-63)
private def a12 := f8 63 39 (-29) (-53) (-77) (-447) 0 53
private def a13 := f8 0 0 0 0 0 0 0 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 (-104) 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 6 6 6 6 6 6 6 6
private def sx2 : List ChainStep := [⟨27,7,0,a10⟩,⟨13,0,0,a11⟩,⟨41,0,6,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,6,a17⟩]
private def a18 := f8 (-96) (-206) (-312) (-404) (-404) (-308) (-212) (-96)
private def a19 := f8 308 202 96 0 0 96 192 312
private def a20 := f8 (-5188) (-5290) (-5400) (-5496) (-5760) (-5400) (-5280) (-5184)
private def a21 := f8 (-7873) (-7873) (-7873) (-7873) (-7873) (-7873) (-7873) (-7873)
private def a22 := f8 13165 13165 13165 13165 13165 13165 13165 13165
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,12,a20⟩,⟨6,7,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,0,a25⟩]
private def a26 := f8 212 144 48 0 0 18 90 144
private def a27 := f8 (-18) 0 (-434) (-860) (-212) (-212) (-140) (-68)
private def a28 := f8 1126 1126 1126 1102 1102 1126 1126 1126
private def a29 := f8 (-1168) (-1144) (-1168) (-1168) (-1168) (-1168) (-1160) (-1160)
private def a30 := f8 (-24) 0 (-24) (-24) (-24) (-24) (-16) (-16)
private def a31 := f8 22 22 6 6 6 6 6 30
private def sx4 : List ChainStep := [⟨17,5,0,a26⟩,⟨53,0,6,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,5,a31⟩]
private def a32 := f8 (-216) (-142) (-72) 0 4 (-66) (-136) (-224)
private def a33 := f8 882 812 742 672 0 746 818 888
private def a34 := f8 (-682) (-684) (-684) (-692) (-686) (-684) (-684) (-686)
private def a35 := f8 4 2 2 0 0 0 0 0
private def a36 := f8 2 4 2 2 0 0 0 0
private def a37 := f8 7039 7039 7037 7037 7035 7035 7035 7037
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,18,a33⟩,⟨8,5,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,0,a37⟩]
private def a38 := f8 387 211 56 3 0 56 53 50
private def a39 := f8 2511 2335 2180 2127 2124 2121 2118 2174
private def a40 := f8 (-2169) (-2169) (-2158) (-2166) (-2169) (-2177) (-2185) (-2169)
private def a41 := f8 (-209) (-217) (-225) (-321) (-281) (-225) (-227) (-209)
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,8,a39⟩,⟨9,7,0,a40⟩,⟨49,0,4,a41⟩]
private def a42 := f8 (-40) (-40) (-104) 0 0 (-104) 0 (-40)
private def a43 := f8 0 (-40) 0 (-40) (-40) 0 0 0
private def a44 := f8 40 40 40 40 40 40 40 40
private def a45 := f8 0 0 0 0 0 0 0 0
private def a46 := f8 0 0 0 0 0 0 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,10,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,10,a46⟩]
private def a47 := f8 (-48) 0 (-48) 0 0 (-48) 0 (-48)
private def a48 := f8 (-569) (-617) (-569) (-617) (-617) (-569) (-617) (-569)
private def a49 := f8 617 617 617 617 617 617 617 617
private def a50 := f8 0 0 0 0 0 0 0 (-88)
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,12,a48⟩,⟨12,0,0,a49⟩,⟨38,0,12,a50⟩]
private def a51 := f8 16 16 16 16 16 16 16 (-1048)
private def a52 := f8 0 0 0 0 0 0 0 (-248)
private def a53 := f8 0 0 0 0 0 0 0 0
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,16,a53⟩]
private def a54 := f8 0 0 0 0 0 0 0 0
private def a55 := f8 0 0 0 0 (-48) 0 0 (-152)
private def a56 := f8 18 18 18 18 18 18 10 18
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,18,a56⟩]
private def b0 := f8 (-93) (-78) (-55) (-38) (-23) 0 14 38
private def b1 := f8 0 14 38 53 69 93 107 131
private def b2 := f8 (-114) (-98) (-74) (-58) (-38) (-18) 2 22
private def b3 := f8 352 308 196 124 108 84 68 28
private def b4 := f8 392 280 200 (-886) (-886) (-301) 24 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,0,b1⟩,⟨15,7,8,b2⟩,⟨7,(-12),0,b3⟩,⟨39,0,4,b4⟩]
private def b5 := f8 (-45) (-53) (-53) (-61) (-69) (-77) (-77) (-269)
private def b6 := f8 45 45 37 45 45 37 37 29
private def b7 := f8 8 0 0 (-8) (-8) 0 (-8) (-8)
private def b8 := f8 16 16 8 0 0 0 8 0
private def b9 := f8 16 8 (-140) (-8) 0 (-8) 0 0
private def sy1 : List ChainStep := [⟨11,2,0,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,2,b9⟩]
private def b10 := f8 (-44) (-1588) (-10) (-1000) (-34) (-24) 0 (-36)
private def b11 := f8 34 10 20 44 44 0 (-36) (-72)
private def b12 := f8 (-504) (-540) (-584) (-620) (-644) (-644) (-620) (-610)
private def b13 := f8 600 600 600 600 600 600 600 600
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 0 0 0 0 0 (-104) 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 6 6 6 6 6 6 6 6
private def sy2 : List ChainStep := [⟨27,(-7),0,b10⟩,⟨13,0,0,b11⟩,⟨41,0,6,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,6,b17⟩]
private def b18 := f8 (-3336) (-3364) (-3548) (-3644) (-3644) (-3620) (-3524) (-3336)
private def b19 := f8 164 (-20) (-212) (-308) (-308) (-212) (-24) 0
private def b20 := f8 188 (-4) (-188) (-284) (-284) (-208) 0 24
private def b21 := f8 3468 3468 3468 3468 3468 3468 3468 3468
private def b22 := f8 (-106) 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 (-104) 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,12,b20⟩,⟨6,(-7),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 3490 3394 3340 3292 3292 3340 3436 3506
private def b27 := f8 150 96 0 (-48) (-48) (-230) 96 166
private def b28 := f8 (-3436) (-3436) (-3436) (-3436) (-3468) (-3436) (-3436) (-3436)
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def b31 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,7,0,b26⟩,⟨53,0,6,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,0,b31⟩]
private def b32 := f8 (-2215) (-2097) (-2025) (-1953) (-1855) (-2071) (-2143) (-2215)
private def b33 := f8 2215 2143 1927 1855 1927 2025 2097 2169
private def b34 := f8 0 0 0 0 0 0 0 0
private def b35 := f8 (-3041) (-3041) (-3041) (-3041) (-3041) (-3041) (-3041) (-3041)
private def b36 := f8 3041 3041 3041 3041 3041 3041 3041 3041
private def b37 := f8 6 6 6 6 6 6 6 6
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,18,b33⟩,⟨8,7,0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,6,b37⟩]
private def b38 := f8 858 933 821 741 741 821 815 815
private def b39 := f8 (-778) (-784) (-735) (-815) (-815) (-896) (-821) (-741)
private def b40 := f8 (-8) (-8) (-24) (-8) (-8) (-24) (-8) (-8)
private def b41 := f8 128 0 112 128 112 112 (-46) 144
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,8,b39⟩,⟨9,7,0,b40⟩,⟨49,0,4,b41⟩]
private def b42 := f8 (-40) 0 (-40) 0 0 (-40) (-40) (-40)
private def b43 := f8 0 0 0 (-40) (-40) 0 (-40) 0
private def b44 := f8 (-960) 40 40 40 40 40 40 (-960)
private def b45 := f8 (-2721) (-2721) (-2721) (-2721) (-2721) (-2721) (-2721) (-2721)
private def b46 := f8 (-2477) (-2477) (-2517) (-2477) (-2477) (-2477) (-2517) (-2477)
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,10,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,10,b46⟩]
private def b47 := f8 (-2177) (-2129) (-2313) (-2129) (-2129) (-2177) (-2223) (-2177)
private def b48 := f8 48 94 48 0 0 48 0 48
private def b49 := f8 (-4530) (-4530) (-4530) (-4530) (-4530) (-4530) (-4530) (-4530)
private def b50 := f8 0 0 0 0 0 0 0 (-88)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,12,b48⟩,⟨12,0,0,b49⟩,⟨38,0,12,b50⟩]
private def b51 := f8 0 (-48) 0 0 0 0 0 0
private def b52 := f8 0 0 0 0 0 0 0 0
private def b53 := f8 (-2789) (-2789) (-2789) (-2789) (-2789) (-2789) (-2789) (-2789)
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,16,b53⟩]
private def b54 := f8 0 0 0 0 0 0 0 0
private def b55 := f8 (-86) 18 18 18 18 18 18 18
private def b56 := f8 0 0 0 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,18,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m1 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => a7 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m3 s
  | 24 => m5 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => m7 s + a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => m12 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m2 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m4 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m6 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => m13 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 557386 := by decide +kernel
private lemma b2_12_ok : ∀ s : Fin 64, okS s = true → okP 11 s = true → m0 s - 4 * ((X s + (-2)) ^ 2 + (Y s + 2) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m1 s1 + m2 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m3 s1 + m4 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m5 s1 + m6 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m7 s - 12 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 1155 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m12 s1 + m13 s2 - 13 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -49 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -173 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -112 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 7041 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -209 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -10 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 7 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 16 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 112 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -5208 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -6659 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -2805 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 55) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 557386 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) - 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 0 := by
    have hb := b2_12_ok (q 11) (hokS 11 (by decide)) (hokP 11)
    have hsx : Sx q 12 = X (q 11) + (-2) := by rw [Sx_12, hq23, hq35, hq47, hq59, Xf_57, Xf_55, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + 2 := by rw [Sy_12, hq23, hq35, hq47, hq59, Yf_57, Yf_55, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m1 (q 14) + m2 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m3 (q 22) + m4 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m5 (q 24) + m6 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m7 (q 27) - 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 1155 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m8 (q 28) + m9 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m12 (q 31) + m13 (q 63) - 13 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ -49 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (2 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -173 := by
    convert chainVal_zero_le_dpList xq sx0 (-173) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (2 * Sx q 6 ^ 2) ≤ -112 := by
    convert chainVal_zero_le_dpList xq sx1 (-112) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_57, Xf_63, Xf_55, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_55]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (18 * Sx q 27 ^ 2) ≤ 7041 := by
    convert chainVal_zero_le_dpList xq sx5 7041 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_55]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ -209 := by
    convert chainVal_zero_le_dpList xq sx6 (-209) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList xq sx7 (-10) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy0 7 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (2 * Sy q 6 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy1 16 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_57, Yf_63, Yf_55, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (6 * Sy q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, hq35, Yf_55]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (18 * Sy q 27 ^ 2 + 6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_55]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 112 := by
    convert chainVal_zero_le_dpList yq sy6 112 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -5208 := by
    convert chainVal_zero_le_dpList yq sy7 (-5208) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ -6659 := by
    convert chainVal_zero_le_dpList yq sy8 (-6659) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ -2805 := by
    convert chainVal_zero_le_dpList yq sy9 (-2805) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11)) + (m1 (q 14) + m2 (q 44)) + (m3 (q 22) + m4 (q 45)) + (m5 (q 24) + m6 (q 49)) + (m7 (q 27)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (m12 (q 31) + m13 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m1 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (a7 (xq 17) + a26 (xq 17) + a35 (xq 17) + b7 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m3 (q 22)) + 0 + (m5 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (m7 (q 27) + a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (m12 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a43 (xq 43) + b43 (yq 43)) + (m2 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m4 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m6 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + 0 + (a56 (xq 56) + b56 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b20 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (m13 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 13 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 2 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 6 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2 + 18 * Sx q 27 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 6 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 18 * Sy q 27 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 36 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L0

namespace L1
private def U := f64 (f8 (-3832) (-3512) (-3412) (-2984) (-3352) (-1994) (-10092) 0) (f8 0 0 (-5104) 605 (-4976) 0 (-581) (-879)) (f8 (-5920) 1 (-5608) 1337 12189 0 (-3479) 19092) (f8 (-1895) 1 (-663) 0 (-3191) 27244 (-3088) 1608) (f8 (-2160) 0 0 19980 (-3832) 0 0 1152) (f8 (-3832) 1 (-3832) (-59) 1 (-2671) (-3832) 28420) (f8 (-4660) 0 (-2244) (-15) (-3832) 3460 0 25676) (f8 (-2060) (-2360) (-3832) 34692 (-3832) (-2255) 1 1739)
private def V := f64 (f8 0 15146 11568 10024 10024 11568 15189 0) (f8 15113 10048 7464 6312 6312 7464 10024 15269) (f8 11568 7464 5368 4472 4472 5368 7464 11568) (f8 10024 6312 4472 3960 3960 4472 6312 10024) (f8 10024 6312 4472 3960 3960 4472 6312 10024) (f8 11568 7464 5368 4472 4472 5368 7464 11618) (f8 0 10064 7464 6312 6312 7464 10040 15190) (f8 0 0 11568 10024 10024 11568 15175 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-199) (-167) (-128) (-128) (-160) (-128) 0) (f8 (-199) (-167) (-192) (-895) (-895) (-559) (-143) (-143)) (f8 (-167) (-135) (-1439) (-2031) (-32) (-1439) (-143) (-175)) (f8 (-111) (-895) (-2031) (-96) 0 (-2031) (-895) (-143)) (f8 (-143) (-111) (-2031) 0 96 1 (-95) (-127)) (f8 (-175) (-143) (-111) (-2031) (-2031) (-47) (-127) (-249)) (f8 0 (-162) (-559) (-98) (-111) (-143) (-159) (-191)) (f8 0 0 (-162) (-130) (-143) (-175) (-191) 0)
private def m1 := f64 (f8 0 (-1) (-17) (-49) (-62) (-30) 2 0) (f8 (-1) (-81) (-128) (-160) (-128) (-1399) (-312) (-71)) (f8 (-33) (-129) (-224) (-3878) (-3878) (-2950) (-49) (-17)) (f8 (-65) (-161) (-256) (-288) (-5189) (-160) (-2070) (-296)) (f8 (-49) (-129) (-3877) (-5189) (-160) (-128) (-49) (-81)) (f8 (-17) (-49) (-128) (-160) (-3878) (-32) (-57) (-67)) (f8 0 (-49) (-96) (-128) (-2071) 0 (-328) 7) (f8 0 0 (-32) (-64) (-64) (-32) 7 0)
private def m2 := f64 (f8 0 32 120 (-1144) (-1144) (-1824) 208 0) (f8 (-3642) (-1169) (-312) 0 0 32 (-1144) 208) (f8 (-1824) 32 120 88 88 56 (-312) (-1824)) (f8 (-1144) 0 88 (-264) 0 88 (-24) (-1144)) (f8 (-88) 0 88 (-264) 88 88 (-24) (-112)) (f8 (-1824) 32 120 88 88 120 (-312) (-1874)) (f8 0 (-56) 32 0 0 (-144) (-1160) (-3718)) (f8 0 0 (-56) (-1144) (-1144) (-1824) (-320) 0)
private def m3 := f64 (f8 0 320 176 88 88 56 144 0) (f8 320 (-377) (-32) 0 0 (-32) 0 0) (f8 200 (-32) (-120) (-400) (-88) (-120) (-32) 0) (f8 112 0 (-400) (-1008) 0 (-400) 0 88) (f8 112 0 (-400) 0 0 (-88) 0 (-352)) (f8 (-776) (-32) (-56) (-88) (-400) (-120) (-32) (-826)) (f8 0 (-120) (-32) 0 0 (-32) 56 (-2158)) (f8 0 0 (-120) 88 (-352) (-120) (-32) 0)
private def m4 := f64 (f8 0 (-560) (-480) (-400) (-480) (-480) (-400) 0) (f8 (-400) (-480) (-400) (-320) (-400) (-400) (-528) (-400)) (f8 (-382) (-302) (-256) (-176) (-256) (-176) (-400) (-856)) (f8 (-462) (-382) (-302) (-96) (-1760) (-288) (-464) (-528)) (f8 (-382) (-302) (-1056) (-368) (-448) (-368) (-448) (-528)) (f8 (-462) (-382) (-736) (-416) (-400) (-320) (-400) (-906)) (f8 0 (-480) (-400) (-400) (-320) (-400) (-480) (-400)) (f8 0 0 (-480) (-480) (-400) (-480) (-2032) 0)
private def m5 := f64 (f8 0 560 480 400 480 480 560 0) (f8 400 480 400 320 400 (-400) 462 542) (f8 480 400 320 400 416 (-1624) (-370) 462) (f8 528 448 (-2384) 448 (-3496) (-2384) (-874) 382) (f8 528 336 256 (-3410) (-3354) (-2242) 382 462) (f8 480 256 (-1624) 256 (-2352) (-1624) 302 382) (f8 0 336 256 336 256 336 382 400) (f8 0 0 480 480 400 480 560 0)
private def m6 := f64 (f8 0 3475 2947 2515 2179 1939 1795 0) (f8 4147 3523 2995 2563 2227 1987 1843 1795) (f8 4291 3667 3139 2707 2371 2131 1987 1939) (f8 4531 3907 3379 2947 2611 2371 2227 2179) (f8 4867 4243 3715 3283 2947 2707 2563 2515) (f8 5299 4675 4147 3715 3379 3139 2995 2947) (f8 0 5203 4675 4243 3907 3667 3523 3475) (f8 0 0 5299 4867 4531 4291 4147 0)
private def m7 := f64 (f8 0 (-416) (-304) (-832) (-112) (-224) (-112) 0) (f8 (-192) (-857) (-192) 0 0 (-112) (-832) (-112)) (f8 0 (-112) 0 112 112 0 (-192) (-224)) (f8 (-832) 0 112 448 (-528) 112 0 (-112)) (f8 64 0 112 224 112 112 0 0) (f8 (-272) (-160) 0 112 (-80) 0 (-112) (-1466)) (f8 0 (-272) (-112) 0 0 (-64) (-848) (-288)) (f8 0 0 0 (-112) (-112) 0 (-64) 0)
private def m8 := f64 (f8 0 64 0 112 112 0 (-1581) 0) (f8 288 176 64 0 0 112 224 384) (f8 (-392) 112 0 0 (-592) (-272) 112 (-392)) (f8 0 0 (-592) (-112) (-1296) (-592) 0 (-64)) (f8 112 0 (-112) (-1296) (-448) (-592) 0 48) (f8 224 112 (-272) (-224) (-336) (-272) 112 (-442)) (f8 0 224 112 0 0 112 (-80) (-1582)) (f8 0 0 224 112 112 224 416 0)
private def m9 := f64 (f8 0 (-400) (-1288) (-120) (-736) 0 (-2925) 0) (f8 (-160) (-280) (-160) 0 0 (-120) 0 (-3005)) (f8 0 (-120) 0 120 (-144) 0 (-120) 0) (f8 (-120) 0 120 360 360 (-144) 0 (-736)) (f8 (-120) 0 (-144) (-624) 0 120 0 (-120)) (f8 0 (-120) 0 (-120) (-120) 0 (-120) (-240)) (f8 0 (-240) (-120) 0 0 (-120) (-752) (-2926)) (f8 0 0 (-1288) (-120) (-120) (-1288) (-120) 0)
private def m10 := f64 (f8 0 120 240 120 120 240 360 0) (f8 (-1314) 240 120 0 0 120 240 (-1469)) (f8 240 120 0 120 120 0 120 0) (f8 120 0 (-656) (-1392) (-1392) (-120) 0 120) (f8 120 0 (-656) (-1392) (-360) (-240) 0 120) (f8 0 120 (-120) (-240) (-240) (-120) 120 (-314)) (f8 0 0 120 0 0 120 240 120) (f8 0 0 0 120 120 240 400 0)
private def m11 := f64 (f8 0 (-16) (-20) (-16) (-20) (-24) (-20) 0) (f8 0 (-12) (-16) (-12) (-16) (-20) (-16) (-4)) (f8 (-4) (-8) (-12) (-8) (-12) (-8) (-4) 8) (f8 (-8) (-12) (-8) (-4969) (-8) (-4) (-8) (-4)) (f8 (-20) (-16) (-3662) (-8) (-12) (-8) (-1910) (-8)) (f8 (-24) (-20) (-8) (-4) (-8) (-4) (-8) (-12)) (f8 0 (-16) (-4) 0 (-1924) 0 (-12) (-16)) (f8 0 0 8 4 0 4 (-8) 0)
private def m12 := f64 (f8 0 0 (-4) 0 (-4) (-8) (-4) 0) (f8 16 4 0 4 0 (-4) 0 12) (f8 12 8 4 8 4 8 12 24) (f8 8 12 8 12 8 12 16 12) (f8 (-4) 0 4 (-4910) 12 8 12 8) (f8 (-8) (-4) 8 12 8 12 (-1250) 4) (f8 0 0 12 16 (-1870) 16 4 0) (f8 0 0 24 20 16 20 8 0)
private def a0 := f8 14 10 5 1 0 (-5) (-9) (-14)
private def a1 := f8 (-307) (-311) (-316) (-321) (-325) (-326) (-330) (-335)
private def a2 := f8 1184 480 785 631 566 529 464 448
private def a3 := f8 (-111) (-95) (-79) (-48) 0 70 192 262
private def a4 := f8 667 683 448 (-8) 0 858 970 1040
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,15,a1⟩,⟨15,(-7),8,a2⟩,⟨7,14,0,a3⟩,⟨39,0,4,a4⟩]
private def a5 := f8 (-168) 80 8 (-48) (-66) (-42) (-18) (-168)
private def a6 := f8 (-46) (-22) (-8) (-16) (-16) (-8) 0 14
private def a7 := f8 (-38) (-46) (-46) (-38) (-24) 0 8 0
private def a8 := f8 92 92 84 92 100 114 138 138
private def a9 := f8 24 0 (-8) 0 22 46 70 62
private def sx1 : List ChainStep := [⟨11,(-2),4,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,2,a9⟩]
private def a10 := f8 36 0 (-36) (-60) (-84) (-120) (-1601) (-180)
private def a11 := f8 (-132) (-108) (-84) (-28) (-64) (-100) (-124) (-148)
private def a12 := f8 96 72 36 0 (-24) 0 56 80
private def a13 := f8 16 16 16 16 16 16 16 16
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,7,0,a10⟩,⟨13,0,0,a11⟩,⟨41,0,6,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,6,a17⟩]
private def a18 := f8 (-12117) (-12260) (-12393) (-12417) (-12417) (-12393) (-12276) (-12117)
private def a19 := f8 3616 3553 2818 3297 2230 2796 3474 3596
private def a20 := f8 3540 3380 3276 3221 3221 3225 3459 3520
private def a21 := f8 4620 5292 5292 5292 5292 5292 5292 4412
private def a22 := f8 0 0 (-132) 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 (-880) 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,12,a20⟩,⟨6,7,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,0,a25⟩]
private def a26 := f8 8 0 (-48) (-98) (-146) (-146) (-98) (-19)
private def a27 := f8 146 96 48 0 (-8) (-8) 40 135
private def a28 := f8 6 6 5 (-27) (-27) 4 4 4
private def a29 := f8 2 2 1 0 0 0 0 0
private def a30 := f8 0 0 (-1) (-2) (-2) (-2) (-2) (-2)
private def a31 := f8 8 8 6 6 6 6 6 6
private def sx4 : List ChainStep := [⟨17,5,0,a26⟩,⟨53,0,6,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,5,a31⟩]
private def a32 := f8 (-167) (-95) (-23) 193 84 (-25) (-109) (-180)
private def a33 := f8 0 (-84) (-193) (-905) (-373) (-301) (-85) (-13)
private def a34 := f8 179 180 180 180 180 181 182 183
private def a35 := f8 (-1694) (-1694) (-1694) (-1694) (-1692) (-1691) (-1716) (-1690)
private def a36 := f8 1689 1690 1690 1690 1690 1691 1692 1694
private def a37 := f8 (-3) (-2) (-2) (-2) (-2) (-1) 0 1
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,18,a33⟩,⟨8,5,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,0,a37⟩]
private def a38 := f8 366 190 31 (-18) (-25) 0 (-8) 7
private def a39 := f8 385 209 49 1 (-7) 8 0 25
private def a40 := f8 16 16 32 24 16 8 0 16
private def a41 := f8 16 8 0 (-8) (-150) 0 0 16
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,8,a39⟩,⟨9,7,0,a40⟩,⟨49,0,4,a41⟩]
private def a42 := f8 (-40) 0 (-40) 0 0 (-40) 0 (-40)
private def a43 := f8 0 (-40) 0 (-40) (-40) 0 (-40) 0
private def a44 := f8 (-968) 40 40 40 40 40 40 40
private def a45 := f8 0 0 0 0 0 0 0 0
private def a46 := f8 0 0 0 0 0 0 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,10,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,10,a46⟩]
private def a47 := f8 (-1624) (-1576) (-1624) (-1576) (-1576) (-1624) (-1576) (-1624)
private def a48 := f8 48 (-33) 48 0 0 48 0 48
private def a49 := f8 1576 1576 1576 1576 1576 1576 1576 1576
private def a50 := f8 (-96) 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,12,a48⟩,⟨12,0,0,a49⟩,⟨38,0,12,a50⟩]
private def a51 := f8 1496 2520 2568 2568 2568 2568 2568 2568
private def a52 := f8 (-2568) (-2568) (-2568) (-2568) (-2568) (-2568) (-2568) (-2568)
private def a53 := f8 16 16 16 16 16 16 16 (-80)
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,16,a53⟩]
private def a54 := f8 1484 2364 2364 2364 2364 2364 2364 2364
private def a55 := f8 (-2364) (-2364) (-2364) (-2364) (-2412) (-2364) (-2364) (-2524)
private def a56 := f8 18 18 18 18 18 18 18 18
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,18,a56⟩]
private def b0 := f8 (-155) (-166) (-178) (-151) (-162) (-174) (-185) (-197)
private def b1 := f8 19 7 (-4) (-15) (-27) 0 (-11) (-23)
private def b2 := f8 (-81) (-49) 0 32 81 129 178 210
private def b3 := f8 (-1801) (-1809) (-1817) (-1865) (-1912) (-1928) (-1928) (-1976)
private def b4 := f8 212 (-45) (-562) 111 (-1002) 16 0 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,15,b1⟩,⟨15,7,8,b2⟩,⟨7,(-12),0,b3⟩,⟨39,0,4,b4⟩]
private def b5 := f8 50 (-43) 176 40 317 176 72 0
private def b6 := f8 (-114) (-90) (-76) (-84) (-76) (-57) (-33) (-114)
private def b7 := f8 71 95 119 111 (-19) 133 0 176
private def b8 := f8 (-105) (-86) (-94) (-86) (-72) (-48) (-24) (-5)
private def b9 := f8 (-81) (-57) (-429) (-72) (-724) (-329) 0 24
private def sy1 : List ChainStep := [⟨11,(-12),4,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,2,b9⟩]
private def b10 := f8 (-65) (-1637) (-1211) (-1075) (-69) (-41) 0 (-44)
private def b11 := f8 (-1216) (-1240) (-1216) (-1176) (-1148) (-1192) (-1216) (-1260)
private def b12 := f8 1115 1071 1047 1003 979 452 1031 1072
private def b13 := f8 (-36) 568 568 568 568 568 568 476
private def b14 := f8 (-92) (-92) (-92) (-92) (-92) (-115) (-92) (-92)
private def b15 := f8 (-1724) (-1724) (-1724) (-1724) (-1724) (-1724) (-1724) (-1724)
private def b16 := f8 1416 1416 1416 1416 1416 1416 1416 1416
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),0,b10⟩,⟨13,0,0,b11⟩,⟨41,0,6,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,6,b17⟩]
private def b18 := f8 96 (-12) (-108) (-204) (-204) (-157) (-61) 96
private def b19 := f8 288 192 0 (-96) (-96) 0 131 204
private def b20 := f8 (-960) (-1152) (-1248) (-1344) (-1344) (-1248) (-1091) (-1044)
private def b21 := f8 972 972 972 972 972 972 972 972
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,12,b20⟩,⟨6,(-7),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 289 146 49 0 0 48 48 69
private def b27 := f8 220 77 (-20) (-69) (-69) (-48) (-48) 0
private def b28 := f8 0 0 (-1) (-33) (-2) (-1) 0 (-1)
private def b29 := f8 6 6 5 4 4 4 5 5
private def b30 := f8 (-1) (-2) (-3) (-3) (-3) (-3) (-2) (-3)
private def b31 := f8 2 2 1 0 0 0 1 1
private def sy4 : List ChainStep := [⟨17,(-7),0,b26⟩,⟨53,0,6,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,0,b31⟩]
private def b32 := f8 (-213) (-98) (-26) 88 16 (-56) (-72) (-215)
private def b33 := f8 72 0 (-16) (-88) (-160) (-88) 26 98
private def b34 := f8 (-2617) (-2617) (-2617) (-2617) (-2617) (-2617) (-2617) (-2664)
private def b35 := f8 2631 2631 2631 2618 2618 2618 2618 2618
private def b36 := f8 70 47 0 0 0 0 0 (-13)
private def b37 := f8 70 70 23 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,18,b33⟩,⟨8,(-7),0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,5,b37⟩]
private def b38 := f8 87 64 80 0 0 80 57 57
private def b39 := f8 1575 1639 1639 1575 1575 1061 1552 1632
private def b40 := f8 (-1640) (-1656) (-1656) (-1640) (-1640) (-1656) (-1640) (-1640)
private def b41 := f8 16 0 0 16 (-40) 0 (-22) 64
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,8,b39⟩,⟨9,7,0,b40⟩,⟨49,0,4,b41⟩]
private def b42 := f8 (-1724) (-1748) (-1724) (-1684) (-1684) (-1724) (-1724) (-1724)
private def b43 := f8 (-25) (-25) (-25) (-65) (-65) (-25) 0 (-25)
private def b44 := f8 1748 1748 1748 1748 1748 1748 1748 1748
private def b45 := f8 0 0 0 0 0 0 0 0
private def b46 := f8 (-1924) (-1924) (-1924) (-1924) (-1924) (-1956) (-1924) (-1924)
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,10,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,10,b46⟩]
private def b47 := f8 (-48) (-73) (-48) 0 0 (-176) (-48) (-48)
private def b48 := f8 0 0 0 (-48) (-48) 0 25 0
private def b49 := f8 48 48 48 48 48 48 48 48
private def b50 := f8 (-2228) (-2228) (-2228) (-2228) (-2228) (-2228) (-2228) (-2228)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,12,b48⟩,⟨12,0,0,b49⟩,⟨38,0,12,b50⟩]
private def b51 := f8 (-1072) (-48) 0 0 0 0 0 0
private def b52 := f8 0 0 0 0 0 0 0 0
private def b53 := f8 0 0 0 0 0 0 0 (-96)
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,16,b53⟩]
private def b54 := f8 (-880) 0 0 0 0 0 0 (-880)
private def b55 := f8 (-112) 0 0 0 0 0 0 (-112)
private def b56 := f8 18 18 18 18 18 18 18 18
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,18,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => a5 (xIdx s) + b5 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => a7 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m2 s
  | 24 => m4 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => m6 s + a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m7 s
  | 30 => m9 s
  | 31 => m11 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m1 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m3 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m5 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m8 s
  | 61 => m10 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => m12 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 554669 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -192 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m4 s1 + m5 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m6 s - 12 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 1747 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m7 s1 + m8 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m9 s1 + m10 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m11 s1 + m12 s2 - 1 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 684 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 62 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 8 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 32 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -10 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -2186 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -127 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -1934 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -2228 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -16 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 554669 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ -192 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m2 (q 22) + m3 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m4 (q 24) + m5 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m6 (q 27) - 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 1747 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m7 (q 28) + m8 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m9 (q 30) + m10 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m11 (q 31) + m12 (q 63) - 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 0 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (15 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 684 := by
    convert chainVal_zero_le_dpList xq sx0 684 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 62 := by
    convert chainVal_zero_le_dpList xq sx1 62 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_57, Xf_63, Xf_48, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList xq sx2 (-6) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_48]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (18 * Sx q 27 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx5 8 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_48]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList xq sx6 32 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList xq sx7 (-10) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -2186 := by
    convert chainVal_zero_le_dpList yq sy0 (-2186) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ -127 := by
    convert chainVal_zero_le_dpList yq sy1 (-127) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_57, Yf_63, Yf_48, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList yq sy2 (-6) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (6 * Sy q 18 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy4 3 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, hq35, Yf_48]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (18 * Sy q 27 ^ 2 + 5 * Sy q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_48]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -1934 := by
    convert chainVal_zero_le_dpList yq sy7 (-1934) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ -2228 := by
    convert chainVal_zero_le_dpList yq sy8 (-2228) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList yq sy9 (-16) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 24) + m5 (q 49)) + (m6 (q 27)) + (m7 (q 28) + m8 (q 57)) + (m9 (q 30) + m10 (q 61)) + (m11 (q 31) + m12 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (a5 (xq 11) + b5 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (a7 (xq 17) + a26 (xq 17) + a35 (xq 17) + b7 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m2 (q 22)) + 0 + (m4 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (m6 (q 27) + a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m7 (q 28)) + 0 + (m9 (q 30)) + (m11 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a43 (xq 43) + b43 (yq 43)) + (m1 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m5 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + 0 + (a56 (xq 56) + b56 (yq 56)) + (m8 (q 57)) + 0 + 0 + 0 + (m10 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b20 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (m12 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 15 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2 + 18 * Sx q 27 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 18 * Sy q 27 ^ 2 + 5 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 36 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L1

namespace L2
private def U := f64 (f8 (-8470) (-7830) (-7630) (-6774) (-7510) (-4990) (-1) (-5696)) (f8 (-7100) (-4053) (-7518) 220 0 956 (-2317) (-1209)) (f8 (-13452) 9924 (-12828) 1883 0 (-4173) (-7877) 38184) (f8 (-5397) (-4054) 143 1 (-7861) 54488 (-7221) 2120) (f8 (-5146) 0 (-4253) 1 (-8470) 0 (-5166) 1) (f8 (-8470) 0 (-8470) (-1053) 0 (-6037) (-8470) 56840) (f8 (-7306) (-115) 0 (-550) (-8470) 7524 0 51352) (f8 (-4926) (-4853) (-8470) 69384 (-8470) (-5077) 1 2043)
private def V := f64 (f8 0 31075 23942 20854 20854 23942 31399 0) (f8 31075 20854 15734 13430 13430 15734 20870 31576) (f8 23942 15734 11542 9750 9750 11542 15734 23942) (f8 20854 13430 9750 8726 8726 9750 13430 20854) (f8 20854 13430 9750 8726 8726 9750 13430 20854) (f8 23942 15734 11542 9750 9750 11542 15734 23942) (f8 31170 20931 15734 13430 13430 15734 20966 31187) (f8 0 0 23942 20854 20854 23942 31209 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 35 && s.val == 48) && !(i.val == 35 && s.val == 55)
private def m0 := f64 (f8 0 (-219) 192 128 128 192 (-543) 0) (f8 319 128 0 (-64) (-64) 0 128 (-720)) (f8 192 0 (-4208) (-5772) (-5772) (-4208) 0 192) (f8 128 (-64) (-5773) (-255) (-255) (-192) (-64) 128) (f8 128 (-64) (-192) (-255) (-255) (-192) (-64) 128) (f8 192 0 (-128) (-192) (-192) (-128) 0 192) (f8 319 128 0 (-2729) (-2729) 0 128 (-331)) (f8 0 0 192 128 (-77) 192 (-353) 0)
private def m1 := f64 (f8 0 319 128 0 (-64) (-64) 0 0) (f8 383 128 (-5725) (-192) (-255) (-255) (-192) (-255)) (f8 128 0 (-192) (-10509) (-383) (-383) (-5754) (-383)) (f8 (-64) (-192) (-255) (-383) (-447) (-12428) (-383) (-447)) (f8 (-192) (-319) (-383) (-383) (-447) (-12331) (-383) (-447)) (f8 (-255) (-383) (-447) (-447) (-383) (-383) (-319) (-383)) (f8 0 (-383) (-447) (-447) (-383) (-255) (-2520) 0) (f8 0 0 (-383) (-383) (-319) (-192) 0 0)
private def m2 := f64 (f8 0 22 (-48) 114 111 47 (-1554) 0) (f8 0 64 114 (-1440) 175 111 47 (-17)) (f8 50 114 (-2528) (-3712) (-3712) (-2528) (-17) 0) (f8 114 178 370 (-5664) 175 (-3712) (-1440) 64) (f8 114 178 (-3712) (-5664) (-5664) 114 (-1440) 114) (f8 50 114 (-2528) (-3712) 114 50 (-768) (-48)) (f8 (-14) 50 (-14) 50 (-1440) (-14) (-48) (-1342)) (f8 0 0 50 64 114 (-48) (-112) 0)
private def m3 := f64 (f8 0 112 (-50) (-114) (-64) (-50) 14 0) (f8 112 (-610) 14 (-50) (-4130) 14 (-627) 14) (f8 (-50) (-2786) (-50) (-7746) (-50) (-114) (-114) (-50)) (f8 (-114) (-50) (-114) (-10370) (-242) (-306) (-242) (-114)) (f8 (-64) 0 (-111) (-175) (-306) (-7746) (-306) (-114)) (f8 0 17 (-47) (-111) (-242) (-306) (-2786) (-50)) (f8 17 (-47) (-111) (-175) (-111) (-114) (-64) 0) (f8 0 0 (-47) (-111) (-114) (-50) (-22) 0)
private def m4 := f64 (f8 0 (-7214) (-3536) (-112) 176 352 (-7538) 0) (f8 (-7214) (-2176) (-112) 64 112 176 (-2193) 176) (f8 112 (-512) 352 288 288 352 176 (-3536)) (f8 (-64) 112 288 (-416) (-416) 288 64 (-112)) (f8 (-64) 112 288 0 (-416) 288 64 (-2176)) (f8 112 176 224 288 288 352 176 0) (f8 528 224 (-512) 112 64 (-512) 0 0) (f8 0 0 224 (-2176) (-2176) (-3536) (-7348) 0)
private def m5 := f64 (f8 0 (-4318) 288 112 (-816) (-224) (-4642) 0) (f8 (-4318) 0 (-176) (-112) (-112) (-48) (-352) (-528)) (f8 (-1664) (-176) (-352) (-912) (-912) (-224) (-176) (-352)) (f8 112 (-112) (-288) (-2128) (-2128) (-912) (-112) 64) (f8 112 (-112) (-912) (-112) (-112) (-912) (-112) 64) (f8 0 (-176) (-352) (-912) (-288) (-352) (-176) (-1664)) (f8 (-4413) 0 (-176) (-112) (-112) (-176) 0 64) (f8 0 0 (-1664) (-176) (-816) 288 (-4452) 0)
private def m6 := f64 (f8 0 (-320) (-160) 0 0 (-160) 0 0) (f8 (-3182) (-160) 0 (-94) 66 0 (-273) (-3682)) (f8 (-94) 66 226 (-1312) 0 (-672) 0 (-160)) (f8 66 226 480 (-2720) (-2720) 0 (-96) (-256)) (f8 96 160 (-1312) (-2720) 160 (-1312) (-128) (-256)) (f8 (-64) 0 (-160) 0 64 160 0 (-160)) (f8 96 120 0 (-96) (-96) 0 (-160) (-320)) (f8 0 0 (-160) (-256) (-256) (-160) (-320) 0)
private def m7 := f64 (f8 0 320 160 256 256 160 40 0) (f8 320 160 0 96 96 0 (-120) (-96)) (f8 160 0 (-160) (-5616) (-5584) 160 0 64) (f8 256 (-2608) 0 (-7920) (-7888) (-5584) (-160) (-96)) (f8 256 (-2498) 0 (-7810) (-320) (-5474) (-320) (-66)) (f8 160 0 160 0 (-5584) (-4048) (-1616) 94) (f8 320 160 0 (-66) 94 (-1298) 94 (-240)) (f8 0 0 160 0 0 160 320 0)
private def m8 := f64 (f8 0 5906 4850 3986 3314 2834 2546 0) (f8 7250 6002 4946 4082 3410 2930 2642 2546) (f8 7538 6290 5234 4370 3698 3218 2930 2834) (f8 8018 6770 5714 4850 4178 3698 3410 3314) (f8 8690 7442 6386 5522 4850 4370 4082 3986) (f8 9554 8306 7250 6386 5714 5234 4946 4850) (f8 10610 9362 8306 7442 6770 6290 6002 5906) (f8 0 0 9554 8690 8018 7538 7250 0)
private def m9 := f64 (f8 0 (-5454) (-2160) 576 800 (-2160) (-5778) 0) (f8 (-5454) (-992) 448 672 672 448 (-1009) (-5954)) (f8 (-2160) 448 672 512 512 672 448 576) (f8 800 672 512 (-384) 896 896 672 800) (f8 544 672 896 1568 1568 896 672 800) (f8 320 544 768 896 896 672 288 224) (f8 (-5549) (-1070) 544 672 672 448 224 (-5566)) (f8 0 0 768 672 (-992) (-2160) (-5588) 0)
private def m10 := f64 (f8 0 (-3726) (-224) (-448) (-672) (-768) (-4050) 0) (f8 0 (-224) (-448) (-672) (-672) (-544) (-320) (-96)) (f8 (-576) (-448) (-1120) (-1344) (-1856) (-1216) (-544) (-320)) (f8 (-800) (-672) (-1344) (-3264) (-3264) (-1344) (-672) (-800)) (f8 (-800) (-672) (-1856) (-1344) (-3264) (-1856) (-672) (-800)) (f8 (-576) (-448) (-672) (-672) (-1856) (-1216) (-448) (-1456)) (f8 (-3821) (-224) (-448) (-672) (-672) (-448) (-912) (-3838)) (f8 0 0 (-576) (-800) (-576) (-1456) 0 0)
private def m11 := f64 (f8 0 480 0 0 (-1232) (-240) (-5826) 0) (f8 480 0 0 240 240 0 (-1249) (-480)) (f8 240 48 240 (-48) (-48) 144 0 (-2336)) (f8 0 240 240 (-48) (-1008) (-48) 240 (-1232)) (f8 0 240 0 (-240) (-48) 192 240 0) (f8 193 0 240 0 240 240 0 (-2336)) (f8 433 (-1310) 48 240 240 0 (-240) 0) (f8 0 0 (-64) 176 0 (-240) 0 0)
private def m12 := f64 (f8 0 0 240 (-176) (-176) 64 (-3234) 0) (f8 (-2910) 240 0 (-240) (-240) (-48) (-193) (-433)) (f8 240 (-48) (-848) (-1552) (-1552) (-240) 0 (-193)) (f8 0 (-240) (-1552) (-3024) 240 (-1552) (-240) 0) (f8 (-176) (-240) (-1552) 288 0 (-1552) (-240) 0) (f8 240 0 (-848) (-1552) 0 (-240) (-48) (-240)) (f8 480 (-254) 0 (-240) (-240) 0 (-240) (-3022)) (f8 0 0 240 0 0 (-240) (-3044) 0)
private def m13 := f64 (f8 0 (-14) (-28) (-14) (-28) (-42) (-28) 0) (f8 42 0 (-14) (-3662) (-14) (-28) (-14) 28) (f8 28 14 0 (-7129) 0 14 28 70) (f8 14 0 (-14) 0 14 (-7206) (-3698) 28) (f8 0 (-14) 0 14 28 (-7233) (-3725) 14) (f8 (-14) 0 14 28 42 28 14 28) (f8 0 14 56 70 56 42 28 14) (f8 0 0 98 84 70 84 42 0)
private def m14 := f64 (f8 0 (-70) (-84) (-70) (-84) (-98) (-84) 0) (f8 (-14) (-56) (-70) (-56) (-70) (-84) (-70) (-28)) (f8 (-28) (-14) (-28) (-7473) (-56) (-42) (-28) 14) (f8 (-14) 0 (-14) (-28) (-14) 0 14 0) (f8 (-56) (-42) 0 (-14) 0 14 0 (-14)) (f8 (-70) (-2606) (-5562) (-7515) 14 0 (-14) (-28)) (f8 (-56) (-42) 0 14 28 14 (-28) (-42)) (f8 0 0 42 28 14 28 (-14) 0)
private def a0 := f8 (-35) (-99) (-119) (-183) (-156) (-77) (-141) (-161)
private def a1 := f8 84 20 0 (-64) (-37) 42 (-22) (-42)
private def a2 := f8 531 423 391 282 173 77 (-32) (-64)
private def a3 := f8 141 173 205 288 371 544 768 967
private def a4 := f8 214 246 278 362 (-903) 0 842 963
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,11,a1⟩,⟨15,(-7),16,a2⟩,⟨7,14,0,a3⟩,⟨39,0,8,a4⟩]
private def a5 := f8 5 0 4 1 0 4 0 5
private def a6 := f8 (-7) (-11) (-8) (-11) (-12) (-8) (-11) (-7)
private def a7 := f8 0 4 0 0 0 0 4 0
private def a8 := f8 0 (-4) 0 (-4) (-4) 0 (-4) 0
private def a9 := f8 0 4 0 (-2167) 0 0 4 0
private def a10 := f8 (-4) 0 (-4) (-1257) (-4) (-4) 0 (-4)
private def sx1 : List ChainStep := [⟨11,(-7),0,a5⟩,⟨35,0,0,a6⟩,⟨5,7,0,a7⟩,⟨17,0,0,a8⟩,⟨41,0,0,a9⟩,⟨53,0,4,a10⟩]
private def a11 := f8 94 0 (-48) (-142) (-113) (-2064) (-3006) (-255)
private def a12 := f8 (-142) (-94) (-65) (-30) (-30) (-124) (-172) (-142)
private def a13 := f8 0 30 (-65) (-113) (-126) (-78) (-48) 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 48 48 48 48 48 48 48 48
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 (-192) 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,7,0,a11⟩,⟨13,0,0,a12⟩,⟨41,0,12,a13⟩,⟨6,0,0,a14⟩,⟨20,0,0,a15⟩,⟨34,0,0,a16⟩,⟨48,0,0,a17⟩,⟨62,0,12,a18⟩]
private def a19 := f8 (-662) (-910) (-1110) (-1302) (-1302) (-1149) (-957) (-662)
private def a20 := f8 350 0 (-1343) (-392) (-392) (-200) 95 248
private def a21 := f8 666 466 0 (-76) (-76) 0 370 564
private def a22 := f8 (-1348) 412 412 412 412 412 412 412
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 (-34) 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a19⟩,⟨41,0,0,a20⟩,⟨62,0,24,a21⟩,⟨6,7,0,a22⟩,⟨13,0,0,a23⟩,⟨27,0,0,a24⟩,⟨34,0,0,a25⟩,⟨48,0,0,a26⟩]
private def a27 := f8 (-8548) (-8990) (-8836) (-8932) (-9028) (-8836) (-8659) (-8548)
private def a28 := f8 8644 8533 8356 8260 8164 8356 8533 8725
private def a29 := f8 (-1056) (-1152) (-1344) (-1440) (-1536) (-1344) (-1152) (-975)
private def a30 := f8 1275 1275 1275 1275 1211 1275 1275 1275
private def a31 := f8 (-2557) (-2557) (-2557) (-2557) (-2557) (-2557) (-2557) (-2557)
private def a32 := f8 2557 2557 2557 2557 2557 2557 2557 2557
private def a33 := f8 12 12 12 (-632) 12 12 12 12
private def sx4 : List ChainStep := [⟨17,0,0,a27⟩,⟨35,0,0,a28⟩,⟨53,0,12,a29⟩,⟨8,0,0,a30⟩,⟨26,0,0,a31⟩,⟨44,0,0,a32⟩,⟨62,0,12,a33⟩]
private def a34 := f8 (-321) (-56) 87 108 251 0 (-143) (-319)
private def a35 := f8 143 0 (-765) (-394) (-251) (-230) (-87) 56
private def a36 := f8 143 143 143 143 143 143 143 143
private def a37 := f8 0 0 0 0 0 0 0 0
private def a38 := f8 0 0 0 0 0 0 0 0
private def a39 := f8 0 0 0 0 0 0 0 0
private def a40 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a34⟩,⟨53,0,35,a35⟩,⟨8,0,0,a36⟩,⟨17,0,0,a37⟩,⟨35,0,0,a38⟩,⟨44,0,0,a39⟩,⟨62,0,0,a40⟩]
private def a41 := f8 210 34 105 (-496) 0 0 105 210
private def a42 := f8 558 206 (-105) (-210) (-210) (-105) 0 0
private def a43 := f8 16 16 (-16) 16 16 (-7) (-16) 16
private def a44 := f8 142 133 110 110 0 110 (-176) 142
private def sx6 : List ChainStep := [⟨19,(-7),0,a41⟩,⟨39,0,16,a42⟩,⟨9,7,0,a43⟩,⟨49,0,8,a44⟩]
private def a45 := f8 0 80 0 80 80 0 80 0
private def a46 := f8 0 (-80) 0 (-80) (-80) 0 (-80) 0
private def a47 := f8 0 0 0 0 0 0 0 0
private def a48 := f8 20 20 20 20 20 20 20 20
private def a49 := f8 0 0 0 0 0 (-47) 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a45⟩,⟨43,0,20,a46⟩,⟨10,0,0,a47⟩,⟨32,0,0,a48⟩,⟨54,0,20,a49⟩]
private def a50 := f8 0 0 0 0 0 0 0 0
private def a51 := f8 0 (-112) 0 0 0 0 0 0
private def a52 := f8 (-192) (-96) 0 96 0 0 (-96) (-192)
private def a53 := f8 (-32) 0 (-96) (-96) (-192) (-96) 0 96
private def sx8 : List ChainStep := [⟨25,0,0,a50⟩,⟨51,0,24,a51⟩,⟨12,0,0,a52⟩,⟨38,0,24,a53⟩]
private def a54 := f8 3798 5942 5942 5942 5942 5942 5942 5942
private def a55 := f8 (-5942) (-5942) (-5942) (-5942) (-5942) (-5942) (-5942) (-5942)
private def a56 := f8 (-5486) (-5294) (-5294) (-5454) (-5294) (-5294) (-5294) (-5294)
private def sx9 : List ChainStep := [⟨16,0,0,a54⟩,⟨33,0,0,a55⟩,⟨50,0,32,a56⟩]
private def a57 := f8 0 0 0 0 0 0 0 0
private def a58 := f8 0 0 0 0 0 0 0 0
private def a59 := f8 36 36 36 36 36 36 36 36
private def sx10 : List ChainStep := [⟨18,0,0,a57⟩,⟨37,0,0,a58⟩,⟨56,0,36,a59⟩]
private def b0 := f8 14 6 (-14) (-141) (-161) 0 (-20) (-28)
private def b1 := f8 28 20 0 161 34 14 (-6) (-14)
private def b2 := f8 (-537) (-490) (-397) (-350) (-256) (-209) (-162) (-68)
private def b3 := f8 1188 994 896 798 702 670 653 554
private def b4 := f8 6151 6151 5991 5893 5794 4982 5666 5650
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,28,b1⟩,⟨15,7,16,b2⟩,⟨7,(-12),0,b3⟩,⟨39,0,8,b4⟩]
private def b5 := f8 4 0 3 0 0 3 0 4
private def b6 := f8 (-4) 0 (-4) (-4) (-1997) (-4) 0 (-4)
private def b7 := f8 (-4) 0 (-4) (-4) (-4) (-4) 0 (-4)
private def b8 := f8 4 0 4 0 0 4 0 4
private def b9 := f8 (-7) (-11) (-11) (-11) (-11) (-9) (-11) (-7)
private def b10 := f8 4 0 (-639) (-1385) (-1244) 4 0 4
private def sy1 : List ChainStep := [⟨11,(-5),0,b5⟩,⟨35,0,0,b6⟩,⟨5,7,0,b7⟩,⟨17,0,0,b8⟩,⟨41,0,0,b9⟩,⟨53,0,4,b10⟩]
private def b11 := f8 (-4251) (-3036) (-48) (-96) (-48) (-48) 0 (-48)
private def b12 := f8 48 0 0 48 48 0 (-17) (-65)
private def b13 := f8 113 65 (-1204) 0 (-48) (-48) 0 0
private def b14 := f8 0 0 0 0 0 0 0 (-848)
private def b15 := f8 0 0 (-144) 0 0 (-28) 0 0
private def b16 := f8 0 0 0 0 0 0 (-17) 0
private def b17 := f8 12 12 12 12 12 12 12 12
private def b18 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),0,b11⟩,⟨13,0,0,b12⟩,⟨41,0,12,b13⟩,⟨6,0,0,b14⟩,⟨20,0,0,b15⟩,⟨34,0,0,b16⟩,⟨48,0,0,b17⟩,⟨62,0,12,b18⟩]
private def b19 := f8 0 (-248) (-448) (-640) (-640) (-564) (-232) 0
private def b20 := f8 9042 8777 8577 8385 6157 8478 8810 9025
private def b21 := f8 3659 3459 3194 3002 3002 3078 3427 3642
private def b22 := f8 (-9233) (-7705) (-7705) (-7705) (-7705) (-7705) (-7705) (-7857)
private def b23 := f8 (-4315) (-4315) (-4571) (-4315) (-4315) (-4315) (-4315) (-4315)
private def b24 := f8 0 0 0 0 (-1214) 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b19⟩,⟨41,0,0,b20⟩,⟨62,0,24,b21⟩,⟨6,(-7),0,b22⟩,⟨13,0,0,b23⟩,⟨27,0,0,b24⟩,⟨34,0,0,b25⟩,⟨48,0,0,b26⟩]
private def b27 := f8 256 64 (-32) (-210) (-121) (-32) 0 256
private def b28 := f8 (-17) (-71) (-167) (-2184) (-256) (-167) 32 121
private def b29 := f8 0 (-89) (-288) (-377) (-377) (-288) (-192) 0
private def b30 := f8 12 12 12 12 12 12 12 12
private def b31 := f8 0 0 0 0 0 0 0 0
private def b32 := f8 0 0 0 0 0 0 0 0
private def b33 := f8 12 12 12 12 12 12 12 12
private def sy4 : List ChainStep := [⟨17,0,0,b27⟩,⟨35,0,0,b28⟩,⟨53,0,12,b29⟩,⟨8,0,0,b30⟩,⟨26,0,0,b31⟩,⟨44,0,0,b32⟩,⟨62,0,12,b33⟩]
private def b34 := f8 (-140) 26 170 430 287 143 0 (-143)
private def b35 := f8 143 0 (-143) (-287) (-430) (-287) (-26) 117
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def b38 := f8 0 0 0 0 0 0 0 0
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b34⟩,⟨53,0,35,b35⟩,⟨8,0,0,b36⟩,⟨17,0,0,b37⟩,⟨35,0,0,b38⟩,⟨44,0,0,b39⟩,⟨62,0,0,b40⟩]
private def b41 := f8 160 110 (-50) (-210) (-210) (-50) 0 160
private def b42 := f8 210 160 0 (-160) (-160) 0 50 210
private def b43 := f8 (-16) (-16) (-48) (-16) (-16) (-48) (-33) (-1)
private def b44 := f8 32 0 0 32 0 0 32 128
private def sy6 : List ChainStep := [⟨19,(-7),0,b41⟩,⟨39,0,16,b42⟩,⟨9,7,0,b43⟩,⟨49,0,8,b44⟩]
private def b45 := f8 (-160) (-143) (-160) (-80) (-80) (-160) (-177) (-160)
private def b46 := f8 80 97 80 0 0 80 63 80
private def b47 := f8 80 80 80 80 80 80 80 (-1936)
private def b48 := f8 0 0 0 0 (-128) 0 0 0
private def b49 := f8 (-4654) (-4654) (-4654) (-4654) (-4654) (-4718) (-4670) (-4654)
private def sy7 : List ChainStep := [⟨21,0,0,b45⟩,⟨43,0,20,b46⟩,⟨10,0,0,b47⟩,⟨32,0,0,b48⟩,⟨54,0,20,b49⟩]
private def b50 := f8 0 0 0 0 0 0 0 0
private def b51 := f8 (-192) (-192) (-192) (-192) (-192) (-192) (-192) (-192)
private def b52 := f8 (-7510) (-7606) (-7510) (-7414) (-7414) (-7510) (-7606) (-7702)
private def b53 := f8 (-96) 0 (-96) (-192) (-256) (-96) 0 (-96)
private def sy8 : List ChainStep := [⟨25,0,0,b50⟩,⟨51,0,24,b51⟩,⟨12,0,0,b52⟩,⟨38,0,24,b53⟩]
private def b54 := f8 0 0 0 0 0 0 0 0
private def b55 := f8 0 0 0 0 0 0 0 0
private def b56 := f8 32 32 32 32 32 32 32 0
private def sy9 : List ChainStep := [⟨16,0,0,b54⟩,⟨33,0,0,b55⟩,⟨50,0,32,b56⟩]
private def b57 := f8 5534 5534 5534 5534 5534 5534 5534 3774
private def b58 := f8 (-5534) (-5534) (-5534) (-5630) (-5534) (-5534) (-5534) (-5854)
private def b59 := f8 36 36 36 36 36 36 36 36
private def sy10 : List ChainStep := [⟨18,0,0,b57⟩,⟨37,0,0,b58⟩,⟨56,0,36,b59⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a14 (xIdx s) + a22 (xIdx s) + b14 (yIdx s) + b22 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 9 => a43 (xIdx s) + b43 (yIdx s)
  | 10 => a47 (xIdx s) + b47 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a52 (xIdx s) + b52 (yIdx s)
  | 13 => a12 (xIdx s) + a23 (xIdx s) + b12 (yIdx s) + b23 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a54 (xIdx s) + b54 (yIdx s)
  | 17 => a8 (xIdx s) + a27 (xIdx s) + a37 (xIdx s) + b8 (yIdx s) + b27 (yIdx s) + b37 (yIdx s)
  | 18 => a57 (xIdx s) + b57 (yIdx s)
  | 19 => a41 (xIdx s) + b41 (yIdx s)
  | 20 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 21 => a45 (xIdx s) + b45 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a50 (xIdx s) + b50 (yIdx s)
  | 26 => a31 (xIdx s) + a34 (xIdx s) + b31 (yIdx s) + b34 (yIdx s)
  | 27 => m8 s + a11 (xIdx s) + a24 (xIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => m13 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a48 (xIdx s) + b48 (yIdx s)
  | 33 => a55 (xIdx s) + b55 (yIdx s)
  | 34 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 35 => m1 s + a6 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b6 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => a58 (xIdx s) + b58 (yIdx s)
  | 38 => a53 (xIdx s) + b53 (yIdx s)
  | 39 => a4 (xIdx s) + a42 (xIdx s) + b4 (yIdx s) + b42 (yIdx s)
  | 41 => a9 (xIdx s) + a13 (xIdx s) + a20 (xIdx s) + b9 (yIdx s) + b13 (yIdx s) + b20 (yIdx s)
  | 43 => a46 (xIdx s) + b46 (yIdx s)
  | 44 => m3 s + a32 (xIdx s) + a39 (xIdx s) + b32 (yIdx s) + b39 (yIdx s)
  | 45 => m5 s
  | 48 => a17 (xIdx s) + a26 (xIdx s) + b17 (yIdx s) + b26 (yIdx s)
  | 49 => m7 s + a44 (xIdx s) + b44 (yIdx s)
  | 50 => a56 (xIdx s) + b56 (yIdx s)
  | 51 => a51 (xIdx s) + b51 (yIdx s)
  | 53 => a10 (xIdx s) + a29 (xIdx s) + a35 (xIdx s) + b10 (yIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 54 => a49 (xIdx s) + b49 (yIdx s)
  | 56 => a59 (xIdx s) + b59 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a18 (xIdx s) + a21 (xIdx s) + a33 (xIdx s) + a40 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b33 (yIdx s) + b40 (yIdx s)
  | 63 => m14 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 1110396 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 7 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-5)) ^ 2) ≤ -167 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 16 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 44 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 40 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m8 s - 24 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 2450 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 56 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 60 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m13 s1 + m14 s2 - 3 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 16 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 220 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -12 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 142 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -96 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ -5326 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 5768 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -4674 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -7798 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) (hne_35_48 : q 35 ≠ 48) (hne_35_55 : q 35 ≠ 55) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 35 then Or.inr (fun e => hne_35_48 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 35 then Or.inr (fun e => hne_35_55 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 64, W i * R (q i)) ≤ 1110396 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 2 * W i * R (q i)) = 2 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 7 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -167 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_57, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-5) := by rw [Sy_12, hq23, hq47, hq59, Yf_57, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m4 (q 22) + m5 (q 45) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m6 (q 24) + m7 (q 49) - 40 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m8 (q 27) - 24 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 2450 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m9 (q 28) + m10 (q 57) - 56 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m11 (q 30) + m12 (q 61) - 60 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m13 (q 31) + m14 (q 63) - 3 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 16 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (11 * Sx q 32 ^ 2 + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 220 := by
    convert chainVal_zero_le_dpList xq sx0 220 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) - (4 * Sx q 6 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx1 2 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq47, hq59, Xf_57, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 13) + a13 (xq 41) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) - (12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList xq sx2 (-12) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a19 (xq 20) + a20 (xq 41) + a21 (xq 62) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) - (24 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) - (12 * Sx q 18 ^ 2 + 12 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) - (35 * Sx q 27 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx5 3 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27]; ring
  have hcx_6 : (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) - (16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2) ≤ 142 := by
    convert chainVal_zero_le_dpList xq sx6 142 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) - (20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) - (24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList xq sx8 (-96) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) - (32 * Sx q 17 ^ 2) ≤ -5326 := by
    convert chainVal_zero_le_dpList xq sx9 (-5326) dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) - (36 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (28 * Sy q 32 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ 5768 := by
    convert chainVal_zero_le_dpList yq sy0 5768 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) - (4 * Sy q 6 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq47, hq59, Yf_57, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 13) + b13 (yq 41) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) - (12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b19 (yq 20) + b20 (yq 41) + b21 (yq 62) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) - (24 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) - (12 * Sy q 18 ^ 2 + 12 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) - (35 * Sy q 27 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27]; ring
  have hcy_6 : (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) - (16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) - (20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ -4674 := by
    convert chainVal_zero_le_dpList yq sy7 (-4674) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) - (24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2) ≤ -7798 := by
    convert chainVal_zero_le_dpList yq sy8 (-7798) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) - (32 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) - (36 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 27)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (m13 (q 31) + m14 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 13) + a13 (xq 41) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) + (a19 (xq 20) + a20 (xq 41) + a21 (xq 62) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) + (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) + (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) + (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) + (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) + (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) + (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 13) + b13 (yq 41) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) + (b19 (yq 20) + b20 (yq 41) + b21 (yq 62) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) + (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) + (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) + (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) + (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) + (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) + (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a14 (xq 6) + a22 (xq 6) + b14 (yq 6) + b22 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a30 (xq 8) + a36 (xq 8) + b30 (yq 8) + b36 (yq 8)) + (a43 (xq 9) + b43 (yq 9)) + (a47 (xq 10) + b47 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a52 (xq 12) + b52 (yq 12)) + (a12 (xq 13) + a23 (xq 13) + b12 (yq 13) + b23 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a54 (xq 16) + b54 (yq 16)) + (a8 (xq 17) + a27 (xq 17) + a37 (xq 17) + b8 (yq 17) + b27 (yq 17) + b37 (yq 17)) + (a57 (xq 18) + b57 (yq 18)) + (a41 (xq 19) + b41 (yq 19)) + (a15 (xq 20) + a19 (xq 20) + b15 (yq 20) + b19 (yq 20)) + (a45 (xq 21) + b45 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a50 (xq 25) + b50 (yq 25)) + (a31 (xq 26) + a34 (xq 26) + b31 (yq 26) + b34 (yq 26)) + (m8 (q 27) + a11 (xq 27) + a24 (xq 27) + b11 (yq 27) + b24 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (m13 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a48 (xq 32) + b48 (yq 32)) + (a55 (xq 33) + b55 (yq 33)) + (a16 (xq 34) + a25 (xq 34) + b16 (yq 34) + b25 (yq 34)) + (m1 (q 35) + a6 (xq 35) + a28 (xq 35) + a38 (xq 35) + b6 (yq 35) + b28 (yq 35) + b38 (yq 35)) + 0 + (a58 (xq 37) + b58 (yq 37)) + (a53 (xq 38) + b53 (yq 38)) + (a4 (xq 39) + a42 (xq 39) + b4 (yq 39) + b42 (yq 39)) + 0 + (a9 (xq 41) + a13 (xq 41) + a20 (xq 41) + b9 (yq 41) + b13 (yq 41) + b20 (yq 41)) + 0 + (a46 (xq 43) + b46 (yq 43)) + (m3 (q 44) + a32 (xq 44) + a39 (xq 44) + b32 (yq 44) + b39 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a17 (xq 48) + a26 (xq 48) + b17 (yq 48) + b26 (yq 48)) + (m7 (q 49) + a44 (xq 49) + b44 (yq 49)) + (a56 (xq 50) + b56 (yq 50)) + (a51 (xq 51) + b51 (yq 51)) + 0 + (a10 (xq 53) + a29 (xq 53) + a35 (xq 53) + b10 (yq 53) + b29 (yq 53) + b35 (yq 53)) + (a49 (xq 54) + b49 (yq 54)) + 0 + (a59 (xq 56) + b59 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a18 (xq 62) + a21 (xq 62) + a33 (xq 62) + a40 (xq 62) + b18 (yq 62) + b21 (yq 62) + b33 (yq 62) + b40 (yq 62)) + (m14 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (7 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 40 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 24 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 56 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 60 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 3 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 11 * Sx q 32 ^ 2 + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 6 ^ 2 + 12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2 + 24 * Sx q 21 ^ 2 + 12 * Sx q 18 ^ 2 + 12 * Sx q 9 ^ 2 + 35 * Sx q 27 ^ 2 + 16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2 + 20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2 + 32 * Sx q 17 ^ 2 + 36 * Sx q 19 ^ 2 + 28 * Sy q 32 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 6 ^ 2 + 12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2 + 24 * Sy q 21 ^ 2 + 12 * Sy q 18 ^ 2 + 12 * Sy q 9 ^ 2 + 35 * Sy q 27 ^ 2 + 16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2 + 20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2 + 32 * Sy q 17 ^ 2 + 36 * Sy q 19 ^ 2) + 72 ≤ 2 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L2

namespace L3
private def U := f64 (f8 (-19735) (-18455) (-18055) (-16343) (-17815) (-13133) 0 (-16183)) (f8 0 (-11063) (-17235) (-2323) (-18775) (-14085) (-10311) (-3522)) (f8 (-17271) 0 0 51968 1 (-11580) (-16919) 76368) (f8 (-13378) (-10391) (-7395) 3224 (-17239) 108976 (-17239) 1791) (f8 (-13087) (-14679) (-11271) 79920 (-19735) (-31246) 0 75776) (f8 (-19735) 1 (-19735) (-4998) 1 (-16503) (-19735) 113680) (f8 0 (-2903) (-13383) (-3959) (-19735) 0 (-12071) 102704) (f8 (-12615) (-15297) (-19735) 138768 (-19735) (-12951) 0 1428)
private def V := f64 (f8 0 65055 50690 44471 44471 50562 65211 0) (f8 64963 44483 34263 29655 29655 34263 44567 0) (f8 50498 34263 25879 22295 22295 25879 34263 50647) (f8 44471 29655 22295 20247 20247 22295 29655 44471) (f8 44471 29655 22295 20247 20247 22295 29655 44620) (f8 50690 34263 25879 22295 22295 25879 34263 51031) (f8 0 44663 34263 29655 29655 34263 44747 65100) (f8 0 0 0 44556 44471 50647 65100 0)
private def okI (i : Fin 64) : Bool := i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 58 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 128 192 256 192 128 192 0) (f8 0 320 256 (-1120) 0 (-352) 128 0) (f8 192 384 192 (-4512) (-64) 0 64 256) (f8 256 320 128 (-64) (-128) (-64) 0 192) (f8 192 128 192 (-7840) (-64) (-4512) (-64) 128) (f8 0 64 128 (-4512) (-4512) (-64) (-352) (-992)) (f8 0 0 64 (-1120) 64 128 192 384) (f8 0 0 0 128 192 320 512 0)
private def m1 := f64 (f8 0 (-192) (-64) (-64) 0 64 (-1060) 0) (f8 (-192) 0 (-64) (-128) (-64) (-128) (-64) 0) (f8 128 64 (-128) (-11285) (-256) (-192) (-128) 64) (f8 64 128 (-64) (-256) (-320) (-256) (-4875) 0) (f8 0 64 (-128) (-320) (-384) (-320) (-128) 64) (f8 (-64) (-128) (-192) (-256) (-320) (-256) (-64) 0) (f8 0 (-192) (-3147) (-192) (-5195) (-192) 0 320) (f8 0 0 0 (-128) (-64) 0 192 0)
private def m2 := f64 (f8 0 2900 2912 3040 3040 3168 3296 0) (f8 2900 3028 2912 0 2912 1344 3168 0) (f8 3028 3156 (-2176) 2656 (-4544) (-2176) 1344 2912) (f8 3168 3296 2912 (-8448) 2400 (-4544) 2912 3040) (f8 3040 0 2784 (-8448) (-8448) (-4544) 0 2891) (f8 2912 1344 (-2176) (-4544) (-4544) (-2176) 2891 2763) (f8 0 2912 2784 2656 2784 2891 2764 2636) (f8 0 0 0 2955 3040 2816 2688 0)
private def m3 := f64 (f8 0 (-2688) (-2912) (-4032) (-2955) (-2827) (-2884) 0) (f8 (-2636) (-2764) (-2891) (-2912) (-11104) (-8416) (-4128) 0) (f8 (-2763) (-2891) (-2763) (-18336) (-2528) (-2656) (-2784) (-2912)) (f8 (-2912) (-2784) (-2656) (-2272) (-2656) (-3040) (-3168) (-3040)) (f8 (-3040) (-2912) (-2784) (-2400) (-23584) (-18336) (-3296) (-4181)) (f8 (-2912) (-3040) (-14624) (-2784) (-2656) (-14624) (-8416) (-3040)) (f8 0 (-3168) (-3040) (-2912) (-2912) (-2912) (-3028) (-2900)) (f8 0 0 0 (-3040) (-3040) (-2912) (-2900) 0)
private def m4 := f64 (f8 0 (-1536) (-1504) (-1856) (-5952) (-1408) (-16324) 0) (f8 (-1536) (-1888) (-1536) (-1504) (-1408) (-1280) (-6048) 0) (f8 (-1184) (-1536) (-1184) (-1056) (-1056) (-928) (-1280) (-8672)) (f8 (-5952) (-1408) (-1056) (-480) 0 (-1056) (-1504) (-5952)) (f8 (-5952) (-1408) (-1056) (-704) (-704) (-1056) (-1504) (-1856)) (f8 (-8715) (-1536) (-1184) (-1056) (-1056) (-1184) (-2656) (-9056)) (f8 0 (-1184) (-1536) (-1408) (-1408) (-1536) (-1888) (-16213)) (f8 0 0 0 (-1760) (-1760) (-8672) (-1536) 0)
private def m5 := f64 (f8 0 1536 (-1707) 1760 1760 1888 (-7268) 0) (f8 (-7020) 1888 1536 1408 1408 1536 1184 0) (f8 (-1515) 1280 1184 1056 1056 1184 1280 1888) (f8 1856 1408 (-192) 352 704 1056 1408 1760) (f8 1856 1408 (-192) 0 (-2624) (-192) 1408 1536) (f8 (-1707) 1280 704 352 (-192) 1184 1536 1184) (f8 0 1632 1280 1408 1408 1536 1888 1536) (f8 0 0 0 1760 1856 1504 1536 0)
private def m6 := f64 (f8 0 (-213) (-533) (-213) (-75) 245 288 0) (f8 (-853) (-533) (-213) (-75) 245 (-213) (-32) 0) (f8 (-533) (-213) 565 245 (-75) (-1557) (-213) (-2005)) (f8 181 501 885 565 (-5653) (-715) (-395) (-693)) (f8 (-139) 181 (-2837) (-213) (-5653) (-2837) (-75) (-395)) (f8 (-448) (-128) 640 107 (-2837) 107 (-213) (-533)) (f8 0 0 (-213) 107 (-213) (-213) (-533) (-213)) (f8 0 0 0 (-213) (-533) (-2005) (-853) 0)
private def m7 := f64 (f8 0 853 533 533 213 533 320 0) (f8 213 533 213 213 (-107) (-320) 0 0) (f8 533 213 (-107) 213 (-10816) (-640) (-2944) 448) (f8 395 75 213 533 (-15360) (-10816) (-245) 139) (f8 693 395 715 (-15360) (-15296) (-885) (-4992) (-181)) (f8 533 213 (-7808) 75 (-245) (-565) (-245) 128) (f8 0 32 75 (-245) 75 (-245) 75 853) (f8 0 0 0 75 213 533 213 0)
private def m8 := f64 (f8 0 (-1280) (-5611) (-384) 373 0 (-12452) 0) (f8 (-12204) (-832) (-384) 64 64 (-448) (-3328) 0) (f8 (-832) (-384) 64 512 512 0 (-448) (-832)) (f8 64 64 512 64 (-2048) 512 64 (-3232)) (f8 (-3232) 64 64 (-384) 64 512 64 192) (f8 (-5611) (-384) 0 64 (-256) 64 (-704) (-1152)) (f8 0 (-3424) (-192) 64 64 (-704) (-1152) (-1600)) (f8 0 0 0 (-384) (-3232) (-5568) (-1600) 0)
private def m9 := f64 (f8 0 3115 2347 1899 1899 0 (-4921) 0) (f8 3115 1215 1899 1451 1451 1707 1131 0) (f8 1771 1899 1451 1771 (-917) 1515 1899 2347) (f8 1323 1451 1003 1451 1899 1451 1451 1899) (f8 1771 1451 (-917) (-3733) 1451 1003 1451 1451) (f8 2347 1899 1451 1003 (-917) 1451 1899 1899) (f8 0 2411 1899 1451 1451 1899 2347 2795) (f8 0 0 0 1141 1589 2347 2795 0)
private def m10 := f64 (f8 0 (-11112) 480 (-2432) 0 (-4555) 960 0) (f8 (-11020) 480 (-160) 480 480 (-160) (-2528) 0) (f8 (-4491) 0 480 960 0 288 (-160) (-4640)) (f8 0 480 0 480 0 (-96) 480 0) (f8 320 480 480 0 (-2016) (-96) 480 (-2581)) (f8 (-4683) 0 480 480 0 480 0 480) (f8 0 (-2624) 96 480 480 0 (-480) 0) (f8 0 0 0 96 (-2432) (-480) (-960) 0)
private def m11 := f64 (f8 0 960 480 0 (-96) 384 (-6084) 0) (f8 (-5836) 480 0 (-480) (-480) (-96) 384 0) (f8 (-480) 0 (-480) 0 (-3104) (-480) 0 (-1504)) (f8 0 (-480) 0 480 0 (-3104) (-480) (-320)) (f8 0 (-480) 0 0 (-6048) 0 (-480) 0) (f8 480 0 (-1696) (-480) (-3104) (-1696) 0 (-1888)) (f8 0 (-480) 0 (-480) (-480) 0 (-480) (-5973)) (f8 0 0 0 0 (-320) (-480) 0 0)
private def a0 := f8 139 117 192 (-139) (-64) 0 75 53
private def a1 := f8 (-128) (-149) (-75) (-11) 64 (-267) (-192) (-213)
private def a2 := f8 (-1280) (-1355) (-2059) (-2240) (-2421) (-2496) (-2677) (-2752)
private def a3 := f8 2720 2880 2944 3136 3339 2944 4107 4672
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,64,a1⟩,⟨15,(-7),32,a2⟩,⟨7,7,16,a3⟩]
private def a4 := f8 392 780 396 136 12 12 (-617) 392
private def a5 := f8 4 0 0 0 0 0 0 (-4)
private def a6 := f8 8 8 8 4 (-749) 4 4 4
private def a7 := f8 (-4608) (-4608) (-4612) (-4612) (-4612) (-4612) (-4612) (-4612)
private def a8 := f8 0 (-4) (-36) (-4) (-4) (-4) (-4) (-484)
private def sx1 : List ChainStep := [⟨11,(-2),16,a4⟩,⟨5,7,0,a5⟩,⟨17,0,0,a6⟩,⟨41,0,0,a7⟩,⟨53,0,8,a8⟩]
private def a9 := f8 (-355) (-460) (-61) 756 1895 3389 5249 (-244)
private def a10 := f8 (-95) 1 0 355 205 (-83) (-179) (-180)
private def a11 := f8 (-2921) (-2923) (-3211) (-3360) (-3456) (-3360) (-3103) (-3007)
private def a12 := f8 (-13940) (-13940) (-13940) (-13940) (-13940) (-13940) (-13940) (-13940)
private def a13 := f8 17396 17396 17396 17396 17396 17396 17396 17396
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 (-3488) 0 0 0 0 0 0 0
private def a16 := f8 24 24 24 24 24 24 24 24
private def sx2 : List ChainStep := [⟨27,7,45,a9⟩,⟨13,0,0,a10⟩,⟨41,0,24,a11⟩,⟨6,0,0,a12⟩,⟨20,0,0,a13⟩,⟨34,0,0,a14⟩,⟨48,0,0,a15⟩,⟨62,0,24,a16⟩]
private def a17 := f8 (-22668) (-23329) (-23481) (-23726) (-23726) (-23561) (-23177) (-22668)
private def a18 := f8 23342 22897 22513 22268 22268 22449 23161 23326
private def a19 := f8 16 (-229) (-804) (-2393) (-1059) (-893) (-493) 0
private def a20 := f8 (-3539) (-3539) (-3539) (-3539) (-3539) (-3539) (-3539) (-3539)
private def a21 := f8 3971 3971 3971 3971 3971 3971 3971 3971
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 (-17407) (-17407) (-17407) (-17407) (-17407) (-17407) (-17407) (-17407)
private def sx3 : List ChainStep := [⟨20,0,0,a17⟩,⟨41,0,0,a18⟩,⟨62,0,48,a19⟩,⟨6,7,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩]
private def a25 := f8 0 0 (-192) (-384) (-384) (-192) 192 768
private def a26 := f8 384 192 0 0 (-2195) 192 576 1152
private def a27 := f8 24 24 24 24 24 24 24 24
private def a28 := f8 0 0 0 0 0 0 0 0
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,7,0,a25⟩,⟨53,0,24,a26⟩,⟨8,0,0,a27⟩,⟨26,0,0,a28⟩,⟨44,0,0,a29⟩,⟨62,0,0,a30⟩]
private def a31 := f8 (-288) 0 288 1133 845 108 (-180) (-468)
private def a32 := f8 468 180 (-557) (-3179) (-1133) (-845) 0 288
private def a33 := f8 (-127) 0 0 0 0 0 0 0
private def a34 := f8 127 127 127 127 127 127 253 253
private def a35 := f8 (-253) (-253) (-253) (-253) (-253) (-253) (-127) (-127)
private def a36 := f8 24 24 (-168) (-168) (-168) 24 151 151
private def sx5 : List ChainStep := [⟨26,0,0,a31⟩,⟨53,0,72,a32⟩,⟨8,7,0,a33⟩,⟨17,0,0,a34⟩,⟨44,0,0,a35⟩,⟨62,0,24,a36⟩]
private def a37 := f8 149 212 276 436 287 127 0 64
private def a38 := f8 372 436 309 149 0 160 224 287
private def a39 := f8 (-4224) (-436) (-436) (-436) (-436) (-436) (-436) (-436)
private def a40 := f8 40 40 40 40 40 40 40 40
private def a41 := f8 0 0 0 0 0 (-64) 0 0
private def sx6 : List ChainStep := [⟨21,0,0,a37⟩,⟨43,0,40,a38⟩,⟨10,0,0,a39⟩,⟨32,0,0,a40⟩,⟨54,0,40,a41⟩]
private def a42 := f8 (-395) (-203) (-384) (-192) (-341) (-533) (-341) (-480)
private def a43 := f8 288 (-56) 341 149 0 192 11 203
private def a44 := f8 192 192 192 192 192 192 192 192
private def a45 := f8 (-13319) (-13319) (-13319) (-13319) (-13319) (-13319) (-13319) (-13319)
private def sx7 : List ChainStep := [⟨25,0,0,a42⟩,⟨51,0,48,a43⟩,⟨12,0,0,a44⟩,⟨38,0,48,a45⟩]
private def a46 := f8 (-4256) 0 0 0 0 0 (-192) 0
private def a47 := f8 0 0 0 0 0 0 0 0
private def a48 := f8 (-288) 64 64 (-256) (-256) 64 64 64
private def sx8 : List ChainStep := [⟨16,0,0,a46⟩,⟨33,0,0,a47⟩,⟨50,0,64,a48⟩]
private def a49 := f8 (-20871) (-17383) (-17383) (-17383) (-17383) (-17383) (-17383) (-17383)
private def a50 := f8 16967 17383 17383 17383 17383 17383 17383 16967
private def a51 := f8 72 72 72 72 72 52 72 72
private def sx9 : List ChainStep := [⟨18,0,0,a49⟩,⟨37,0,0,a50⟩,⟨56,0,72,a51⟩]
private def b0 := f8 (-512) (-629) (-651) (-501) (-501) (-523) (-640) (-661)
private def b1 := f8 117 0 (-21) (-43) (-43) 107 (-11) (-32)
private def b2 := f8 (-128) (-64) 0 139 203 267 331 469
private def b3 := f8 1813 1621 1557 1237 992 800 736 576
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,21,b1⟩,⟨15,7,32,b2⟩,⟨7,(-7),16,b3⟩]
private def b4 := f8 341 3976 3016 2076 (-540) 89 288 0
private def b5 := f8 262 358 358 258 290 358 390 486
private def b6 := f8 (-262) (-262) (-178) (-935) (-935) (-178) (-818) (-14)
private def b7 := f8 (-352) (-296) (-316) (-328) (-328) (-2363) (-200) (-132)
private def b8 := f8 (-152) (-56) (-1095) (-2716) (-2947) (-1197) 0 96
private def sy1 : List ChainStep := [⟨11,(-12),16,b4⟩,⟨5,7,0,b5⟩,⟨17,0,0,b6⟩,⟨41,0,0,b7⟩,⟨53,0,8,b8⟩]
private def b9 := f8 9011 156 4319 (-1340) 1355 (-71) 0 (-449)
private def b10 := f8 95 (-1) 11 107 192 (-65) (-85) (-343)
private def b11 := f8 535 277 181 0 (-96) (-11) 85 97
private def b12 := f8 96 96 96 96 96 96 96 96
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 0 0 0 0 0 0 (-96) 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),48,b9⟩,⟨13,0,0,b10⟩,⟨41,0,24,b11⟩,⟨6,0,0,b12⟩,⟨20,0,0,b13⟩,⟨34,0,0,b14⟩,⟨48,0,0,b15⟩,⟨62,0,0,b16⟩]
private def b17 := f8 1059 721 337 0 0 181 565 1059
private def b18 := f8 0 (-337) (-721) (-1059) (-1059) (-877) (-181) 0
private def b19 := f8 (-384) (-721) (-1105) (-1443) (-1443) (-1261) (-877) (-384)
private def b20 := f8 0 0 0 0 0 0 0 (-2688)
private def b21 := f8 144 432 432 432 432 432 432 432
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 24 24 24 24 24 24 24 (-360)
private def sy3 : List ChainStep := [⟨20,0,0,b17⟩,⟨41,0,0,b18⟩,⟨62,0,48,b19⟩,⟨6,(-7),0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,24,b24⟩]
private def b25 := f8 397 121 (-71) (-71) (-71) 57 0 0
private def b26 := f8 576 192 0 0 (-57) (-57) 71 71
private def b27 := f8 24 24 24 24 24 24 24 24
private def b28 := f8 0 0 0 0 0 0 0 0
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 192 192 192 0 0 0 192 192
private def sy4 : List ChainStep := [⟨17,(-5),0,b25⟩,⟨53,0,24,b26⟩,⟨8,0,0,b27⟩,⟨26,0,0,b28⟩,⟨44,0,0,b29⟩,⟨62,0,24,b30⟩]
private def b31 := f8 (-576) (-288) 0 288 576 (-84) (-372) (-852)
private def b32 := f8 9429 9141 8481 8193 8481 8769 9057 9345
private def b33 := f8 (-14183) (-14183) (-14183) (-14183) (-14183) (-14183) (-14183) (-14183)
private def b34 := f8 0 0 0 0 0 0 0 0
private def b35 := f8 5414 5414 5414 5414 5414 5414 5414 5414
private def b36 := f8 5858 5858 5858 5858 5858 5858 5858 5858
private def sy5 : List ChainStep := [⟨26,0,0,b31⟩,⟨53,0,72,b32⟩,⟨8,(-5),0,b33⟩,⟨17,0,0,b34⟩,⟨44,0,0,b35⟩,⟨62,0,0,b36⟩]
private def b37 := f8 22 160 0 160 245 85 33 (-127)
private def b38 := f8 127 (-33) (-85) (-245) (-160) 0 (-372) (-22)
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 0 0 (-160) 0 0 0 (-96) 0
private def sy6 : List ChainStep := [⟨21,0,0,b37⟩,⟨43,0,40,b38⟩,⟨10,0,0,b39⟩,⟨32,0,0,b40⟩,⟨54,0,40,b41⟩]
private def b42 := f8 (-139) (-289) (-277) (-85) 0 (-150) (-300) (-288)
private def b43 := f8 (-480) (-468) (-618) (-768) (-683) (-491) (-479) (-629)
private def b44 := f8 300 726 768 768 768 768 768 768
private def b45 := f8 (-352) 0 0 0 0 0 42 84
private def sy7 : List ChainStep := [⟨25,0,0,b42⟩,⟨51,0,48,b43⟩,⟨12,0,0,b44⟩,⟨38,0,48,b45⟩]
private def b46 := f8 (-4800) (-736) (-544) (-544) (-544) (-544) (-544) (-1536)
private def b47 := f8 0 0 0 0 0 0 0 (-992)
private def b48 := f8 (-32) 0 0 0 0 0 0 (-32)
private def sy8 : List ChainStep := [⟨16,0,0,b46⟩,⟨33,0,0,b47⟩,⟨50,0,64,b48⟩]
private def b49 := f8 (-3488) 0 0 0 0 0 0 0
private def b50 := f8 0 0 0 0 (-192) 0 0 0
private def b51 := f8 72 60 60 72 72 72 72 72
private def sy9 : List ChainStep := [⟨18,0,0,b49⟩,⟨37,0,0,b50⟩,⟨56,0,72,b51⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a5 (xIdx s) + b5 (yIdx s)
  | 6 => a12 (xIdx s) + a20 (xIdx s) + b12 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 9 => m0 s
  | 10 => a39 (xIdx s) + b39 (yIdx s)
  | 11 => a4 (xIdx s) + b4 (yIdx s)
  | 12 => a44 (xIdx s) + b44 (yIdx s)
  | 13 => a10 (xIdx s) + a21 (xIdx s) + b10 (yIdx s) + b21 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a46 (xIdx s) + b46 (yIdx s)
  | 17 => a6 (xIdx s) + a25 (xIdx s) + a34 (xIdx s) + b6 (yIdx s) + b25 (yIdx s) + b34 (yIdx s)
  | 18 => a49 (xIdx s) + b49 (yIdx s)
  | 20 => a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 21 => a37 (xIdx s) + b37 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a42 (xIdx s) + b42 (yIdx s)
  | 26 => a28 (xIdx s) + a31 (xIdx s) + b28 (yIdx s) + b31 (yIdx s)
  | 27 => a9 (xIdx s) + a22 (xIdx s) + b9 (yIdx s) + b22 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a40 (xIdx s) + b40 (yIdx s)
  | 33 => a47 (xIdx s) + b47 (yIdx s)
  | 34 => a14 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b23 (yIdx s)
  | 37 => a50 (xIdx s) + b50 (yIdx s)
  | 38 => a45 (xIdx s) + b45 (yIdx s)
  | 41 => a7 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b7 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 43 => a38 (xIdx s) + b38 (yIdx s)
  | 44 => m3 s + a29 (xIdx s) + a35 (xIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 45 => m5 s
  | 48 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 49 => m1 s + m7 s
  | 50 => a48 (xIdx s) + b48 (yIdx s)
  | 51 => a43 (xIdx s) + b43 (yIdx s)
  | 53 => a8 (xIdx s) + a26 (xIdx s) + a32 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | 54 => a41 (xIdx s) + b41 (yIdx s)
  | 56 => a51 (xIdx s) + b51 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a16 (xIdx s) + a19 (xIdx s) + a30 (xIdx s) + a36 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2231917 := by decide +kernel
private lemma b2_10_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 9 s1 = true → okP 49 s2 = true → m0 s1 + m1 s2 - 16 * ((X s1 + X s2 + 2) ^ 2 + (Y s1 + Y s2 + 4) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1515 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -4608 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 24 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -17407 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -13319 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 6 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -440 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 168 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 5858 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ -40 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -608 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq19 : q 19 = 58) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq35 : q 35 = 57) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_19 : i ≠ 19 := fun e => by subst e; simp at hi
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_19 (q.injective (Fin.ext e |>.trans hq19.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2231917 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_10 : m0 (q 9) + m1 (q 49) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (q 49) (fun e => (by decide : (9 : Fin 64) ≠ 49) (q.injective e)) (hokS 9 (by decide)) (hokS 49 (by decide)) (hokP 9) (hokP 49)
    have hsx : Sx q 10 = X (q 9) + X (q 49) + 2 := by rw [Sx_10, hq19, hq29, hq39, hq59, Xf_58, Xf_63, Xf_15, Xf_0]; try ring
    have hsy : Sy q 10 = Y (q 9) + Y (q 49) + 4 := by rw [Sy_10, hq19, hq29, hq39, hq59, Yf_58, Yf_63, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m4 (q 22) + m5 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m6 (q 24) + m7 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m8 (q 28) + m9 (q 57) - 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 1515 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) - (64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx0 1 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, hq55, Xf_48, Xf_15, Xf_7, Xf_56]; ring
  have hcx_1 : (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) - (16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2) ≤ -4608 := by
    convert chainVal_zero_le_dpList xq sx1 (-4608) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_48, Xf_63, Xf_57, Xf_7, Xf_0]; ring
  have hcx_2 : (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) - (45 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx2 24 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ -17407 := by
    convert chainVal_zero_le_dpList xq sx3 (-17407) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) - (24 * Sx q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq35, Xf_57]; ring
  have hcx_5 : (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) - (72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_57]; ring
  have hcx_6 : (a37 (xq 21) + a38 (xq 43) + a39 (xq 10) + a40 (xq 32) + a41 (xq 54)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a42 (xq 25) + a43 (xq 51) + a44 (xq 12) + a45 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ -13319 := by
    convert chainVal_zero_le_dpList xq sx7 (-13319) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_8 : (a46 (xq 16) + a47 (xq 33) + a48 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_9 : (a49 (xq 18) + a50 (xq 37) + a51 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) - (21 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy0 6 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, hq55, Yf_48, Yf_15, Yf_7, Yf_56]; ring
  have hcy_1 : (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) - (16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2) ≤ -440 := by
    convert chainVal_zero_le_dpList yq sy1 (-440) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_48, Yf_63, Yf_57, Yf_7, Yf_0]; ring
  have hcy_2 : (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) - (48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, hq55, Yf_56]; ring
  have hcy_3 : (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq55, Yf_56]; ring
  have hcy_4 : (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) - (24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2) ≤ 168 := by
    convert chainVal_zero_le_dpList yq sy4 168 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_57]; ring
  have hcy_5 : (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) - (72 * Sy q 27 ^ 2) ≤ 5858 := by
    convert chainVal_zero_le_dpList yq sy5 5858 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, Yf_57]; ring
  have hcy_6 : (b37 (yq 21) + b38 (yq 43) + b39 (yq 10) + b40 (yq 32) + b41 (yq 54)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -40 := by
    convert chainVal_zero_le_dpList yq sy6 (-40) dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b42 (yq 25) + b43 (yq 51) + b44 (yq 12) + b45 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_8 : (b46 (yq 16) + b47 (yq 33) + b48 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ -608 := by
    convert chainVal_zero_le_dpList yq sy8 (-608) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_9 : (b49 (yq 18) + b50 (yq 37) + b51 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 272 := by
    rw [Sx_20, Sy_20, hq19, hq39, hq59, Xf_58, Xf_15, Xf_0, Yf_58, Yf_15, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 9) + m1 (q 49)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) + (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) + (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) + (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) + (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) + (a37 (xq 21) + a38 (xq 43) + a39 (xq 10) + a40 (xq 32) + a41 (xq 54)) + (a42 (xq 25) + a43 (xq 51) + a44 (xq 12) + a45 (xq 38)) + (a46 (xq 16) + a47 (xq 33) + a48 (xq 50)) + (a49 (xq 18) + a50 (xq 37) + a51 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) + (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) + (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) + (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) + (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) + (b37 (yq 21) + b38 (yq 43) + b39 (yq 10) + b40 (yq 32) + b41 (yq 54)) + (b42 (yq 25) + b43 (yq 51) + b44 (yq 12) + b45 (yq 38)) + (b46 (yq 16) + b47 (yq 33) + b48 (yq 50)) + (b49 (yq 18) + b50 (yq 37) + b51 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a5 (xq 5) + b5 (yq 5)) + (a12 (xq 6) + a20 (xq 6) + b12 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a27 (xq 8) + a33 (xq 8) + b27 (yq 8) + b33 (yq 8)) + (m0 (q 9)) + (a39 (xq 10) + b39 (yq 10)) + (a4 (xq 11) + b4 (yq 11)) + (a44 (xq 12) + b44 (yq 12)) + (a10 (xq 13) + a21 (xq 13) + b10 (yq 13) + b21 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a46 (xq 16) + b46 (yq 16)) + (a6 (xq 17) + a25 (xq 17) + a34 (xq 17) + b6 (yq 17) + b25 (yq 17) + b34 (yq 17)) + (a49 (xq 18) + b49 (yq 18)) + 0 + (a13 (xq 20) + a17 (xq 20) + b13 (yq 20) + b17 (yq 20)) + (a37 (xq 21) + b37 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a42 (xq 25) + b42 (yq 25)) + (a28 (xq 26) + a31 (xq 26) + b28 (yq 26) + b31 (yq 26)) + (a9 (xq 27) + a22 (xq 27) + b9 (yq 27) + b22 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a40 (xq 32) + b40 (yq 32)) + (a47 (xq 33) + b47 (yq 33)) + (a14 (xq 34) + a23 (xq 34) + b14 (yq 34) + b23 (yq 34)) + 0 + 0 + (a50 (xq 37) + b50 (yq 37)) + (a45 (xq 38) + b45 (yq 38)) + 0 + 0 + (a7 (xq 41) + a11 (xq 41) + a18 (xq 41) + b7 (yq 41) + b11 (yq 41) + b18 (yq 41)) + 0 + (a38 (xq 43) + b38 (yq 43)) + (m3 (q 44) + a29 (xq 44) + a35 (xq 44) + b29 (yq 44) + b35 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a15 (xq 48) + a24 (xq 48) + b15 (yq 48) + b24 (yq 48)) + (m1 (q 49) + m7 (q 49)) + (a48 (xq 50) + b48 (yq 50)) + (a43 (xq 51) + b43 (yq 51)) + 0 + (a8 (xq 53) + a26 (xq 53) + a32 (xq 53) + b8 (yq 53) + b26 (yq 53) + b32 (yq 53)) + (a41 (xq 54) + b41 (yq 54)) + 0 + (a51 (xq 56) + b51 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a16 (xq 62) + a19 (xq 62) + a30 (xq 62) + a36 (xq 62) + b16 (yq 62) + b19 (yq 62) + b30 (yq 62) + b36 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2 + 45 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 18 ^ 2 + 72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 21 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2 + 72 * Sy q 27 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 1232 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_20, hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 28), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_10, h2d_15, h2d_23, h2d_25, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9]
end L3

namespace L4
private def U := f64 (f8 (-37733) (-35173) (-34373) (-30949) (-33893) (-24632) (-55035) 0) (f8 1 (-17100) (-34885) (-2789) 1 (-5321) (-12367) (-10186)) (f8 (-30821) 1 (-31902) 103936 0 (-19436) (-35173) 152736) (f8 (-24805) (-19630) (-12654) 0 (-32613) 217952 (-32741) 22360) (f8 0 (-27621) (-20716) 159840 (-37733) (-27116) (-66131) 151552) (f8 (-37733) 37562 (-37733) (-7916) 0 (-28197) (-37733) 227360) (f8 0 (-3753) (-25029) 0 (-37733) 1 0 205408) (f8 (-23260) (-26853) (-37733) 277536 (-37733) (-24165) 1 (-9462))
private def V := f64 (f8 0 128474 99468 87116 87116 99468 128805 0) (f8 128181 87465 66789 57573 57573 66789 87397 0) (f8 99369 66789 50021 42853 42853 50021 66806 99468) (f8 87116 57573 42853 38757 38757 42853 57573 87116) (f8 87116 57573 42853 38757 38757 42853 57573 87215) (f8 99608 66789 50021 42853 42853 50021 66789 100197) (f8 0 87564 66789 57573 57573 66789 87535 128124) (f8 0 0 99493 87116 87116 0 128115 0)
private def okI (i : Fin 64) : Bool := i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 61 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-3328) (-2944) (-2816) (-2432) (-1792) (-12249) 0) (f8 (-3968) (-2944) (-3072) (-2944) (-2560) (-1920) (-1024) 0) (f8 (-3328) (-3200) (-3328) (-12313) (-2816) (-8729) (-4010) (-4416)) (f8 (-2688) (-3328) (-3456) (-3328) (-2944) (-2304) (-1408) (-2816)) (f8 (-2816) (-3200) (-3328) (-18969) (-18969) (-12313) (-1280) (-2915)) (f8 (-3200) (-3072) (-3200) (-3072) (-12313) (-2048) (-1152) 0) (f8 0 (-3200) (-2816) (-2688) (-2304) (-1664) (-768) 384) (f8 0 0 (-2688) (-2304) (-1664) 0 (-128) 0)
private def m1 := f64 (f8 0 (-768) (-384) (-256) 128 768 1664 0) (f8 (-1024) (-640) (-768) (-640) (-256) 384 1280 0) (f8 (-384) (-768) (-896) (-768) (-23095) (-15031) (-4552) 2304) (f8 (-256) (-896) (-1024) (-896) (-512) 128 1024 2176) (f8 (-512) (-768) (-22460) (-768) (-384) 256 1152 2304) (f8 (-640) (-768) (-640) (-384) 0 (-13111) 1536 2688) (f8 0 (-640) (-512) (-128) (-8631) 1280 2176 3328) (f8 0 0 (-128) 256 896 0 2816 0)
private def m2 := f64 (f8 0 (-954) (-698) (-349) (-256) (-512) (-6326) 0) (f8 (-954) (-698) (-861) (-1117) (-1024) (-768) 0 0) (f8 (-698) (-512) (-10870) (-1536) (-1280) (-1024) (-256) (-512)) (f8 (-349) (-768) (-15606) (-1792) (-23414) (-1280) (-6518) (-256)) (f8 (-340) (-512) (-15606) (-1536) (-23414) (-15606) (-703) (-447)) (f8 (-596) (-340) (-512) (-768) (-15606) (-768) (-512) (-768)) (f8 0 (-187) (-349) (-512) (-768) (-512) (-768) (-1024)) (f8 0 0 (-605) (-349) (-349) 0 (-1024) 0)
private def m3 := f64 (f8 0 (-256) (-675) (-2924) (-931) (-675) (-837) 0) (f8 (-256) (-512) (-11807) (-17174) (-17166) (-931) (-3222) 0) (f8 (-577) (-768) (-512) (-256) (-512) (-24197) (-11807) (-684)) (f8 (-833) (-577) (-31638) 0 (-42117) (-512) (-768) (-940)) (f8 (-1024) (-768) (-512) 256 512 (-256) (-675) (-931)) (f8 (-768) (-1024) (-768) 0 93 (-512) (-768) (-675)) (f8 0 (-1280) (-11969) (-768) (-675) (-419) (-582) (-326)) (f8 0 0 (-768) (-1024) (-931) 0 (-326) 0)
private def m4 := f64 (f8 0 1920 (-14183) (-8743) 0 704 (-29696) 0) (f8 (-29072) 1216 (-2240) 256 256 0 704 0) (f8 (-192) (-2240) 1216 960 960 704 0 704) (f8 (-8743) 64 960 0 256 960 64 960) (f8 (-448) 256 960 1664 960 960 64 960) (f8 (-14323) (-2240) 1216 960 960 704 0 704) (f8 0 (-9191) 512 256 256 0 (-9162) 0) (f8 0 0 960 256 (-8743) 0 (-29006) 0)
private def m5 := f64 (f8 0 1408 (-6311) 448 (-256) (-960) (-17728) 0) (f8 (-17104) 704 (-512) (-256) (-256) (-512) 192 0) (f8 (-704) 0 (-704) (-3456) (-960) (-1216) (-512) (-6311)) (f8 (-2919) (-256) (-960) (-960) (-1664) (-3456) (-256) 448) (f8 (-2919) (-256) (-960) (-256) (-960) (-960) (-256) 640) (f8 (-704) 0 (-704) (-960) (-3456) (-1216) (-512) 192) (f8 0 (-704) 0 (-256) (-256) (-512) (-1216) (-17046)) (f8 0 0 (-6336) (-2919) (-2919) 0 (-1920) 0)
private def m6 := f64 (f8 0 1285 1699 1059 (-260) (-900) (-260) 0) (f8 (-13392) 1925 2339 645 5 (-260) (-640) 0) (f8 1925 2565 3205 (-5888) 645 640 (-657) (-1297)) (f8 2565 3205 1285 645 (-11520) (-5888) (-17) (-1511)) (f8 (-1511) 2565 (-5888) 5 (-11520) 640 0 (-1609)) (f8 1285 645 5 (-635) 5 0 (-640) (-1280)) (f8 0 5 (-635) 5 0 (-640) (-1280) (-1920)) (f8 0 0 (-1275) (-635) (-640) 0 (-1920) 0)
private def m7 := f64 (f8 0 1920 1280 640 635 1275 (-3580) 0) (f8 1920 1280 (-5692) 0 (-5) 635 (-5) 0) (f8 1280 640 0 (-21692) 635 (-1285) (-1925) (-1285)) (f8 640 0 (-21436) 0 (-5) (-22588) (-11580) (-1925)) (f8 657 17 0 (-5) (-1925) (-2565) (-11708) (-2565)) (f8 1297 0 (-15676) (-645) (-2565) (-3205) (-2565) (-1925)) (f8 0 640 0 (-5) (-1925) (-2565) (-1925) (-1285)) (f8 0 0 900 (-419) (-1059) 0 (-1285) 0)
private def m8 := f64 (f8 0 20219 15995 12539 9851 7931 6779 0) (f8 25595 20603 16379 12923 10235 8315 7163 0) (f8 26747 21755 17531 14075 11387 9467 8315 7931) (f8 28667 23675 19451 15995 13307 11387 10235 9851) (f8 31355 26363 22139 18683 15995 14075 12923 12539) (f8 34811 29819 25595 22139 19451 17531 16379 15995) (f8 0 34043 29819 26363 23675 21755 20603 20219) (f8 0 0 34811 31355 28667 0 25595 0)
private def m9 := f64 (f8 0 896 (-11175) (-6503) 359 (-11175) 0 0) (f8 (-24528) 0 (-896) 0 0 (-896) (-896) 0) (f8 0 (-896) 0 896 896 (-128) (-896) (-11175)) (f8 457 0 0 (-4224) (-4224) (-640) 0 0) (f8 (-439) 0 896 896 1152 256 0 (-896)) (f8 (-11315) (-896) 0 896 896 0 (-896) 0) (f8 0 (-6951) (-896) 0 0 (-896) (-6922) (-24470)) (f8 0 0 (-1792) 359 (-6503) 0 (-24462) 0)
private def m10 := f64 (f8 0 3584 2688 537 537 1433 3584 0) (f8 (-11344) 2688 1792 896 896 1792 2688 0) (f8 896 1792 896 0 0 896 1792 2231) (f8 1792 896 (-3840) (-9472) (-9472) 0 896 1335) (f8 896 896 1536 640 896 896 896 439) (f8 (-2227) 1792 (-1280) 0 (-3840) 896 1792 (-2816)) (f8 0 1792 1792 896 896 1792 896 1792) (f8 0 0 (-2112) 537 1433 0 (-11278) 0)
private def m11 := f64 (f8 0 (-22324) 960 0 0 960 (-22656) 0) (f8 (-22032) (-960) 0 960 960 0 (-5056) 0) (f8 960 0 960 0 0 960 (-337) 960) (f8 0 960 1920 (-4032) 0 (-192) 960 0) (f8 551 960 (-192) 960 (-4032) 960 960 (-4873)) (f8 (-409) 0 960 0 0 960 0 (-960)) (f8 0 (-960) 0 960 960 0 (-5194) (-1920)) (f8 0 0 (-960) (-4775) 0 0 (-21966) 0)
private def m12 := f64 (f8 0 1920 960 0 0 960 (-12288) 0) (f8 1920 960 0 (-960) (-960) (-192) 960 0) (f8 960 0 (-960) 0 0 (-3392) 0 409) (f8 0 (-960) (-960) 0 (-960) (-6208) (-960) (-551)) (f8 0 (-960) 0 (-12096) (-12096) (-1920) (-960) 0) (f8 (-960) 0 (-3392) 0 0 (-960) 0 (-3648)) (f8 0 960 0 (-960) (-960) 0 960 0) (f8 0 0 (-960) 0 0 0 0 0)
private def a0 := f8 (-254) (-274) (-137) 0 137 (-379) (-242) (-263)
private def a1 := f8 (-2272) (-2292) (-2155) (-2671) (-2534) (-2397) (-2260) (-2281)
private def a2 := f8 1396 1268 896 0 (-372) (-756) (-1127) (-1255)
private def a3 := f8 (-24652) (-24524) (-24396) (-24012) (-23628) (-22988) (-22092) (-21183)
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,127,a1⟩,⟨15,(-7),64,a2⟩,⟨7,7,32,a3⟩]
private def a4 := f8 (-903) 1549 761 230 (-7) 32 269 (-1710)
private def a5 := f8 39 19 0 (-19) (-39) 0 19 0
private def a6 := f8 19 0 (-19) (-39) (-58) (-39) 0 (-19)
private def a7 := f8 (-39) (-58) (-77) (-96) (-116) (-96) (-58) (-77)
private def a8 := f8 83 64 0 25 6 25 64 45
private def sx1 : List ChainStep := [⟨11,(-2),32,a4⟩,⟨5,7,0,a5⟩,⟨17,0,0,a6⟩,⟨41,0,0,a7⟩,⟨53,0,16,a8⟩]
private def a9 := f8 576 0 (-192) (-291) (-861) (-1053) (-1152) (-1723)
private def a10 := f8 (-2496) (-2304) (-2752) (-1536) (-1635) (-2211) (-2403) (-2496)
private def a11 := f8 192 99 (-477) (-669) (-768) (-576) 0 192
private def a12 := f8 1728 1728 1728 1728 1728 1728 1728 1728
private def a13 := f8 0 0 0 0 0 0 0 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 48 48 48 48 48 48 48 48
private def sx2 : List ChainStep := [⟨27,7,0,a9⟩,⟨13,0,0,a10⟩,⟨41,0,48,a11⟩,⟨6,0,0,a12⟩,⟨20,0,0,a13⟩,⟨34,0,0,a14⟩,⟨48,0,0,a15⟩,⟨62,0,48,a16⟩]
private def a17 := f8 (-443) (-1713) (-2013) (-2304) (-2304) (-2252) (-1066) (-443)
private def a18 := f8 0 (-291) (-1093) (-1861) (-1861) (-1809) 42 511
private def a19 := f8 1934 1643 0 (-225) (-225) 543 1311 2445
private def a20 := f8 (-45) (-45) (-45) (-45) (-45) (-45) (-45) (-6932)
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 (-39916) (-33029) (-33029) (-33029) (-33029) (-33029) (-33029) (-33029)
private def sx3 : List ChainStep := [⟨20,0,0,a17⟩,⟨41,0,0,a18⟩,⟨62,0,96,a19⟩,⟨6,7,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩]
private def a25 := f8 7479 7479 7415 7031 7031 7432 8217 8088
private def a26 := f8 (-7031) (-7415) (-7479) (-7479) (-7479) (-7078) (-6293) (-6195)
private def a27 := f8 31 48 48 48 48 65 82 82
private def a28 := f8 (-51) (-34) (-34) (-34) (-34) (-177) 0 0
private def a29 := f8 (-51) (-34) (-34) (-34) (-34) (-17) 0 0
private def a30 := f8 (-51) (-34) (-34) (-34) (-34) (-17) 0 0
private def sx4 : List ChainStep := [⟨17,7,0,a25⟩,⟨53,0,48,a26⟩,⟨8,0,0,a27⟩,⟨26,0,0,a28⟩,⟨44,0,0,a29⟩,⟨62,0,2,a30⟩]
private def a31 := f8 (-566) 0 566 1384 906 332 (-146) (-721)
private def a32 := f8 27987 27413 26935 26361 20661 26449 27267 27833
private def a33 := f8 (-28384) (-27139) (-27147) (-27386) (-27147) (-27147) (-27147) (-27156)
private def a34 := f8 (-120) (-128) (-128) (-128) (-1404) (-128) 8 0
private def a35 := f8 (-136) (-136) (-145) (-145) (-145) (-145) (-8) (-8)
private def a36 := f8 0 0 (-8) (-8) (-8) (-8) 128 128
private def sx5 : List ChainStep := [⟨26,0,0,a31⟩,⟨53,0,143,a32⟩,⟨8,7,0,a33⟩,⟨17,0,0,a34⟩,⟨44,0,0,a35⟩,⟨62,0,45,a36⟩]
private def a37 := f8 (-1600) (-1280) (-1501) (-1181) (-1280) (-1600) (-1319) (-1600)
private def a38 := f8 320 39 320 0 (-99) 99 0 320
private def a39 := f8 (-6631) 1280 1280 1280 1280 1280 1280 1280
private def a40 := f8 (-24357) (-24357) (-24357) (-24357) (-24357) (-24357) (-24357) (-24357)
private def a41 := f8 0 (-281) 0 0 0 0 0 0
private def sx6 : List ChainStep := [⟨21,0,0,a37⟩,⟨43,0,80,a38⟩,⟨10,0,0,a39⟩,⟨32,0,0,a40⟩,⟨54,0,80,a41⟩]
private def a42 := f8 (-285) 118 163 547 384 0 99 (-285)
private def a43 := f8 0 (-384) (-285) (-669) (-832) (-448) (-403) (-19)
private def a44 := f8 285 285 285 285 285 285 285 285
private def a45 := f8 0 0 0 0 0 0 0 0
private def sx7 : List ChainStep := [⟨25,0,0,a42⟩,⟨51,0,96,a43⟩,⟨12,0,0,a44⟩,⟨38,0,96,a45⟩]
private def a46 := f8 (-8423) 0 0 0 0 0 (-384) (-8423)
private def a47 := f8 0 0 0 0 0 0 0 0
private def a48 := f8 128 128 128 (-487) (-487) 128 128 128
private def sx8 : List ChainStep := [⟨16,0,0,a46⟩,⟨33,0,0,a47⟩,⟨50,0,128,a48⟩]
private def a49 := f8 (-8013) (-1127) (-1127) (-1127) (-1127) (-1127) (-1127) (-1127)
private def a50 := f8 1127 1127 1127 1127 1028 1127 1127 0
private def a51 := f8 144 144 (-9) 144 144 (-9) (-9) 144
private def sx9 : List ChainStep := [⟨18,0,0,a49⟩,⟨37,0,0,a50⟩,⟨56,0,144,a51⟩]
private def b0 := f8 (-17653) (-17675) (-17628) (-17619) (-17641) (-17632) (-17585) (-17607)
private def b1 := f8 16187 16165 16211 16221 16199 16208 16255 16233
private def b2 := f8 422 550 1036 1164 1292 1420 1907 2035
private def b3 := f8 4608 3456 2560 1920 1536 1255 1127 896
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,127,b1⟩,⟨15,7,64,b2⟩,⟨7,(-7),32,b3⟩]
private def b4 := f8 589 (-462) 2446 1383 2880 1664 704 0
private def b5 := f8 755 819 800 717 736 800 864 909
private def b6 := f8 1380 1380 1444 (-147) (-139) 1425 0 1553
private def b7 := f8 (-1464) (-1400) (-1483) (-1483) (-1483) (-1419) (-1355) (-1291)
private def b8 := f8 (-109) (-45) (-109) (-5383) (-128) (-2605) 0 64
private def sy1 : List ChainStep := [⟨11,(-12),32,b4⟩,⟨5,7,0,b5⟩,⟨17,0,0,b6⟩,⟨41,0,0,b7⟩,⟨53,0,16,b8⟩]
private def b9 := f8 (-17616) (-13108) (-699) (-541) (-541) (-349) 0 (-487)
private def b10 := f8 (-349) (-541) (-349) 0 0 (-487) (-473) (-960)
private def b11 := f8 (-2743) (-3229) (-3421) (-3703) (-3895) (-3895) (-3703) (-3353)
private def b12 := f8 3895 3895 3895 3895 3895 3895 3895 3895
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 0 0 0 0 0 0 (-281) 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 9335 9335 9335 9335 9335 9335 9335 9335
private def sy2 : List ChainStep := [⟨27,(-7),0,b9⟩,⟨13,0,0,b10⟩,⟨41,0,48,b11⟩,⟨6,0,0,b12⟩,⟨20,0,0,b13⟩,⟨34,0,0,b14⟩,⟨48,0,0,b15⟩,⟨62,0,48,b16⟩]
private def b17 := f8 (-6412) (-7231) (-7999) (-8272) (-8272) (-8052) (-7284) (-6412)
private def b18 := f8 (-262) (-535) (-1588) (-2123) (-2123) (-1902) (-221) 0
private def b19 := f8 1640 1083 315 (-3230) (-221) 0 768 1902
private def b20 := f8 10073 16428 16428 16428 16428 16428 16428 12821
private def b21 := f8 (-10211) (-9699) (-9699) (-9699) (-9699) (-9699) (-9699) (-9699)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b17⟩,⟨41,0,0,b18⟩,⟨62,0,96,b19⟩,⟨6,(-7),0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,0,b24⟩]
private def b25 := f8 1234 474 82 73 65 101 93 84
private def b26 := f8 1150 390 (-2) (-11) (-19) (-28) 8 0
private def b27 := f8 0 (-8) (-17) (-25) (-25) (-17) (-25) (-34)
private def b28 := f8 0 (-8) (-17) (-25) (-34) (-34) (-25) (-34)
private def b29 := f8 0 (-8) (-17) (-25) (-34) (-34) (-25) (-34)
private def b30 := f8 82 73 48 48 48 48 56 48
private def sy4 : List ChainStep := [⟨17,(-5),0,b25⟩,⟨53,0,48,b26⟩,⟨8,0,0,b27⟩,⟨26,0,0,b28⟩,⟨44,0,0,b29⟩,⟨62,0,48,b30⟩]
private def b31 := f8 (-1723) (-1149) (-574) 0 574 (-509) (-1084) (-1658)
private def b32 := f8 1084 509 (-574) (-1149) (-574) 0 574 1149
private def b33 := f8 574 574 574 574 574 574 574 574
private def b34 := f8 (-7221) (-7221) (-7221) (-7221) (-7221) (-7221) (-7221) (-7221)
private def b35 := f8 7221 7221 7221 7221 7221 7221 7221 7221
private def b36 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b31⟩,⟨53,0,143,b32⟩,⟨8,(-5),0,b33⟩,⟨17,0,0,b34⟩,⟨44,0,0,b35⟩,⟨62,0,0,b36⟩]
private def b37 := f8 0 320 0 320 320 0 0 (-99)
private def b38 := f8 99 0 0 (-320) (-320) 0 (-320) 0
private def b39 := f8 (-960) 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 (-22316) (-22316) (-22444) (-22316) (-22316) (-22444) (-22316) (-22316)
private def sy6 : List ChainStep := [⟨21,0,0,b37⟩,⟨43,0,80,b38⟩,⟨10,0,0,b39⟩,⟨32,0,0,b40⟩,⟨54,0,80,b41⟩]
private def b42 := f8 (-669) (-753) (-384) 0 0 (-384) (-685) (-768)
private def b43 := f8 (-6284) (-6668) (-6668) (-7052) (-7052) (-6668) (-6299) (-6383)
private def b44 := f8 (-34179) (-34179) (-34179) (-34179) (-34179) (-34179) (-34179) (-34179)
private def b45 := f8 41230 41230 41230 41230 41230 41230 41230 41230
private def sy7 : List ChainStep := [⟨25,0,0,b42⟩,⟨51,0,96,b43⟩,⟨12,0,0,b44⟩,⟨38,0,96,b45⟩]
private def b46 := f8 (-3072) (-3072) (-3072) (-3072) (-3072) (-3072) (-3072) (-3072)
private def b47 := f8 0 0 0 0 0 0 0 (-1895)
private def b48 := f8 0 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨16,0,0,b46⟩,⟨33,0,0,b47⟩,⟨50,0,128,b48⟩]
private def b49 := f8 0 0 0 0 0 0 0 0
private def b50 := f8 0 0 0 0 0 0 0 (-1127)
private def b51 := f8 0 0 0 0 0 0 0 0
private def sy9 : List ChainStep := [⟨18,0,0,b49⟩,⟨37,0,0,b50⟩,⟨56,0,144,b51⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a5 (xIdx s) + b5 (yIdx s)
  | 6 => a12 (xIdx s) + a20 (xIdx s) + b12 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 9 => m0 s
  | 10 => a39 (xIdx s) + b39 (yIdx s)
  | 11 => a4 (xIdx s) + b4 (yIdx s)
  | 12 => a44 (xIdx s) + b44 (yIdx s)
  | 13 => a10 (xIdx s) + a21 (xIdx s) + b10 (yIdx s) + b21 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a46 (xIdx s) + b46 (yIdx s)
  | 17 => a6 (xIdx s) + a25 (xIdx s) + a34 (xIdx s) + b6 (yIdx s) + b25 (yIdx s) + b34 (yIdx s)
  | 18 => a49 (xIdx s) + b49 (yIdx s)
  | 20 => a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 21 => a37 (xIdx s) + b37 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a42 (xIdx s) + b42 (yIdx s)
  | 26 => a28 (xIdx s) + a31 (xIdx s) + b28 (yIdx s) + b31 (yIdx s)
  | 27 => m8 s + a9 (xIdx s) + a22 (xIdx s) + b9 (yIdx s) + b22 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a40 (xIdx s) + b40 (yIdx s)
  | 33 => a47 (xIdx s) + b47 (yIdx s)
  | 34 => a14 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b23 (yIdx s)
  | 37 => a50 (xIdx s) + b50 (yIdx s)
  | 38 => a45 (xIdx s) + b45 (yIdx s)
  | 41 => a7 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b7 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 43 => a38 (xIdx s) + b38 (yIdx s)
  | 44 => m3 s + a29 (xIdx s) + a35 (xIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 45 => m5 s
  | 48 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 49 => m1 s + m7 s
  | 50 => a48 (xIdx s) + b48 (yIdx s)
  | 51 => a43 (xIdx s) + b43 (yIdx s)
  | 53 => a8 (xIdx s) + a26 (xIdx s) + a32 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | 54 => a41 (xIdx s) + b41 (yIdx s)
  | 56 => a51 (xIdx s) + b51 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a16 (xIdx s) + a19 (xIdx s) + a30 (xIdx s) + a36 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 4506293 := by decide +kernel
private lemma b2_10_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 9 s1 = true → okP 49 s2 = true → m0 s1 + m1 s2 - 32 * ((X s1 + X s2 + 2) ^ 2 + (Y s1 + Y s2 + 10) ^ 2) ≤ -3712 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 64 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -1280 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 176 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 160 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m8 s - 96 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 6395 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 224 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 896 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 240 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -28440 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 7 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -33028 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ -35 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ -51 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -24437 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 44 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 9288 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ -22396 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -1 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -3200 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -144 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq19 : q 19 = 61) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq35 : q 35 = 57) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_19 : i ≠ 19 := fun e => by subst e; simp at hi
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_19 (q.injective (Fin.ext e |>.trans hq19.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 64, W i * R (q i)) ≤ 4506293 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 8 * W i * R (q i)) = 8 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_10 : m0 (q 9) + m1 (q 49) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -3712 := by
    have hb := b2_10_ok (q 9) (q 49) (fun e => (by decide : (9 : Fin 64) ≠ 49) (q.injective e)) (hokS 9 (by decide)) (hokS 49 (by decide)) (hokP 9) (hokP 49)
    have hsx : Sx q 10 = X (q 9) + X (q 49) + 2 := by rw [Sx_10, hq19, hq29, hq39, hq59, Xf_61, Xf_63, Xf_15, Xf_0]; try ring
    have hsy : Sy q 10 = Y (q 9) + Y (q 49) + 10 := by rw [Sy_10, hq19, hq29, hq39, hq59, Yf_61, Yf_63, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ -1280 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m4 (q 22) + m5 (q 45) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m6 (q 24) + m7 (q 49) - 160 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m8 (q 27) - 96 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 6395 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m9 (q 28) + m10 (q 57) - 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 896 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m11 (q 30) + m12 (q 61) - 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) - (127 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -28440 := by
    convert chainVal_zero_le_dpList xq sx0 (-28440) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, hq55, Xf_48, Xf_15, Xf_7, Xf_56]; ring
  have hcx_1 : (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) - (32 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx1 7 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_48, Xf_63, Xf_57, Xf_7, Xf_0]; ring
  have hcx_2 : (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) - (48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (96 * Sx q 21 ^ 2) ≤ -33028 := by
    convert chainVal_zero_le_dpList xq sx3 (-33028) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) - (48 * Sx q 18 ^ 2 + 2 * Sx q 9 ^ 2) ≤ -35 := by
    convert chainVal_zero_le_dpList xq sx4 (-35) dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_57]; ring
  have hcx_5 : (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) - (143 * Sx q 27 ^ 2 + 45 * Sx q 9 ^ 2) ≤ -51 := by
    convert chainVal_zero_le_dpList xq sx5 (-51) dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_57]; ring
  have hcx_6 : (a37 (xq 21) + a38 (xq 43) + a39 (xq 10) + a40 (xq 32) + a41 (xq 54)) - (80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -24437 := by
    convert chainVal_zero_le_dpList xq sx6 (-24437) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a42 (xq 25) + a43 (xq 51) + a44 (xq 12) + a45 (xq 38)) - (96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_8 : (a46 (xq 16) + a47 (xq 33) + a48 (xq 50)) - (128 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_9 : (a49 (xq 18) + a50 (xq 37) + a51 (xq 56)) - (144 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) - (127 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy0 1 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, hq55, Yf_48, Yf_15, Yf_7, Yf_56]; ring
  have hcy_1 : (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) - (32 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList yq sy1 44 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_48, Yf_63, Yf_57, Yf_7, Yf_0]; ring
  have hcy_2 : (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) - (48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2) ≤ 9288 := by
    convert chainVal_zero_le_dpList yq sy2 9288 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (96 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) - (48 * Sy q 18 ^ 2 + 48 * Sy q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_57]; ring
  have hcy_5 : (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) - (143 * Sy q 27 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, Yf_57]; ring
  have hcy_6 : (b37 (yq 21) + b38 (yq 43) + b39 (yq 10) + b40 (yq 32) + b41 (yq 54)) - (80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ -22396 := by
    convert chainVal_zero_le_dpList yq sy6 (-22396) dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b42 (yq 25) + b43 (yq 51) + b44 (yq 12) + b45 (yq 38)) - (96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList yq sy7 (-1) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_8 : (b46 (yq 16) + b47 (yq 33) + b48 (yq 50)) - (128 * Sy q 17 ^ 2) ≤ -3200 := by
    convert chainVal_zero_le_dpList yq sy8 (-3200) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_9 : (b49 (yq 18) + b50 (yq 37) + b51 (yq 56)) - (144 * Sy q 19 ^ 2) ≤ -144 := by
    convert chainVal_zero_le_dpList yq sy9 (-144) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 272 := by
    rw [Sx_20, Sy_20, hq19, hq39, hq59, Xf_61, Xf_15, Xf_0, Yf_61, Yf_15, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 9) + m1 (q 49)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 27)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) + (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) + (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) + (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) + (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) + (a37 (xq 21) + a38 (xq 43) + a39 (xq 10) + a40 (xq 32) + a41 (xq 54)) + (a42 (xq 25) + a43 (xq 51) + a44 (xq 12) + a45 (xq 38)) + (a46 (xq 16) + a47 (xq 33) + a48 (xq 50)) + (a49 (xq 18) + a50 (xq 37) + a51 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) + (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) + (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) + (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) + (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) + (b37 (yq 21) + b38 (yq 43) + b39 (yq 10) + b40 (yq 32) + b41 (yq 54)) + (b42 (yq 25) + b43 (yq 51) + b44 (yq 12) + b45 (yq 38)) + (b46 (yq 16) + b47 (yq 33) + b48 (yq 50)) + (b49 (yq 18) + b50 (yq 37) + b51 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a5 (xq 5) + b5 (yq 5)) + (a12 (xq 6) + a20 (xq 6) + b12 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a27 (xq 8) + a33 (xq 8) + b27 (yq 8) + b33 (yq 8)) + (m0 (q 9)) + (a39 (xq 10) + b39 (yq 10)) + (a4 (xq 11) + b4 (yq 11)) + (a44 (xq 12) + b44 (yq 12)) + (a10 (xq 13) + a21 (xq 13) + b10 (yq 13) + b21 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a46 (xq 16) + b46 (yq 16)) + (a6 (xq 17) + a25 (xq 17) + a34 (xq 17) + b6 (yq 17) + b25 (yq 17) + b34 (yq 17)) + (a49 (xq 18) + b49 (yq 18)) + 0 + (a13 (xq 20) + a17 (xq 20) + b13 (yq 20) + b17 (yq 20)) + (a37 (xq 21) + b37 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a42 (xq 25) + b42 (yq 25)) + (a28 (xq 26) + a31 (xq 26) + b28 (yq 26) + b31 (yq 26)) + (m8 (q 27) + a9 (xq 27) + a22 (xq 27) + b9 (yq 27) + b22 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a40 (xq 32) + b40 (yq 32)) + (a47 (xq 33) + b47 (yq 33)) + (a14 (xq 34) + a23 (xq 34) + b14 (yq 34) + b23 (yq 34)) + 0 + 0 + (a50 (xq 37) + b50 (yq 37)) + (a45 (xq 38) + b45 (yq 38)) + 0 + 0 + (a7 (xq 41) + a11 (xq 41) + a18 (xq 41) + b7 (yq 41) + b11 (yq 41) + b18 (yq 41)) + 0 + (a38 (xq 43) + b38 (yq 43)) + (m3 (q 44) + a29 (xq 44) + a35 (xq 44) + b29 (yq 44) + b35 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a15 (xq 48) + a24 (xq 48) + b15 (yq 48) + b24 (yq 48)) + (m1 (q 49) + m7 (q 49)) + (a48 (xq 50) + b48 (yq 50)) + (a43 (xq 51) + b43 (yq 51)) + 0 + (a8 (xq 53) + a26 (xq 53) + a32 (xq 53) + b8 (yq 53) + b26 (yq 53) + b32 (yq 53)) + (a41 (xq 54) + b41 (yq 54)) + 0 + (a51 (xq 56) + b51 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a16 (xq 62) + a19 (xq 62) + a30 (xq 62) + a36 (xq 62) + b16 (yq 62) + b19 (yq 62) + b30 (yq 62) + b36 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 160 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 96 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 127 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 32 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2 + 48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2 + 96 * Sx q 21 ^ 2 + 48 * Sx q 18 ^ 2 + 2 * Sx q 9 ^ 2 + 143 * Sx q 27 ^ 2 + 45 * Sx q 9 ^ 2 + 80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2 + 128 * Sx q 17 ^ 2 + 144 * Sx q 19 ^ 2 + 127 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 32 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2 + 48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2 + 96 * Sy q 21 ^ 2 + 48 * Sy q 18 ^ 2 + 48 * Sy q 9 ^ 2 + 143 * Sy q 27 ^ 2 + 80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2 + 128 * Sy q 17 ^ 2 + 144 * Sy q 19 ^ 2) + 2464 ≤ 8 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_20, hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_10, h2d_15, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9]
end L4

namespace L5
private def U := f64 (f8 (-4520) (-4200) (-4100) (-3672) (-4040) 0 0 0) (f8 0 (-2308) (-4204) (-68) (-4232) 1316 (-1408) (-247)) (f8 (-7296) 0 0 0 0 (-2248) (-4224) 19092) (f8 (-2984) (-2308) (-4372) 0 (-3880) 27244 (-3896) 799) (f8 0 0 (-2408) 19980 (-4520) (-6984) (-2916) 18944) (f8 (-4520) (-7060) (-4520) (-744) 964 (-3624) (-4520) 28420) (f8 (-3932) (-276) (-2948) (-484) (-4520) 0 0 25676) (f8 (-2744) (-3048) (-4520) 34692 (-4520) (-2824) 0 0)
private def V := f64 (f8 0 15856 12228 10708 10708 12228 15870 0) (f8 15852 10724 8152 7000 7000 8152 10728 0) (f8 12228 8152 6056 5160 5160 6056 8152 12228) (f8 10708 7000 5160 4648 4648 5160 7000 10708) (f8 10708 7000 5160 4648 4648 5160 7000 10708) (f8 12228 8152 6056 5160 5160 6056 8152 12244) (f8 0 10728 8152 7000 7000 8152 10732 15860) (f8 0 0 12228 10708 10708 12228 15892 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 19 && s.val == 58) && !(i.val == 19 && s.val == 61)
private def m0 := f64 (f8 0 (-48) (-32) 0 0 (-32) 0 0) (f8 (-48) (-16) 0 (-32) (-32) (-52) (-20) 0) (f8 (-16) 16 (-16) 0 (-52) (-1300) (-52) (-32)) (f8 0 0 (-1892) 0 (-56) (-1892) (-756) 0) (f8 0 32 (-1892) 8 (-2868) (-1892) (-756) 0) (f8 (-32) 0 (-20) 0 (-1892) (-1300) (-56) (-32)) (f8 0 (-20) (-52) (-32) (-756) (-56) (-24) (-56)) (f8 0 0 (-32) 0 0 (-32) (-56) 0)
private def m1 := f64 (f8 0 56 32 (-272) 0 32 38 0) (f8 56 24 56 32 32 52 (-292) 0) (f8 32 56 88 32 (-3844) (-2916) 0 32) (f8 0 32 120 (-5156) (-5156) 0 (-32) 0) (f8 0 32 (-3844) 32 (-5156) 32 (-2036) 0) (f8 32 52 84 32 0 16 (-16) 16) (f8 0 20 52 32 32 (-1364) 16 48) (f8 0 0 32 0 0 32 48 0)
private def m2 := f64 (f8 0 3368 3240 3176 3176 3240 3368 0) (f8 2984 2792 2664 2600 2600 2664 2792 0) (f8 2472 2280 2152 2088 2088 2152 2280 2472) (f8 2024 1832 1704 1640 1640 1704 1832 2024) (f8 1640 1448 1320 1256 1256 1320 1448 1640) (f8 1320 1128 1000 936 936 1000 1128 1320) (f8 0 872 744 680 680 744 872 1064) (f8 0 0 0 488 488 0 680 0)
private def m3 := f64 (f8 0 (-3640) (-120) 144 144 (-1740) (-3654) 0) (f8 (-32) (-1100) (-32) 56 56 24 112 0) (f8 (-1740) 88 176 144 144 112 (-256) 112) (f8 (-56) 32 144 408 232 144 56 144) (f8 (-1084) 56 144 232 (-208) 144 32 144) (f8 (-120) (-32) 120 144 144 112 (-256) 176) (f8 0 (-232) (-144) 56 32 88 0 (-3644)) (f8 0 0 (-1740) 32 (-56) (-1740) (-3676) 0)
private def m4 := f64 (f8 0 408 320 376 288 376 640 0) (f8 (-1868) 320 232 264 264 288 376 0) (f8 (-484) 232 208 (-136) 176 200 288 440) (f8 (-84) 264 176 176 0 88 264 352) (f8 (-84) 264 176 0 (-88) 0 264 376) (f8 208 296 208 (-136) (-136) 88 232 320) (f8 0 208 296 264 264 232 320 (-1876)) (f8 0 0 264 (-84) 176 264 528 0)
private def m5 := f64 (f8 0 (-160) (-80) (-80) 0 (-428) 0 0) (f8 (-160) (-140) 0 0 80 0 (-80) 0) (f8 (-80) 0 240 240 160 (-336) 0 (-80)) (f8 (-124) 0 160 320 240 (-656) 80 0) (f8 (-124) 80 (-656) 80 160 (-656) 80 0) (f8 (-428) 0 80 (-656) 80 (-336) 0 (-80)) (f8 0 (-144) 0 80 80 0 (-80) (-160)) (f8 0 0 (-80) 0 0 (-428) (-1660) 0)
private def m6 := f64 (f8 0 160 80 0 0 80 160 0) (f8 160 80 (-852) (-1348) (-1348) 0 80 0) (f8 80 0 0 (-80) 0 (-80) 0 80) (f8 (-64) (-80) (-80) (-160) (-240) (-160) (-80) 0) (f8 (-80) (-80) (-160) (-240) (-320) (-240) (-80) 80) (f8 80 (-820) (-2068) (-160) (-2820) (-2068) (-160) 80) (f8 0 80 0 (-80) (-160) (-160) (-80) 160) (f8 0 0 80 0 80 80 160 0)
private def m7 := f64 (f8 0 2690 2200 1800 1488 1266 1132 0) (f8 3313 2734 2245 1844 1533 1310 1177 0) (f8 3446 2868 2378 1978 1666 1444 1310 1266) (f8 3669 3090 2601 2200 1889 1666 1533 1488) (f8 3980 3402 2912 2512 2200 1978 1844 1800) (f8 4381 3802 3313 2912 2601 2378 2245 2200) (f8 0 4292 3802 3402 3090 2868 2734 2690) (f8 0 0 4381 3980 3669 3446 3313 0)
private def m8 := f64 (f8 0 (-3096) (-1388) (-828) 60 32 (-80) 0) (f8 (-416) (-844) (-112) 0 0 (-80) (-192) 0) (f8 (-304) (-192) 48 112 48 32 (-80) (-1388)) (f8 (-112) 0 112 272 32 (-80) 0 (-112)) (f8 (-828) 0 112 32 (-80) 32 0 (-828)) (f8 (-1388) (-192) 0 112 0 (-16) (-192) (-1404)) (f8 0 (-848) (-112) 0 0 (-192) (-304) (-192)) (f8 0 0 0 (-828) (-828) (-1388) (-3132) 0)
private def m9 := f64 (f8 0 416 224 112 112 0 112 0) (f8 (-1556) (-76) 112 0 0 112 224 0) (f8 224 112 16 0 (-592) 0 112 224) (f8 (-60) 0 (-592) 80 (-160) (-592) 0 112) (f8 112 0 80 (-160) (-272) (-592) 0 112) (f8 192 80 (-32) (-48) (-592) (-48) 64 224) (f8 0 192 64 0 0 64 176 416) (f8 0 0 (-364) (-60) 52 224 336 0)
private def m10 := f64 (f8 0 (-280) (-160) 0 (-612) (-1140) 24 0) (f8 (-40) (-160) (-40) 120 120 24 (-632) 0) (f8 120 0 72 240 240 144 24 (-1140)) (f8 0 120 240 480 600 (-24) 120 84) (f8 (-612) 120 240 120 240 240 120 0) (f8 (-1140) (-40) 120 0 (-24) 120 0 120) (f8 0 (-632) (-40) 120 120 (-40) (-160) (-2788)) (f8 0 0 (-1140) (-612) 0 (-1140) (-2820) 0)
private def m11 := f64 (f8 0 280 120 0 0 (-356) 280 0) (f8 (-1484) (-100) 0 (-120) (-120) 0 (-104) 0) (f8 (-120) 0 (-120) (-776) 0 (-424) (-24) 120) (f8 0 (-120) (-776) (-480) (-360) (-776) (-120) 0) (f8 (-84) (-120) (-480) (-600) (-480) (-776) (-120) 0) (f8 36 (-24) (-360) (-776) (-360) (-424) 0 (-372)) (f8 0 96 (-24) (-120) (-120) 0 (-108) (-1492)) (f8 0 0 (-356) 0 0 120 280 0)
private def a0 := f8 (-35) (-70) (-35) (-70) (-70) (-35) (-70) (-35)
private def a1 := f8 35 0 35 0 35 35 0 35
private def a2 := f8 204 188 52 120 68 52 0 (-16)
private def a3 := f8 (-2784) (-2744) (-2728) (-2684) (-2636) (-2556) (-2508) (-2652)
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,4,a1⟩,⟨15,(-7),8,a2⟩,⟨7,7,4,a3⟩]
private def a4 := f8 92 188 92 20 (-4) 4 28 92
private def a5 := f8 8 0 0 8 8 0 0 (-8)
private def a6 := f8 8 8 16 8 8 0 0 0
private def a7 := f8 8 8 0 0 (-8) (-8) 0 0
private def a8 := f8 8 0 (-230) (-8) (-8) (-8) 0 (-40)
private def sx1 : List ChainStep := [⟨11,(-2),4,a4⟩,⟨5,7,0,a5⟩,⟨17,0,0,a6⟩,⟨41,0,0,a7⟩,⟨53,0,2,a8⟩]
private def a9 := f8 72 0 (-24) (-44) (-878) (-974) (-922) (-994)
private def a10 := f8 (-24) 0 24 92 92 20 (-4) (-24)
private def a11 := f8 11714 11694 11622 11598 11598 11622 11690 11714
private def a12 := f8 (-10922) (-10922) (-10922) (-10922) (-10922) (-10922) (-10922) (-10922)
private def a13 := f8 (-840) (-840) (-840) (-840) (-840) (-840) (-840) (-840)
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 6 6 6 6 6 6 6 6
private def sx2 : List ChainStep := [⟨27,7,0,a9⟩,⟨13,0,0,a10⟩,⟨41,0,6,a11⟩,⟨6,0,0,a12⟩,⟨20,0,0,a13⟩,⟨34,0,0,a14⟩,⟨48,0,0,a15⟩,⟨62,0,6,a16⟩]
private def a17 := f8 70 0 (-96) (-144) (-144) (-96) (-44) 70
private def a18 := f8 118 26 (-70) (-118) (-118) (-612) 48 96
private def a19 := f8 (-2902) (-2950) (-3046) (-3138) (-3138) (-3134) (-2972) (-2924)
private def a20 := f8 2962 2962 2962 2962 2962 2962 2962 2962
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a17⟩,⟨41,0,0,a18⟩,⟨62,0,12,a19⟩,⟨6,7,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩]
private def a25 := f8 (-2384) (-2432) (-2480) (-2528) (-2528) (-2480) (-2384) (-2376)
private def a26 := f8 2528 2480 2432 2384 2384 2432 2528 2672
private def a27 := f8 6 6 6 6 6 6 6 6
private def a28 := f8 0 0 0 0 0 0 0 0
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,7,0,a25⟩,⟨53,0,6,a26⟩,⟨8,0,0,a27⟩,⟨26,0,0,a28⟩,⟨44,0,0,a29⟩,⟨62,0,6,a30⟩]
private def a31 := f8 (-254) (-178) (-106) 110 0 (-110) (-182) (-254)
private def a32 := f8 364 292 182 (-504) 0 72 288 360
private def a33 := f8 (-110) (-110) (-110) (-110) (-110) (-110) (-110) (-110)
private def a34 := f8 0 0 0 0 0 0 0 0
private def a35 := f8 0 0 0 0 0 0 0 0
private def a36 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a31⟩,⟨53,0,18,a32⟩,⟨8,7,0,a33⟩,⟨17,0,0,a34⟩,⟨44,0,0,a35⟩,⟨62,0,0,a36⟩]
private def a37 := f8 (-1308) (-1324) (-1472) (-1296) (-912) (-128) (-112) 4
private def a38 := f8 16 0 (-116) 0 0 (-116) (-4) 16
private def a39 := f8 16 32 16 16 32 16 0 16
private def sx6 : List ChainStep := [⟨19,(-12),0,a37⟩,⟨9,7,0,a38⟩,⟨49,0,4,a39⟩]
private def a40 := f8 (-160) (-176) (-160) (-120) (-120) (-160) (-160) (-160)
private def a41 := f8 0 (-40) 0 (-40) (-40) 0 0 0
private def a42 := f8 160 160 160 160 160 160 160 160
private def a43 := f8 0 0 0 0 0 0 0 0
private def a44 := f8 (-2608) (-2608) (-2608) (-2608) (-2608) (-2644) (-2608) (-2608)
private def sx7 : List ChainStep := [⟨21,0,0,a40⟩,⟨43,0,10,a41⟩,⟨10,0,0,a42⟩,⟨32,0,0,a43⟩,⟨54,0,10,a44⟩]
private def a45 := f8 (-48) (-64) (-48) 0 0 (-176) (-64) (-48)
private def a46 := f8 48 64 48 0 0 48 64 48
private def a47 := f8 0 0 0 0 0 0 0 0
private def a48 := f8 0 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a45⟩,⟨51,0,12,a46⟩,⟨12,0,0,a47⟩,⟨38,0,12,a48⟩]
private def a49 := f8 3256 3256 3256 3256 3256 3256 3208 3256
private def a50 := f8 (-3256) (-3256) (-3256) (-3256) (-3256) (-3256) (-3256) (-3508)
private def a51 := f8 (-76) 16 16 16 16 16 16 (-76)
private def sx9 : List ChainStep := [⟨16,0,0,a49⟩,⟨33,0,0,a50⟩,⟨50,0,16,a51⟩]
private def a52 := f8 0 0 0 0 0 0 0 0
private def a53 := f8 0 0 0 0 0 0 0 0
private def a54 := f8 18 14 14 18 18 18 18 18
private def sx10 : List ChainStep := [⟨18,0,0,a52⟩,⟨37,0,0,a53⟩,⟨56,0,18,a54⟩]
private def b0 := f8 0 (-35) 0 0 (-272) 0 (-35) 0
private def b1 := f8 729 694 729 694 694 729 694 729
private def b2 := f8 (-897) (-881) (-829) (-813) (-797) (-745) (-729) (-713)
private def b3 := f8 268 220 204 76 76 32 16 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,4,b1⟩,⟨15,7,8,b2⟩,⟨7,(-7),4,b3⟩]
private def b4 := f8 16 972 696 (-232) 316 164 60 0
private def b5 := f8 (-2816) (-2780) (-2780) (-2800) (-2788) (-2780) (-2772) (-2748)
private def b6 := f8 2812 2820 2820 2812 2598 2792 2844 2880
private def b7 := f8 68 76 72 68 68 76 100 136
private def b8 := f8 (-44) (-8) (-32) (-620) (-692) (-286) 0 24
private def sy1 : List ChainStep := [⟨11,(-12),4,b4⟩,⟨5,7,0,b5⟩,⟨17,0,0,b6⟩,⟨41,0,0,b7⟩,⟨53,0,2,b8⟩]
private def b9 := f8 (-2145) (-1598) (-58) (-114) (-768) (-116) (-54) (-130)
private def b10 := f8 28 4 20 44 116 58 0 (-72)
private def b11 := f8 (-230) (-302) (-360) (-418) (-442) (-418) (-346) (-330)
private def b12 := f8 384 384 384 384 384 384 384 384
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 4638 4638 4638 4638 4638 4638 4638 4638
private def sy2 : List ChainStep := [⟨27,(-7),0,b9⟩,⟨13,0,0,b10⟩,⟨41,0,6,b11⟩,⟨6,0,0,b12⟩,⟨20,0,0,b13⟩,⟨34,0,0,b14⟩,⟨48,0,0,b15⟩,⟨62,0,6,b16⟩]
private def b17 := f8 76 10 (-86) (-138) (-138) (-86) 10 76
private def b18 := f8 (-230) (-282) (-378) (-1508) (-1484) (-364) (-268) (-216)
private def b19 := f8 66 14 (-82) (-178) (-222) (-96) 0 80
private def b20 := f8 3644 3644 3644 3644 3644 3644 3644 2768
private def b21 := f8 (-3344) (-3344) (-3344) (-3344) (-3344) (-3344) (-3344) (-3344)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b17⟩,⟨41,0,0,b18⟩,⟨62,0,12,b19⟩,⟨6,(-7),0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,0,b24⟩]
private def b25 := f8 114 20 (-28) (-30) (-30) 0 0 0
private def b26 := f8 144 48 0 0 0 0 30 28
private def b27 := f8 6 6 6 6 6 6 6 6
private def b28 := f8 0 0 (-28) 0 0 0 0 0
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,(-5),0,b25⟩,⟨53,0,6,b26⟩,⟨8,0,0,b27⟩,⟨26,0,0,b28⟩,⟨44,0,0,b29⟩,⟨62,0,6,b30⟩]
private def b31 := f8 2954 3026 3098 3204 3310 3094 3022 2950
private def b32 := f8 72 0 (-216) (-288) (-216) (-110) (-4) 68
private def b33 := f8 (-3022) (-3022) (-3022) (-3022) (-3022) (-3022) (-3022) (-3022)
private def b34 := f8 0 0 0 0 0 0 0 0
private def b35 := f8 0 0 0 0 0 0 0 0
private def b36 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b31⟩,⟨53,0,18,b32⟩,⟨8,(-5),0,b33⟩,⟨17,0,0,b34⟩,⟨44,0,0,b35⟩,⟨62,0,0,b36⟩]
private def b37 := f8 (-144) (-288) (-144) 0 0 (-1168) 0 (-236)
private def b38 := f8 0 (-16) (-16) (-16) (-16) (-16) (-16) 128
private def b39 := f8 16 0 16 0 0 16 64 144
private def sy6 : List ChainStep := [⟨19,0,0,b37⟩,⟨9,7,0,b38⟩,⟨49,0,4,b39⟩]
private def b40 := f8 (-40) 0 (-40) 0 0 (-40) 0 (-40)
private def b41 := f8 0 (-40) 0 (-40) (-40) 0 (-40) 0
private def b42 := f8 (-964) 40 40 40 40 40 40 (-964)
private def b43 := f8 (-2848) (-2848) (-2848) (-2848) (-2848) (-2848) (-2848) (-2848)
private def b44 := f8 0 0 0 0 0 (-36) 0 0
private def sy7 : List ChainStep := [⟨21,0,0,b40⟩,⟨43,0,10,b41⟩,⟨10,0,0,b42⟩,⟨32,0,0,b43⟩,⟨54,0,10,b44⟩]
private def b45 := f8 0 48 0 48 48 0 48 0
private def b46 := f8 (-192) (-240) (-192) (-240) (-240) (-192) (-240) (-192)
private def b47 := f8 192 192 192 192 192 192 192 192
private def b48 := f8 (-92) 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b45⟩,⟨51,0,12,b46⟩,⟨12,0,0,b47⟩,⟨38,0,12,b48⟩]
private def b49 := f8 0 (-48) 0 0 0 0 (-48) 0
private def b50 := f8 0 0 0 0 0 0 0 0
private def b51 := f8 (-76) 16 16 16 16 16 16 (-76)
private def sy9 : List ChainStep := [⟨16,0,0,b49⟩,⟨33,0,0,b50⟩,⟨50,0,16,b51⟩]
private def b52 := f8 (-4808) (-3932) (-3932) (-3932) (-3932) (-3932) (-3932) (-4808)
private def b53 := f8 3932 3932 3932 3932 3932 3932 3932 3776
private def b54 := f8 18 18 18 18 18 18 18 18
private def sy10 : List ChainStep := [⟨18,0,0,b52⟩,⟨37,0,0,b53⟩,⟨56,0,18,b54⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a5 (xIdx s) + b5 (yIdx s)
  | 6 => a12 (xIdx s) + a20 (xIdx s) + b12 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 9 => a38 (xIdx s) + b38 (yIdx s)
  | 10 => a42 (xIdx s) + b42 (yIdx s)
  | 11 => a4 (xIdx s) + b4 (yIdx s)
  | 12 => a47 (xIdx s) + b47 (yIdx s)
  | 13 => a10 (xIdx s) + a21 (xIdx s) + b10 (yIdx s) + b21 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a49 (xIdx s) + b49 (yIdx s)
  | 17 => a6 (xIdx s) + a25 (xIdx s) + a34 (xIdx s) + b6 (yIdx s) + b25 (yIdx s) + b34 (yIdx s)
  | 18 => a52 (xIdx s) + b52 (yIdx s)
  | 19 => m2 s + a37 (xIdx s) + b37 (yIdx s)
  | 20 => a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 21 => a40 (xIdx s) + b40 (yIdx s)
  | 22 => m3 s
  | 24 => m5 s
  | 25 => a45 (xIdx s) + b45 (yIdx s)
  | 26 => a28 (xIdx s) + a31 (xIdx s) + b28 (yIdx s) + b31 (yIdx s)
  | 27 => m7 s + a9 (xIdx s) + a22 (xIdx s) + b9 (yIdx s) + b22 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a43 (xIdx s) + b43 (yIdx s)
  | 33 => a50 (xIdx s) + b50 (yIdx s)
  | 34 => a14 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b23 (yIdx s)
  | 37 => a53 (xIdx s) + b53 (yIdx s)
  | 38 => a48 (xIdx s) + b48 (yIdx s)
  | 41 => a7 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b7 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 43 => a41 (xIdx s) + b41 (yIdx s)
  | 44 => m1 s + a29 (xIdx s) + a35 (xIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 45 => m4 s
  | 48 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 49 => m6 s + a39 (xIdx s) + b39 (yIdx s)
  | 50 => a51 (xIdx s) + b51 (yIdx s)
  | 51 => a46 (xIdx s) + b46 (yIdx s)
  | 53 => a8 (xIdx s) + a26 (xIdx s) + a32 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | 54 => a44 (xIdx s) + b44 (yIdx s)
  | 56 => a54 (xIdx s) + b54 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a16 (xIdx s) + a19 (xIdx s) + a30 (xIdx s) + a36 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 552346 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s : Fin 64, okS s = true → okP 19 s = true → m2 s - 8 * ((X s + (-12)) ^ 2 + (Y s + 0) ^ 2) ≤ 280 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m3 s1 + m4 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 320 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m5 s1 + m6 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m7 s - 11 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 1125 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -2772 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 24 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 20 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -2618 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -164 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 60 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 4720 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -2858 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq35 : q 35 = 57) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) (hne_19_58 : q 19 ≠ 58) (hne_19_61 : q 19 ≠ 61) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 19 then Or.inr (fun e => hne_19_58 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 19 then Or.inr (fun e => hne_19_61 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 552346 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m2 (q 19) - 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 280 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide)) (hokP 19)
    have hsx : Sx q 20 = X (q 19) + (-12) := by rw [Sx_20, hq39, hq59, Xf_15, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + 0 := by rw [Sy_20, hq39, hq59, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m3 (q 22) + m4 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 320 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m5 (q 24) + m6 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m7 (q 27) - 11 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 1125 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m8 (q 28) + m9 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) - (4 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -2772 := by
    convert chainVal_zero_le_dpList xq sx0 (-2772) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, hq55, Xf_48, Xf_15, Xf_7, Xf_56]; ring
  have hcx_1 : (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) - (4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx1 24 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_48, Xf_63, Xf_57, Xf_7, Xf_0]; ring
  have hcx_2 : (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) - (6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) - (6 * Sx q 18 ^ 2 + 6 * Sx q 9 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList xq sx4 (-6) dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_57]; ring
  have hcx_5 : (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) - (18 * Sx q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_57]; ring
  have hcx_6 : (a37 (xq 19) + a38 (xq 9) + a39 (xq 49)) - (4 * Sx q 10 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx6 20 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq39, hq59, Xf_63, Xf_15, Xf_0]; ring
  have hcx_7 : (a40 (xq 21) + a41 (xq 43) + a42 (xq 10) + a43 (xq 32) + a44 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -2618 := by
    convert chainVal_zero_le_dpList xq sx7 (-2618) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a45 (xq 25) + a46 (xq 51) + a47 (xq 12) + a48 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a49 (xq 16) + a50 (xq 33) + a51 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a52 (xq 18) + a53 (xq 37) + a54 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) - (4 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -164 := by
    convert chainVal_zero_le_dpList yq sy0 (-164) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, hq55, Yf_48, Yf_15, Yf_7, Yf_56]; ring
  have hcy_1 : (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) - (4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ 60 := by
    convert chainVal_zero_le_dpList yq sy1 60 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_48, Yf_63, Yf_57, Yf_7, Yf_0]; ring
  have hcy_2 : (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) - (6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ 4720 := by
    convert chainVal_zero_le_dpList yq sy2 4720 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) - (6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList yq sy4 (-6) dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_57]; ring
  have hcy_5 : (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) - (18 * Sy q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, Yf_57]; ring
  have hcy_6 : (b37 (yq 19) + b38 (yq 9) + b39 (yq 49)) - (4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq39, hq59, Yf_63, Yf_15, Yf_0]; ring
  have hcy_7 : (b40 (yq 21) + b41 (yq 43) + b42 (yq 10) + b43 (yq 32) + b44 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -2858 := by
    convert chainVal_zero_le_dpList yq sy7 (-2858) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b45 (yq 25) + b46 (yq 51) + b47 (yq 12) + b48 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b49 (yq 16) + b50 (yq 33) + b51 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b52 (yq 18) + b53 (yq 37) + b54 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 19)) + (m3 (q 22) + m4 (q 45)) + (m5 (q 24) + m6 (q 49)) + (m7 (q 27)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) + (a4 (xq 11) + a5 (xq 5) + a6 (xq 17) + a7 (xq 41) + a8 (xq 53)) + (a9 (xq 27) + a10 (xq 13) + a11 (xq 41) + a12 (xq 6) + a13 (xq 20) + a14 (xq 34) + a15 (xq 48) + a16 (xq 62)) + (a17 (xq 20) + a18 (xq 41) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 17) + a26 (xq 53) + a27 (xq 8) + a28 (xq 26) + a29 (xq 44) + a30 (xq 62)) + (a31 (xq 26) + a32 (xq 53) + a33 (xq 8) + a34 (xq 17) + a35 (xq 44) + a36 (xq 62)) + (a37 (xq 19) + a38 (xq 9) + a39 (xq 49)) + (a40 (xq 21) + a41 (xq 43) + a42 (xq 10) + a43 (xq 32) + a44 (xq 54)) + (a45 (xq 25) + a46 (xq 51) + a47 (xq 12) + a48 (xq 38)) + (a49 (xq 16) + a50 (xq 33) + a51 (xq 50)) + (a52 (xq 18) + a53 (xq 37) + a54 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) + (b4 (yq 11) + b5 (yq 5) + b6 (yq 17) + b7 (yq 41) + b8 (yq 53)) + (b9 (yq 27) + b10 (yq 13) + b11 (yq 41) + b12 (yq 6) + b13 (yq 20) + b14 (yq 34) + b15 (yq 48) + b16 (yq 62)) + (b17 (yq 20) + b18 (yq 41) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 17) + b26 (yq 53) + b27 (yq 8) + b28 (yq 26) + b29 (yq 44) + b30 (yq 62)) + (b31 (yq 26) + b32 (yq 53) + b33 (yq 8) + b34 (yq 17) + b35 (yq 44) + b36 (yq 62)) + (b37 (yq 19) + b38 (yq 9) + b39 (yq 49)) + (b40 (yq 21) + b41 (yq 43) + b42 (yq 10) + b43 (yq 32) + b44 (yq 54)) + (b45 (yq 25) + b46 (yq 51) + b47 (yq 12) + b48 (yq 38)) + (b49 (yq 16) + b50 (yq 33) + b51 (yq 50)) + (b52 (yq 18) + b53 (yq 37) + b54 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a5 (xq 5) + b5 (yq 5)) + (a12 (xq 6) + a20 (xq 6) + b12 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a27 (xq 8) + a33 (xq 8) + b27 (yq 8) + b33 (yq 8)) + (a38 (xq 9) + b38 (yq 9)) + (a42 (xq 10) + b42 (yq 10)) + (a4 (xq 11) + b4 (yq 11)) + (a47 (xq 12) + b47 (yq 12)) + (a10 (xq 13) + a21 (xq 13) + b10 (yq 13) + b21 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a49 (xq 16) + b49 (yq 16)) + (a6 (xq 17) + a25 (xq 17) + a34 (xq 17) + b6 (yq 17) + b25 (yq 17) + b34 (yq 17)) + (a52 (xq 18) + b52 (yq 18)) + (m2 (q 19) + a37 (xq 19) + b37 (yq 19)) + (a13 (xq 20) + a17 (xq 20) + b13 (yq 20) + b17 (yq 20)) + (a40 (xq 21) + b40 (yq 21)) + (m3 (q 22)) + 0 + (m5 (q 24)) + (a45 (xq 25) + b45 (yq 25)) + (a28 (xq 26) + a31 (xq 26) + b28 (yq 26) + b31 (yq 26)) + (m7 (q 27) + a9 (xq 27) + a22 (xq 27) + b9 (yq 27) + b22 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a43 (xq 32) + b43 (yq 32)) + (a50 (xq 33) + b50 (yq 33)) + (a14 (xq 34) + a23 (xq 34) + b14 (yq 34) + b23 (yq 34)) + 0 + 0 + (a53 (xq 37) + b53 (yq 37)) + (a48 (xq 38) + b48 (yq 38)) + 0 + 0 + (a7 (xq 41) + a11 (xq 41) + a18 (xq 41) + b7 (yq 41) + b11 (yq 41) + b18 (yq 41)) + 0 + (a41 (xq 43) + b41 (yq 43)) + (m1 (q 44) + a29 (xq 44) + a35 (xq 44) + b29 (yq 44) + b35 (yq 44)) + (m4 (q 45)) + 0 + 0 + (a15 (xq 48) + a24 (xq 48) + b15 (yq 48) + b24 (yq 48)) + (m6 (q 49) + a39 (xq 49) + b39 (yq 49)) + (a51 (xq 50) + b51 (yq 50)) + (a46 (xq 51) + b46 (yq 51)) + 0 + (a8 (xq 53) + a26 (xq 53) + a32 (xq 53) + b8 (yq 53) + b26 (yq 53) + b32 (yq 53)) + (a44 (xq 54) + b44 (yq 54)) + 0 + (a54 (xq 56) + b54 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a16 (xq 62) + a19 (xq 62) + a30 (xq 62) + a36 (xq 62) + b16 (yq 62) + b19 (yq 62) + b30 (yq 62) + b36 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 11 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 4 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 6 * Sx q 9 ^ 2 + 18 * Sx q 27 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 4 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2 + 18 * Sy q 27 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 36 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_20, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L5

namespace L6
private def U := f64 (f8 (-4394) (-4074) (-3974) (-3546) (-3914) 0 (-3878) 0) (f8 (-3103) (-2186) 0 (-18) 0 0 (-1334) (-882)) (f8 0 (-1) (-3806) 3028 (-526) (-2246) (-4354) 19092) (f8 (-2986) 0 (-1085) 0 (-3866) 27244 (-3770) 1) (f8 0 (-9866) (-2286) 19980 (-4394) (-2926) (-6800) 0) (f8 (-4394) 0 (-4394) (-646) 1074 (-2922) (-4394) 28420) (f8 0 0 0 (-2668) (-4394) 3225 (-9186) 25676) (f8 (-2604) (-2810) (-4394) 34692 (-4394) (-2698) 1 2013)
private def V := f64 (f8 0 15761 12130 10586 10586 12130 15826 0) (f8 15749 10602 8026 6874 6874 8026 10586 15775) (f8 12130 8026 5930 5034 5034 5930 8026 12130) (f8 10586 6874 5034 4522 4522 5034 6874 10586) (f8 10586 6874 5034 4522 4522 5034 6874 10586) (f8 12130 8026 5930 5034 5034 5930 8026 12194) (f8 0 10610 8026 6874 6874 8026 10603 15714) (f8 0 0 12130 10586 10586 12130 15697 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 39 && s.val == 15)
private def m0 := f64 (f8 0 0 16 48 80 48 80 0) (f8 0 32 0 (-704) 48 80 48 48) (f8 32 0 (-32) 0 80 112 48 16) (f8 80 16 (-1840) 16 48 80 (-704) 48) (f8 48 (-704) (-1840) 48 16 (-1840) 16 48) (f8 16 48 (-1248) 16 48 80 48 16) (f8 0 49 (-368) 48 80 48 31 (-1)) (f8 0 0 16 48 48 16 (-1) 0)
private def m1 := f64 (f8 0 1 (-16) (-48) (-48) (-16) (-17) 0) (f8 1 (-31) (-48) (-2056) (-48) (-17) (-304) (-17)) (f8 (-16) (-1388) (-80) (-48) (-16) (-2936) (-1388) (-16)) (f8 (-48) (-16) (-3864) (-16) (-5172) (-16) (-16) (-48)) (f8 (-48) (-48) (-80) (-48) (-16) 16 (-2060) (-80)) (f8 (-16) (-80) (-112) (-80) (-48) 32 (-1388) (-80)) (f8 0 (-48) (-80) (-48) (-16) 0 (-365) 0) (f8 0 0 (-48) (-80) (-48) (-16) 0 0)
private def m2 := f64 (f8 0 456 368 312 400 368 (-3480) 0) (f8 520 (-848) 280 312 312 0 192 (-3429)) (f8 (-1512) 344 368 400 400 368 200 112) (f8 288 312 400 400 48 400 288 (-832)) (f8 200 288 400 400 312 400 288 (-832)) (f8 288 344 432 400 400 368 280 288) (f8 0 432 344 312 288 280 (-849) (-3368)) (f8 0 0 312 (-832) 200 288 376 0)
private def m3 := f64 (f8 0 (-376) (-288) (-200) (-224) (-1088) (-2544) 0) (f8 (-200) (-288) (-280) (-312) (-312) (-344) (-432) (-2493)) (f8 (-1088) (-280) (-368) (-400) (-400) (-432) (-344) (-288)) (f8 (-664) (-312) (-400) (-312) (-1320) (-400) (-312) (-200)) (f8 (-200) (-312) (-712) (-312) (-400) (-400) (-312) (-288)) (f8 (-112) (-280) (-368) (-712) (-400) (-368) (-344) (-432)) (f8 0 (-192) (-280) (-312) (-312) (-280) (-432) (-520)) (f8 0 0 (-368) (-400) (-312) (-1088) (-456) 0)
private def m4 := f64 (f8 0 (-32) 48 80 0 48 (-1592) 0) (f8 80 48 128 160 80 128 48 0) (f8 160 128 (-208) 240 304 208 128 48) (f8 200 64 200 0 128 144 64 0) (f8 120 200 280 128 (-1232) 128 64 80) (f8 48 128 200 120 128 48 128 (-392)) (f8 0 48 128 200 208 128 168 88) (f8 0 0 48 120 0 48 128 0)
private def m5 := f64 (f8 0 (-8) 72 (-8) 0 72 152 0) (f8 32 (-48) (-8) (-88) (-80) (-8) 72 152) (f8 72 (-8) 72 (-2816) 0 (-2064) (-712) 72) (f8 40 56 (-2744) 72 (-3896) (-2744) (-80) 0) (f8 120 56 (-24) (-104) (-3968) (-2816) 0 (-80)) (f8 72 (-816) (-104) (-184) (-2832) (-2064) (-8) (-40)) (f8 0 72 (-24) (-104) (-40) (-8) 72 40) (f8 0 0 72 120 40 72 152 0)
private def m6 := f64 (f8 0 2925 2397 1965 1629 1389 1245 0) (f8 3597 2973 2445 2013 1677 1437 1293 1245) (f8 3741 3117 2589 2157 1821 1581 1437 1389) (f8 3981 3357 2829 2397 2061 1821 1677 1629) (f8 4317 3693 3165 2733 2397 2157 2013 1965) (f8 4749 4125 3597 3165 2829 2589 2445 2397) (f8 0 4653 4125 3693 3357 3117 2973 2925) (f8 0 0 4749 4317 3981 3741 3597 0)
private def m7 := f64 (f8 0 (-3015) (-112) 0 0 112 (-3080) 0) (f8 224 (-736) 0 112 112 0 (-720) (-3029)) (f8 112 0 112 224 224 112 0 (-1304)) (f8 112 112 224 560 560 32 112 176) (f8 0 112 224 224 336 32 112 64) (f8 (-112) 0 112 112 224 112 0 112) (f8 0 (-744) 0 112 112 0 112 (-2968)) (f8 0 0 (-112) (-720) (-720) (-1304) 224 0)
private def m8 := f64 (f8 0 (-224) (-112) 0 0 112 (-1768) 0) (f8 0 (-112) 0 (-112) (-112) 0 (-176) (-1717)) (f8 (-112) 0 (-112) (-224) (-112) (-112) 0 112) (f8 (-64) (-112) (-704) (-1408) (-448) (-336) (-112) 0) (f8 (-176) (-112) (-704) (-1408) (-560) (-448) (-112) (-112)) (f8 (-64) 0 (-336) (-448) (-704) (-336) 0 (-112)) (f8 0 112 0 (-112) (-112) 0 (-112) (-224)) (f8 0 0 (-112) 0 0 112 0 0)
private def m9 := f64 (f8 0 0 (-1168) (-616) 0 (-1168) (-2880) 0) (f8 0 (-632) 0 120 120 0 (-616) (-2829)) (f8 (-1168) 0 120 0 120 120 0 (-1168)) (f8 0 120 240 120 (-504) (-24) 120 (-616)) (f8 0 120 240 240 120 240 120 (-616)) (f8 120 0 120 120 0 120 0 (-1232)) (f8 0 (-120) 0 120 120 0 (-120) 0) (f8 0 0 (-120) (-616) 0 120 0 0)
private def m10 := f64 (f8 0 0 (-120) 0 0 120 (-1584) 0) (f8 0 120 0 (-120) (-120) (-24) 120 (-1533)) (f8 120 0 (-424) 0 (-776) (-424) 0 (-384)) (f8 0 (-120) (-776) (-120) (-1512) (-240) (-120) 0) (f8 0 (-120) (-120) (-1512) (-1512) (-776) (-120) 0) (f8 (-384) 0 (-120) (-776) 0 (-120) 0 120) (f8 0 120 0 (-120) (-120) 0 120 (-1472)) (f8 0 0 120 0 0 120 (-1455) 0)
private def a0 := f8 878 845 879 631 815 878 878 879
private def a1 := f8 (-1167) (-1167) (-1166) (-1166) (-1103) (-1167) (-1167) (-1166)
private def a2 := f8 160 128 96 64 32 0 (-32) (-64)
private def a3 := f8 (-2778) (-2714) (-2714) (-2698) (-2650) (-2586) (-2522) (-2394)
private def a4 := f8 536 536 440 (-16) 0 376 808 873
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,7,a1⟩,⟨15,(-7),8,a2⟩,⟨7,12,0,a3⟩,⟨39,0,4,a4⟩]
private def a5 := f8 77 188 92 20 (-4) 4 28 77
private def a6 := f8 8 0 0 (-8) (-8) 0 0 (-8)
private def a7 := f8 16 8 8 0 0 0 (-8) (-8)
private def a8 := f8 0 0 (-8) (-8) (-16) (-16) (-8) (-8)
private def a9 := f8 8 0 0 (-8) (-8) (-8) 0 (-8)
private def sx1 : List ChainStep := [⟨11,(-2),4,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,2,a9⟩]
private def a10 := f8 (-34) 0 (-24) (-41) (-41) (-1251) (-1619) (-1245)
private def a11 := f8 0 34 34 58 58 34 17 41
private def a12 := f8 (-34) (-51) (-75) (-75) (-51) (-51) (-27) 7
private def a13 := f8 17 17 17 17 17 17 17 17
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,7,0,a10⟩,⟨13,0,0,a11⟩,⟨41,0,6,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,0,a17⟩]
private def a18 := f8 (-122) (-242) (-260) (-284) (-284) (-252) (-218) (-122)
private def a19 := f8 29 3 (-698) (-133) (-1346) (-96) 0 32
private def a20 := f8 293 255 96 0 0 96 259 296
private def a21 := f8 (-909) (-29) (-29) (-29) (-29) (-29) (-29) (-29)
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 (-4686) (-3806) (-3806) (-3806) (-3806) (-3806) (-3806) (-3806)
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,12,a20⟩,⟨6,7,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,6,a25⟩]
private def a26 := f8 512 300 436 388 388 436 532 505
private def a27 := f8 (-382) (-430) (-458) (-506) (-506) (-458) (-362) (-225)
private def a28 := f8 0 0 0 0 0 0 0 0
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def a31 := f8 1438 1438 1438 1438 1438 1438 1438 1438
private def sx4 : List ChainStep := [⟨17,7,0,a26⟩,⟨53,0,6,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,0,a31⟩]
private def a32 := f8 (-296) (-159) (-91) 0 68 (-99) (-171) (-242)
private def a33 := f8 84 12 (-380) (-813) (-159) (-91) 0 68
private def a34 := f8 63 111 107 107 107 107 111 159
private def a35 := f8 (-53) (-65) (-57) (-57) (-57) (-53) (-27) 0
private def a36 := f8 40 44 40 40 40 40 88 101
private def a37 := f8 10 10 6 6 6 19 67 67
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,17,a33⟩,⟨8,7,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,6,a37⟩]
private def a38 := f8 (-2230) (-2230) (-2358) (-2406) (-2422) (-2438) (-2374) (-2230)
private def a39 := f8 2614 2406 2278 2230 2214 2278 2422 2406
private def a40 := f8 24 24 8 24 24 8 24 24
private def a41 := f8 (-16) (-16) 0 (-88) (-16) 0 (-33) (-16)
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,8,a39⟩,⟨9,7,0,a40⟩,⟨49,0,4,a41⟩]
private def a42 := f8 (-40) 0 0 40 40 0 0 (-40)
private def a43 := f8 0 (-40) (-40) (-80) (-80) (-40) (-40) 0
private def a44 := f8 40 40 40 40 40 40 40 40
private def a45 := f8 (-6680) (-6680) (-6680) (-6680) (-6680) (-6680) (-6680) (-6680)
private def a46 := f8 6690 6690 6665 6690 6690 6665 6673 6690
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,10,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,10,a46⟩]
private def a47 := f8 (-31) (-31) (-48) 0 0 (-48) (-48) (-31)
private def a48 := f8 (-17) 0 0 (-48) (-48) 0 (-17) (-17)
private def a49 := f8 (-5034) (-4010) (-3962) (-3962) (-3962) (-3962) (-4010) (-4010)
private def a50 := f8 4058 4010 4010 4010 4010 4010 4010 3914
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,12,a48⟩,⟨12,0,0,a49⟩,⟨38,0,12,a50⟩]
private def a51 := f8 (-3962) (-3962) (-3962) (-3962) (-3962) (-3962) (-3962) (-5034)
private def a52 := f8 7168 7168 7168 7168 7168 7168 7168 6912
private def a53 := f8 (-3190) (-3190) (-3190) (-3270) (-3270) (-3190) (-3190) (-3286)
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,16,a53⟩]
private def a54 := f8 (-880) 0 0 0 0 0 0 (-880)
private def a55 := f8 0 0 0 0 0 0 0 0
private def a56 := f8 18 18 18 18 18 18 18 18
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,18,a56⟩]
private def b0 := f8 (-17) (-33) (-16) (-9) (-24) (-17) 0 (-16)
private def b1 := f8 16 0 17 24 (-231) 16 33 17
private def b2 := f8 (-112) (-96) (-48) 0 48 96 295 343
private def b3 := f8 448 320 288 240 192 144 128 112
private def b4 := f8 189 320 208 (-728) (-744) 32 16 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,15,b1⟩,⟨15,7,8,b2⟩,⟨7,(-14),0,b3⟩,⟨39,0,4,b4⟩]
private def b5 := f8 64 775 (-9) (-145) 127 (-9) (-113) 0
private def b6 := f8 (-2678) (-2654) (-2654) (-2662) (-2678) (-2654) (-2654) (-2622)
private def b7 := f8 (-10) (-22) 14 (-182) (-192) (-36) 0 46
private def b8 := f8 2540 2548 2540 2540 1371 2548 2572 2580
private def b9 := f8 (-32) (-8) (-16) (-593) (-531) (-110) 0 24
private def sy1 : List ChainStep := [⟨11,(-12),4,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,2,b9⟩]
private def b10 := f8 (-141) (-1632) (-99) (-82) (-681) (-41) (-17) 0
private def b11 := f8 (-1944) (-1927) (-1910) (-1886) (-1869) (-1938) (-1920) (-1944)
private def b12 := f8 1869 1845 1818 1794 1811 1828 1852 1869
private def b13 := f8 75 75 75 75 75 75 75 (-233)
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),0,b10⟩,⟨13,0,0,b11⟩,⟨41,0,6,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,6,b17⟩]
private def b18 := f8 24 (-3) (-99) (-138) (-138) (-114) (-18) 24
private def b19 := f8 18 (-21) (-123) (-162) (-162) (-120) (-24) 0
private def b20 := f8 141 96 0 (-38) (-38) 3 99 123
private def b21 := f8 9 9 9 9 9 9 9 9
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,12,b20⟩,⟨6,(-7),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 98 6 (-46) (-50) (-40) 4 0 10
private def b27 := f8 138 46 (-6) (-10) 0 (-4) 40 50
private def b28 := f8 (-190) 2 (-2) (-6) (-6) (-2) 2 (-2)
private def b29 := f8 (-4) (-8) (-12) (-16) (-16) (-12) (-8) (-12)
private def b30 := f8 4 0 (-4) (-8) (-8) (-4) 0 (-4)
private def b31 := f8 18 14 10 6 6 10 14 10
private def sy4 : List ChainStep := [⟨17,(-5),0,b26⟩,⟨53,0,6,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,6,b31⟩]
private def b32 := f8 (-217) (-145) 0 215 143 (-63) (-134) (-206)
private def b33 := f8 134 63 (-143) (-215) (-286) (-215) 0 145
private def b34 := f8 0 0 0 0 0 0 0 (-188)
private def b35 := f8 72 72 72 72 72 72 72 72
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,17,b33⟩,⟨8,(-5),0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,0,b37⟩]
private def b38 := f8 272 176 64 0 16 64 112 208
private def b39 := f8 64 (-32) (-144) (-208) (-192) (-144) (-48) 0
private def b40 := f8 (-24) (-40) (-24) (-24) (-8) (-8) 8 8
private def b41 := f8 (-138) (-138) (-122) (-138) (-122) (-122) (-242) (-90)
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,8,b39⟩,⟨9,7,0,b40⟩,⟨49,0,4,b41⟩]
private def b42 := f8 (-80) (-40) (-40) 0 0 (-40) (-40) (-80)
private def b43 := f8 40 0 0 (-40) (-40) 0 0 40
private def b44 := f8 (-3918) (-3918) (-3918) (-3918) (-3918) (-3918) (-3918) (-3918)
private def b45 := f8 3958 3958 3958 3958 3958 3958 3958 3958
private def b46 := f8 10 3 10 10 10 (-5) 10 10
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,10,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,10,b46⟩]
private def b47 := f8 (-2186) (-2155) (-2203) (-2155) (-2155) (-2203) (-2155) (-2186)
private def b48 := f8 2138 2107 2155 2107 2107 2155 2107 2138
private def b49 := f8 48 48 48 48 48 48 48 48
private def b50 := f8 0 0 0 0 0 0 0 (-96)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,12,b48⟩,⟨12,0,0,b49⟩,⟨38,0,12,b50⟩]
private def b51 := f8 (-1024) 48 48 48 48 48 0 0
private def b52 := f8 (-688) (-432) (-432) (-432) (-432) (-432) (-432) (-432)
private def b53 := f8 384 400 400 400 400 400 400 400
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,16,b53⟩]
private def b54 := f8 (-880) 0 0 0 0 0 0 0
private def b55 := f8 0 0 0 0 0 0 0 0
private def b56 := f8 0 0 0 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,18,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => a5 (xIdx s) + b5 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => a7 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m2 s
  | 24 => m4 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => m6 s + a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m7 s
  | 30 => m9 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m1 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m3 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m5 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m8 s
  | 61 => m10 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 554328 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m4 s1 + m5 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 120 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m6 s - 12 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 1197 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m7 s1 + m8 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m9 s1 + m10 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -2515 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 8 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -3812 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1438 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 15 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -176 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 15 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ -154 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -18 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq35 : q 35 = 57) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) (hne_39_15 : q 39 ≠ 15) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact (if h : i = 39 then Or.inr (fun e => hne_39_15 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 554328 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m2 (q 22) + m3 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m4 (q 24) + m5 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 120 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m6 (q 27) - 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 1197 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m7 (q 28) + m8 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m9 (q 30) + m10 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (7 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -2515 := by
    convert chainVal_zero_le_dpList xq sx0 (-2515) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_48, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx1 8 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_48, Xf_63, Xf_57, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (6 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, hq55, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (12 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2) ≤ -3812 := by
    convert chainVal_zero_le_dpList xq sx3 (-3812) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq55, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (6 * Sx q 18 ^ 2) ≤ 1438 := by
    convert chainVal_zero_le_dpList xq sx4 1438 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq35, Xf_57]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (17 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList xq sx5 15 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_57]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy0 4 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_48, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ -176 := by
    convert chainVal_zero_le_dpList yq sy1 (-176) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_48, Yf_63, Yf_57, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList yq sy2 (-6) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_57]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (17 * Sy q 27 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy5 15 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, Yf_57]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ -154 := by
    convert chainVal_zero_le_dpList yq sy6 (-154) dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ -18 := by
    convert chainVal_zero_le_dpList yq sy10 (-18) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 24) + m5 (q 49)) + (m6 (q 27)) + (m7 (q 28) + m8 (q 57)) + (m9 (q 30) + m10 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (a5 (xq 11) + b5 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (a7 (xq 17) + a26 (xq 17) + a35 (xq 17) + b7 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m2 (q 22)) + 0 + (m4 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (m6 (q 27) + a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m7 (q 28)) + 0 + (m9 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a43 (xq 43) + b43 (yq 43)) + (m1 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m5 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + 0 + (a56 (xq 56) + b56 (yq 56)) + (m8 (q 57)) + 0 + 0 + 0 + (m10 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b20 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 7 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 6 * Sx q 14 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2 + 6 * Sx q 18 ^ 2 + 17 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2 + 17 * Sy q 27 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 36 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L6

namespace L7
private def U := f64 (f8 (-8160) (-7520) (-7320) (-6464) (-7200) 0 (-6632) 270) (f8 1 0 0 0 0 0 (-3588) 0) (f8 (-11951) 1 (-12208) 0 0 (-11658) (-8080) 38184) (f8 (-5088) 0 0 (-3946) (-6880) 54488 (-6960) 1) (f8 (-4816) 0 0 39960 (-8160) 0 0 0) (f8 (-8160) 8910 (-8160) 0 1 (-5216) (-8160) 56840) (f8 (-6984) 1 (-5897) (-353) (-8160) 1 1 51352) (f8 (-4501) (-5216) (-8160) 69384 (-8160) (-4720) 0 3135)
private def V := f64 (f8 0 30697 23553 20465 20465 23553 30993 0) (f8 30547 20465 15424 13120 13120 15424 20576 31116) (f8 23553 15424 11232 9440 9440 11232 15424 23553) (f8 20465 13120 9440 8416 8416 9440 13120 20465) (f8 20465 13120 9440 8416 8416 9440 13120 20465) (f8 23553 15424 11232 9440 9440 11232 15424 23553) (f8 0 20486 15424 13120 13120 15424 20577 0) (f8 0 30678 23625 20465 20465 23636 30745 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 48 && s.val != 55 && s.val != 56 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 1168 1040 976 976 1040 1168 0) (f8 1040 848 720 656 656 720 848 1040) (f8 784 592 464 400 400 464 592 784) (f8 592 400 272 208 208 272 400 592) (f8 464 272 144 80 80 144 272 464) (f8 400 208 80 16 16 80 208 400) (f8 0 208 80 16 16 80 208 0) (f8 0 272 144 80 80 144 272 0)
private def m1 := f64 (f8 0 1659 1723 1723 1787 1657 1593 0) (f8 1787 1723 1787 1787 1723 1721 1657 0) (f8 1738 1802 (-948) 1851 1787 1723 1787 1723) (f8 1802 1866 1864 1787 (-4084) (-2132) 1595 1787) (f8 1800 1864 (-2132) (-4084) 1531 (-2132) 1531 1723) (f8 1736 1800 (-948) (-2132) 1595 1531 1595 1611) (f8 0 1736 1800 140 1787 1689 1611 0) (f8 0 1800 1736 1753 1817 1625 1561 0)
private def m2 := f64 (f8 0 0 (-192) (-752) (-192) (-174) (-338) 0) (f8 14 (-64) (-162) (-226) (-174) (-238) (-174) (-442)) (f8 (-288) (-34) (-98) (-162) (-110) (-174) (-3010) (-174)) (f8 (-162) (-98) 94 (-10592) (-10592) (-238) (-4354) (-238)) (f8 (-226) (-162) (-98) (-10592) (-10592) (-7968) (-4354) (-241)) (f8 (-162) (-226) (-6114) (-226) (-7970) (-6114) (-3013) (-177)) (f8 0 (-162) (-159) (-162) (-4357) (-3013) (-177) 0) (f8 0 (-31) (-162) (-226) (-162) (-162) (-98) 0)
private def m3 := f64 (f8 0 (-57) (-104) (-104) (-57) 0 114 0) (f8 (-57) (-57) (-170) (-227) (-227) (-2157) (-57) 114) (f8 0 (-170) (-284) (-341) (-341) (-284) (-2192) 0) (f8 (-90) (-227) (-341) (-397) (-397) (-6575) (-227) (-57)) (f8 (-147) (-260) (-341) (-9064) (-397) (-341) (-227) (-425)) (f8 (-147) (-260) (-5153) (-6721) (-6700) (-284) (-2338) 0) (f8 0 (-203) (-260) (-3451) (-3429) (-170) (-57) 0) (f8 0 (-90) (-147) (-147) (-90) 0 114 0)
private def m4 := f64 (f8 0 (-80) (-194) (-1598) (-1583) (-663) (-80) 0) (f8 0 (-170) (-284) (-6337) (-341) (-284) (-170) 0) (f8 (-170) (-227) (-341) (-397) (-397) (-8234) (-227) (-57)) (f8 (-284) (-284) (-341) (-13346) (-397) (-10347) (-227) (-57)) (f8 (-341) (-293) (-341) (-341) (-341) (-9056) (-170) 0) (f8 (-341) (-293) (-341) (-341) (-284) (-227) (-4360) 57) (f8 0 (-236) (-284) (-284) (-227) (-114) 0 0) (f8 0 (-123) (-170) (-170) (-114) 0 170 0)
private def m5 := f64 (f8 0 688 576 (-1585) 448 272 (-6929) 0) (f8 (-6483) 864 688 576 624 0 0 (-7052)) (f8 (-2945) 0 736 800 800 864 0 (-2945)) (f8 624 624 800 96 96 800 576 400) (f8 448 624 800 976 976 800 624 (-1585)) (f8 (-2945) 448 736 800 800 736 560 (-2945)) (f8 0 384 0 576 624 560 736 0) (f8 0 (-6614) 736 800 800 (-3028) 912 0)
private def m6 := f64 (f8 0 (-912) (-736) (-1249) (-800) (-736) (-560) 0) (f8 (-560) (-1249) (-560) (-624) (-624) (-560) (-384) (-5180)) (f8 (-2097) (-560) (-976) (-1424) (-800) (-976) (-560) (-272)) (f8 (-1249) (-624) (-800) (-2640) (-2640) (-1424) (-624) (-448)) (f8 (-400) (-624) (-800) (-2640) (-2640) (-1424) (-624) (-1249)) (f8 (-224) (-688) (-864) (-800) (-800) (-736) (-688) (-2097)) (f8 0 (-512) (-688) (-624) (-624) (-688) (-864) 0) (f8 0 (-4742) (-272) (-448) (-400) (-2180) (-688) 0)
private def m7 := f64 (f8 0 (-320) (-160) 0 0 (-833) (-3409) 0) (f8 0 (-160) 0 0 160 0 (-160) 0) (f8 (-160) 0 160 (-1312) (-1312) 160 0 (-160)) (f8 0 160 0 (-160) 0 (-1312) 160 0) (f8 0 160 (-1312) (-2720) 320 (-1312) (-128) 0) (f8 (-160) 0 160 (-1312) (-1312) 160 0 (-160)) (f8 0 (-160) 0 160 (-128) 0 (-160) 0) (f8 0 (-320) (-160) 0 (-160) (-160) (-320) 0)
private def m8 := f64 (f8 0 320 160 160 0 160 320 0) (f8 320 160 0 0 (-2709) 0 160 320) (f8 160 0 (-4127) (-160) 0 (-4127) 0 160) (f8 0 0 (-160) (-7989) (-7957) 0 (-160) (-80)) (f8 0 (-160) 0 (-7989) 160 0 (-2399) (-80)) (f8 160 0 (-160) (-5685) (-5653) (-160) 0 160) (f8 0 160 0 (-2677) 0 0 160 0) (f8 0 320 160 0 0 160 320 0)
private def m9 := f64 (f8 0 (-6057) (-352) (-1585) (-224) (-2753) (-224) 0) (f8 (-5907) (-352) (-128) 0 0 (-224) (-1696) (-224)) (f8 0 (-128) 96 (-160) 224 0 (-224) (-2753)) (f8 (-1585) 0 (-128) (-1056) (-1056) 0 0 (-1585)) (f8 (-224) 0 (-160) 0 (-1056) 224 0 (-224)) (f8 (-2753) (-224) 0 224 224 0 (-384) (-2753)) (f8 0 (-1606) (-384) 0 0 (-224) (-448) 0) (f8 0 (-6038) (-2825) (-1585) (-1585) (-448) (-6104) 0)
private def m10 := f64 (f8 0 672 448 224 224 448 832 0) (f8 (-2835) 448 224 0 0 224 448 (-3404)) (f8 448 224 0 (-224) (-224) 0 224 448) (f8 (-49) 0 (-224) 0 0 (-1184) 0 224) (f8 224 0 0 0 224 128 0 224) (f8 448 224 0 (-224) 0 (-96) 128 (-705)) (f8 0 448 224 0 0 128 352 0) (f8 0 (-2966) 448 224 224 352 0 0)
private def m11 := f64 (f8 0 48 288 145 48 (-2209) (-5681) 0) (f8 48 (-1105) 48 288 288 48 (-1216) (-5804)) (f8 (-95) 48 288 528 0 288 48 (-192)) (f8 145 288 528 0 1248 0 288 48) (f8 48 288 288 0 (-960) 0 288 (-1105)) (f8 (-192) 48 288 0 528 288 48 145) (f8 0 (-192) 48 288 288 (-32) 145 0) (f8 0 (-5366) (-2281) 48 48 145 385 0)
private def m12 := f64 (f8 0 (-2889) (-145) (-48) (-48) 192 432 0) (f8 95 (-145) (-48) (-288) (-288) (-48) (-256) (-3308)) (f8 (-145) (-48) (-288) (-1600) (-1600) (-896) (-48) 192) (f8 (-48) (-288) (-768) (-3072) (-3072) (-288) (-288) (-48)) (f8 (-48) (-288) (-1600) (-3072) (-3072) (-528) (-288) (-145)) (f8 192 (-48) (-896) (-1600) (-1600) (-288) (-48) 95) (f8 0 192 (-48) (-288) (-288) (-48) 192 0) (f8 0 432 192 (-48) (-145) (-288) (-48) 0)
private def m13 := f64 (f8 0 618 654 690 654 545 509 0) (f8 690 654 (-2062) 654 (-3366) 582 545 582) (f8 654 690 654 690 654 (-4955) 654 690) (f8 618 654 690 726 762 726 690 726) (f8 654 690 726 762 726 690 654 690) (f8 618 654 690 726 690 654 (-2008) 654) (f8 0 690 726 690 654 618 654 0) (f8 0 799 690 654 618 654 690 0)
private def m14 := f64 (f8 0 (-690) (-654) (-618) (-654) (-762) (-799) 0) (f8 (-618) (-654) (-618) (-654) (-690) (-726) (-762) (-726)) (f8 (-654) (-618) (-654) (-690) (-726) (-690) (-654) (-618)) (f8 (-690) (-654) (-690) (-726) (-10623) (-726) (-690) (-654)) (f8 (-726) (-690) (-726) (-10587) (-726) (-690) (-654) (-618)) (f8 (-690) (-654) (-690) (-726) (-690) (-654) (-690) (-654)) (f8 0 (-618) (-582) (-618) (-654) (-618) (-654) 0) (f8 0 (-509) (-618) (-654) (-690) (-654) (-618) 0)
private def a0 := f8 613 653 515 554 511 551 0 452
private def a1 := f8 60 99 (-39) 0 (-42) (-3) (-141) (-102)
private def a2 := f8 388 335 282 230 177 125 72 20
private def a3 := f8 (-520) (-503) (-471) (-375) (-279) (-139) 0 177
private def a4 := f8 245 341 0 (-880) (-880) 0 (-987) 1005
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,22,a1⟩,⟨15,(-7),16,a2⟩,⟨7,12,0,a3⟩,⟨39,0,8,a4⟩]
private def a5 := f8 (-733) (-379) (-395) (-368) (-384) (-48) 0 80
private def a6 := f8 (-75) (-91) (-96) (-80) (-80) (-96) (-16) 32
private def a7 := f8 21 5 0 16 64 144 128 149
private def a8 := f8 (-149) (-155) (-171) (-155) (-155) (-139) (-91) (-11)
private def a9 := f8 5 0 (-16) 0 (-1245) 16 64 144
private def sx1 : List ChainStep := [⟨11,(-4),0,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,4,a9⟩]
private def a10 := f8 3128 3149 3352 2760 4381 5160 6141 7488
private def a11 := f8 (-3176) (-3128) (-3204) (-2893) (-2969) (-3053) (-3129) (-3177)
private def a12 := f8 283 199 123 48 0 48 192 283
private def a13 := f8 (-1410) (-235) (-235) (-235) (-235) (-235) (-235) (-235)
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 (-271) 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 12 12 12 12 12 12 (-1009) 12
private def sx2 : List ChainStep := [⟨27,7,24,a10⟩,⟨13,0,0,a11⟩,⟨41,0,12,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,12,a17⟩]
private def a18 := f8 273 0 (-192) (-325) (-325) (-133) 76 225
private def a19 := f8 (-251) (-384) (-657) (-849) (-849) (-1390) (-448) (-240)
private def a20 := f8 589 375 183 (-9) (-9) 183 392 600
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 (-1681)
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,24,a20⟩,⟨6,7,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,0,a25⟩]
private def a26 := f8 162 0 (-34) (-73) (-73) (-33) 6 6
private def a27 := f8 34 73 (-89) (-123) (-162) (-162) (-123) (-44)
private def a28 := f8 1610 1892 1892 1892 1892 1892 1892 1893
private def a29 := f8 (-1888) (-1888) (-1888) (-1888) (-1888) (-1888) (-1887) (-1887)
private def a30 := f8 (-1) 0 0 0 0 0 0 0
private def a31 := f8 11 12 12 12 12 12 12 12
private def sx4 : List ChainStep := [⟨17,5,0,a26⟩,⟨53,0,4,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,11,a31⟩]
private def a32 := f8 (-432) (-288) (-144) 0 (-6) (-148) (-289) (-431)
private def a33 := f8 6667 6526 6384 6242 6236 6380 6524 6668
private def a34 := f8 (-3685) (-3683) (-3683) (-3685) (-3685) (-3683) (-3683) (-3680)
private def a35 := f8 (-2551) (-2551) (-2551) (-2551) (-2551) (-2549) (-2547) (-2544)
private def a36 := f8 (-7) (-7) (-7) (-7) (-7) (-5) (-2) 0
private def a37 := f8 0 0 0 0 0 2 5 7
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,36,a33⟩,⟨8,5,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,0,a37⟩]
private def a38 := f8 (-1095) (-1095) (-1383) (-1735) (-1511) (-1383) (-1735) (-1255)
private def a39 := f8 2023 1671 1383 1255 1255 1383 1383 1511
private def a40 := f8 48 16 16 16 16 (-239) (-16) 16
private def a41 := f8 32 32 0 0 0 0 (-32) 0
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,16,a39⟩,⟨9,7,0,a40⟩,⟨49,0,8,a41⟩]
private def a42 := f8 0 0 (-80) 0 0 (-80) 0 0
private def a43 := f8 (-585) (-585) (-505) (-585) (-585) (-505) (-585) (-585)
private def a44 := f8 585 585 585 585 585 585 585 585
private def a45 := f8 0 0 0 0 0 0 0 0
private def a46 := f8 0 0 0 0 0 (-53) (-21) 0
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,20,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,20,a46⟩]
private def a47 := f8 (-3761) (-3761) (-3857) (-3761) (-3761) (-3857) (-3761) (-3761)
private def a48 := f8 0 0 96 0 0 96 0 0
private def a49 := f8 3761 3761 3761 3761 3761 3761 3761 1696
private def a50 := f8 (-113) 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,24,a48⟩,⟨12,0,0,a49⟩,⟨38,0,24,a50⟩]
private def a51 := f8 4751 4751 4751 4751 4751 4751 4655 2687
private def a52 := f8 (-5632) (-5632) (-5632) (-5632) (-5632) (-5632) (-5632) (-5728)
private def a53 := f8 800 913 913 913 913 913 913 913
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,32,a53⟩]
private def a54 := f8 3543 5224 5224 5224 5224 5224 5224 3543
private def a55 := f8 (-5224) (-5224) (-5224) (-5224) (-5224) (-5224) (-5224) (-5224)
private def a56 := f8 36 36 36 36 36 36 36 36
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,36,a56⟩]
private def b0 := f8 1263 1224 1217 1248 1241 1272 1265 1226
private def b1 := f8 (-10) (-49) (-56) (-24) (-31) 0 (-7) (-46)
private def b2 := f8 (-1406) (-1358) (-1311) (-1264) (-1217) (-1170) (-1122) (-1075)
private def b3 := f8 (-3606) (-3766) (-3911) (-4071) (-4215) (-4311) (-4343) (-4360)
private def b4 := f8 5495 5223 4999 4839 3017 4598 4566 4549
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,21,b1⟩,⟨15,7,16,b2⟩,⟨7,(-14),0,b3⟩,⟨39,0,8,b4⟩]
private def b5 := f8 455 306 511 496 495 500 215 455
private def b6 := f8 (-4580) (-4574) (-4589) (-4590) (-4590) (-4589) (-4584) (-4585)
private def b7 := f8 4070 4069 4074 4059 4058 4063 4059 4064
private def b8 := f8 26 31 10 (-5) 0 16 21 21
private def b9 := f8 15 21 0 (-16) (-11) 5 (-143) 5
private def sy1 : List ChainStep := [⟨11,0,0,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,4,b9⟩]
private def b10 := f8 426 3263 2255 (-512) (-512) 240 0 (-144)
private def b11 := f8 111 63 64 112 144 0 (-48) (-96)
private def b12 := f8 207 159 15 (-33) (-81) (-49) (-1) 0
private def b13 := f8 24 24 24 24 24 24 24 (-1657)
private def b14 := f8 9 9 9 9 9 9 9 9
private def b15 := f8 0 0 (-271) 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),24,b10⟩,⟨13,0,0,b11⟩,⟨41,0,12,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,12,b17⟩]
private def b18 := f8 (-549) (-874) (-1098) (-1098) (-1098) (-1098) (-906) (-549)
private def b19 := f8 906 576 192 0 0 192 549 549
private def b20 := f8 714 330 (-45) (-192) (-192) 0 357 357
private def b21 := f8 (-141) (-141) (-141) (-141) (-141) (-141) (-141) (-141)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 3865 3865 3865 3865 3865 3865 3865 3865
private def b24 := f8 (-3865) (-3865) (-3865) (-3865) (-3865) (-3865) (-3865) (-3865)
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,24,b20⟩,⟨6,(-7),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 177 99 60 21 0 39 118 256
private def b27 := f8 0 (-39) (-745) (-157) (-177) (-138) (-60) (-76)
private def b28 := f8 (-16) (-16) (-16) (-36) (-36) (-16) (-16) (-174)
private def b29 := f8 0 0 0 (-21) (-21) (-21) 0 (-21)
private def b30 := f8 0 (-21) (-21) (-21) (-21) (-21) (-21) (-41)
private def b31 := f8 3479 3500 3479 3479 3479 3479 3479 3479
private def sy4 : List ChainStep := [⟨17,7,0,b26⟩,⟨53,0,4,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,2,b31⟩]
private def b32 := f8 111 111 112 288 288 144 0 (-144)
private def b33 := f8 432 288 144 0 0 0 176 177
private def b34 := f8 (-3554) (-3554) (-3554) (-3554) (-3554) (-3554) (-3554) (-3698)
private def b35 := f8 73 73 73 0 0 0 0 0
private def b36 := f8 3191 3118 3115 3115 3115 3115 3118 3118
private def b37 := f8 85 85 9 9 9 9 12 12
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,36,b33⟩,⟨8,7,0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,9,b37⟩]
private def b38 := f8 3814 3849 3614 3454 3190 3603 3665 3814
private def b39 := f8 211 245 11 (-149) (-149) 0 62 211
private def b40 := f8 (-3681) (-3670) (-3702) (-3681) (-3681) (-3713) (-3761) (-3681)
private def b41 := f8 415 383 383 404 372 383 95 415
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,16,b39⟩,⟨9,7,0,b40⟩,⟨49,0,8,b41⟩]
private def b42 := f8 7793 7793 7713 7793 7793 7713 7682 7793
private def b43 := f8 (-80) 0 0 (-80) (-80) 0 (-80) (-80)
private def b44 := f8 (-7713) (-7713) (-7713) (-7745) (-7713) (-7713) (-7713) (-7713)
private def b45 := f8 0 0 0 0 0 0 0 0
private def b46 := f8 (-4265) (-4265) (-4387) (-4265) (-4265) (-4387) (-4356) (-4265)
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,20,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,20,b46⟩]
private def b47 := f8 96 96 0 96 96 0 0 96
private def b48 := f8 (-96) 0 0 (-96) (-96) 0 (-96) (-96)
private def b49 := f8 (-10961) (-10961) (-10961) (-10961) (-10961) (-10961) (-10961) (-10961)
private def b50 := f8 (-4952) (-4952) (-4952) (-4952) (-4952) (-4952) (-4952) (-4952)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,24,b48⟩,⟨12,0,0,b49⟩,⟨38,0,24,b50⟩]
private def b51 := f8 0 0 0 0 0 0 0 (-2065)
private def b52 := f8 (-433) 0 0 0 0 0 0 0
private def b53 := f8 32 32 32 32 32 32 32 (-81)
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,32,b53⟩]
private def b54 := f8 0 0 0 0 0 0 0 0
private def b55 := f8 0 0 0 (-96) 0 0 0 0
private def b56 := f8 0 0 (-79) 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,36,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m1 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => m3 s + a7 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => m13 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m2 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m6 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m8 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => m4 s + a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => m14 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 1115695 := by decide +kernel
private lemma b2_12_ok : ∀ s : Fin 64, okS s = true → okP 11 s = true → m0 s - 8 * ((X s + (-4)) ^ 2 + (Y s + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m1 s1 + m2 s2 - 16 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1562 := by decide +kernel
private lemma b2_18_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 17 s1 = true → okP 53 s2 = true → m3 s1 + m4 s2 - 7 * ((X s1 + X s2 + 5) ^ 2 + (Y s1 + Y s2 + 7) ^ 2) ≤ -404 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 44 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 40 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 56 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 60 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m13 s1 + m14 s2 - 9 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 362 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 46 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 20 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 32 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -20 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 38 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -12 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 3526 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 383 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -4285 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -15913 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -36 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq35 : q 35 = 55) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 64, W i * R (q i)) ≤ 1115695 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 2 * W i * R (q i)) = 2 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) - 8 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 0 := by
    have hb := b2_12_ok (q 11) (hokS 11 (by decide)) (hokP 11)
    have hsx : Sx q 12 = X (q 11) + (-4) := by rw [Sx_12, hq23, hq35, hq47, hq59, Xf_48, Xf_55, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + 0 := by rw [Sy_12, hq23, hq35, hq47, hq59, Yf_48, Yf_55, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m1 (q 14) + m2 (q 44) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 1562 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_18 : m3 (q 17) + m4 (q 53) - 7 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ -404 := by
    have hb := b2_18_ok (q 17) (q 53) (fun e => (by decide : (17 : Fin 64) ≠ 53) (q.injective e)) (hokS 17 (by decide)) (hokS 53 (by decide)) (hokP 17) (hokP 53)
    have hsx : Sx q 18 = X (q 17) + X (q 53) + 5 := by rw [Sx_18, hq35, Xf_55]; try ring
    have hsy : Sy q 18 = Y (q 17) + Y (q 53) + 7 := by rw [Sy_18, hq35, Yf_55]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m5 (q 22) + m6 (q 45) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m7 (q 24) + m8 (q 49) - 40 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m9 (q 28) + m10 (q 57) - 56 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m11 (q 30) + m12 (q 61) - 60 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m13 (q 31) + m14 (q 63) - 9 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 1 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (22 * Sx q 32 ^ 2 + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 362 := by
    convert chainVal_zero_le_dpList xq sx0 362 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_48, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (4 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq35, hq47, hq59, Xf_48, Xf_63, Xf_55, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (24 * Sx q 28 ^ 2 + 12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (24 * Sx q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (4 * Sx q 18 ^ 2 + 11 * Sx q 9 ^ 2) ≤ 46 := by
    convert chainVal_zero_le_dpList xq sx4 46 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_55]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (36 * Sx q 27 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx5 20 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_55]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList xq sx6 32 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ -20 := by
    convert chainVal_zero_le_dpList xq sx7 (-20) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (32 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (36 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (21 * Sy q 32 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy0 3 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_48, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (4 * Sy q 6 ^ 2) ≤ 38 := by
    convert chainVal_zero_le_dpList yq sy1 38 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq35, hq47, hq59, Yf_48, Yf_63, Yf_55, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (24 * Sy q 28 ^ 2 + 12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList yq sy2 (-12) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (24 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (4 * Sy q 18 ^ 2 + 2 * Sy q 9 ^ 2) ≤ 3526 := by
    convert chainVal_zero_le_dpList yq sy4 3526 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_55]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (36 * Sy q 27 ^ 2 + 9 * Sy q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_55]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2) ≤ 383 := by
    convert chainVal_zero_le_dpList yq sy6 383 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ -4285 := by
    convert chainVal_zero_le_dpList yq sy7 (-4285) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2) ≤ -15913 := by
    convert chainVal_zero_le_dpList yq sy8 (-15913) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (32 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (36 * Sy q 19 ^ 2) ≤ -36 := by
    convert chainVal_zero_le_dpList yq sy10 (-36) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11)) + (m1 (q 14) + m2 (q 44)) + (m3 (q 17) + m4 (q 53)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (m13 (q 31) + m14 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m1 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (m3 (q 17) + a7 (xq 17) + a26 (xq 17) + a35 (xq 17) + b7 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (m13 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a43 (xq 43) + b43 (yq 43)) + (m2 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m8 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (m4 (q 53) + a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + 0 + (a56 (xq 56) + b56 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b20 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (m14 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 7 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 40 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 56 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 60 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 9 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 22 * Sx q 32 ^ 2 + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 6 ^ 2 + 24 * Sx q 28 ^ 2 + 12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2 + 24 * Sx q 21 ^ 2 + 4 * Sx q 18 ^ 2 + 11 * Sx q 9 ^ 2 + 36 * Sx q 27 ^ 2 + 16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2 + 20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2 + 32 * Sx q 17 ^ 2 + 36 * Sx q 19 ^ 2 + 21 * Sy q 32 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 6 ^ 2 + 24 * Sy q 28 ^ 2 + 12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2 + 24 * Sy q 21 ^ 2 + 4 * Sy q 18 ^ 2 + 2 * Sy q 9 ^ 2 + 36 * Sy q 27 ^ 2 + 9 * Sy q 9 ^ 2 + 16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2 + 20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2 + 32 * Sy q 17 ^ 2 + 36 * Sy q 19 ^ 2) + 72 ≤ 2 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 18), sq_nonneg (Sy q 18), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_18, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L7

namespace L8
private def U := f64 (f8 (-4224) (-2944) (-2544) (-832) (-2304) 2768 (-4832) 0) (f8 1 0 0 13392 8672 0 0 9095) (f8 0 1 1120 0 1 0 0 76368) (f8 1664 4928 8224 0 0 108976 0 17305) (f8 0 (-1472) 34836 68264 (-4224) 1648 0 45818) (f8 (-4224) 31954 (-4224) 12912 0 0 (-4224) 113680) (f8 0 13152 2128 0 (-4224) 0 0 102704) (f8 0 0 (-4224) 138768 (-4224) 832 0 16928)
private def V := f64 (f8 0 49401 35040 28864 28864 35040 49916 0) (f8 49408 28864 18752 14144 14144 18752 29056 50172) (f8 35040 18752 10368 6784 6784 10368 18752 35040) (f8 28864 14144 6784 4736 4736 6784 14144 28864) (f8 28864 14144 6784 4736 4736 6784 14144 28864) (f8 35040 18752 10368 6784 6784 10368 18752 35040) (f8 0 28928 18752 14144 14144 18752 29088 49532) (f8 0 49369 35040 28864 28864 35040 49884 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 35 && s.val == 55) && !(i.val == 35 && s.val == 57)
private def m0 := f64 (f8 0 (-153) 1664 1408 1280 1280 1408 0) (f8 2048 1536 1152 896 768 768 896 (-1244)) (f8 1088 1152 (-7968) 512 384 384 (-2464) 768) (f8 1408 896 512 (-16160) (-16192) (-11616) (-4928) 512) (f8 1280 768 384 (-16160) 0 (-11616) (-4928) 384) (f8 1280 768 384 128 0 (-8512) 128 384) (f8 0 800 512 256 (-5472) 128 256 0) (f8 0 800 544 416 384 384 (-128) 0)
private def m1 := f64 (f8 0 2176 1664 1280 1024 896 896 0) (f8 2048 1664 (-10756) 768 512 384 384 352) (f8 1536 1152 (-19268) 384 (-24363) 0 0 (-32)) (f8 1152 768 (-23783) (-30372) (-128) (-24046) (-256) (-288)) (f8 768 (-14247) (-23975) (-30564) (-30606) (-384) (-14827) (-416)) (f8 512 128 (-19332) (-256) (-24427) (-384) (-384) (-416)) (f8 0 0 (-256) (-384) (-384) (-11079) (-256) 0) (f8 0 0 (-256) (-384) (-384) (-1927) 0 0)
private def m2 := f64 (f8 0 8208 8279 8336 8336 8144 8016 0) (f8 8208 8336 8407 8464 5200 6544 8144 8272) (f8 8244 8372 8720 656 656 3024 6544 8208) (f8 8372 5200 656 (-3248) (-3248) 656 8080 8336) (f8 8336 8208 656 (-3248) 8208 8080 5200 8336) (f8 8208 8208 8336 8208 8080 3024 8080 8112) (f8 0 8336 8343 8336 8208 8080 8112 7984) (f8 0 8208 8215 8343 8343 8112 7984 0)
private def m3 := f64 (f8 0 (-7984) (-8215) (-8343) (-8343) (-8215) (-8208) 0) (f8 (-7984) (-9335) (-8087) (-8215) (-16503) (-8343) (-8336) (-8208)) (f8 (-8208) (-8080) (-7952) (-8080) (-23735) (-8336) (-8208) (-8208)) (f8 (-8336) (-8208) (-8080) (-28983) (-8080) (-8208) (-8208) (-8336)) (f8 (-8336) (-8208) (-7952) (-28983) (-28983) (-23735) (-8464) (-8372)) (f8 (-8208) (-8080) (-7888) (-23735) (-23735) (-8720) (-8592) (-8244)) (f8 0 (-8144) (-8080) (-8336) (-16567) (-8592) (-8464) (-8208)) (f8 0 (-8016) (-8208) (-8336) (-8336) (-8279) (-8208) 0)
private def m4 := f64 (f8 0 1440 919 571 398 398 571 0) (f8 1266 745 398 50 (-123) (-123) 50 347) (f8 745 224 (-123) (-297) (-471) (-11269) (-5317) 0) (f8 398 (-123) (-14853) (-19826) (-645) (-645) (-471) (-174)) (f8 224 (-297) (-14853) (-818) (-818) (-14853) (-471) (-174)) (f8 224 (-297) (-11269) (-818) (-818) (-645) (-5317) 0) (f8 0 (-123) (-471) (-645) (-645) (-5399) (-174) 0) (f8 0 0 (-347) (-521) (-521) (-347) (-347) 0)
private def m5 := f64 (f8 0 1911 (-1224) (-2902) 1042 1042 1042 0) (f8 1737 (-3295) 869 (-12767) 521 (-8826) 521 695) (f8 1216 (-8663) (-16617) (-20887) (-20594) 174 174 347) (f8 869 347 0 (-25189) (-174) 0 0 174) (f8 695 174 (-19383) (-25189) (-347) (-174) (-9600) 174) (f8 695 174 (-174) (-20937) (-347) (-174) 0 297) (f8 0 174 (-174) (-347) (-13338) (-9690) 174 471) (f8 0 347 0 (-174) (-174) 0 297 0)
private def m6 := f64 (f8 0 (-17433) (-2912) (-7264) (-7264) (-9984) (-2944) 0) (f8 (-3168) (-3040) (-2688) (-2912) (-2912) (-2944) (-7456) (-2944)) (f8 (-3520) (-4064) (-2336) (-2464) (-2464) (-2592) (-2944) (-3296)) (f8 (-7264) (-2816) (-2464) (-2464) (-2112) (-2464) (-2816) (-2944)) (f8 (-7264) (-2816) (-2464) (-2112) (-2464) (-2464) (-2816) (-7264)) (f8 (-9984) (-2944) (-2592) (-2464) (-2464) (-2592) (-2944) (-2592)) (f8 0 (-7328) (-2944) (-2816) (-2816) (-2944) (-7488) (-2944)) (f8 0 (-2944) (-3296) (-2944) (-3168) (-2816) (-2240) 0)
private def m7 := f64 (f8 0 (-160) 192 768 (-864) 896 (-8476) 0) (f8 544 192 544 416 416 544 896 (-8732)) (f8 192 544 192 (-1184) (-1184) 192 544 896) (f8 544 416 64 64 (-3616) 64 416 768) (f8 544 416 64 (-288) 64 64 416 (-864)) (f8 896 544 192 64 64 (-64) 288 1120) (f8 0 896 544 416 416 288 640 (-8092)) (f8 0 544 896 864 864 512 864 0)
private def m8 := f64 (f8 0 256 (-1440) (-128) 0 (-1440) 256 0) (f8 0 0 256 0 320 256 (-64) 256) (f8 0 320 0 (-320) 0 0 256 (-1440)) (f8 320 0 (-320) (-640) (-320) 320 576 256) (f8 320 320 0 (-320) 320 (-2368) 320 256) (f8 0 320 (-1088) (-2368) 0 (-64) 256 (-64)) (f8 0 0 256 576 320 256 (-64) (-384)) (f8 0 256 (-64) 256 256 (-64) (-384) 0)
private def m9 := f64 (f8 0 384 64 (-256) (-416) 64 (-256) 0) (f8 384 64 (-256) (-5728) (-576) (-256) 0 320) (f8 64 (-256) 64 0 (-11552) 0 (-320) 0) (f8 (-256) (-320) 0 (-16224) (-16160) 0 (-320) (-320)) (f8 (-256) (-576) (-320) 0 640 (-11392) 0 (-320)) (f8 64 (-256) 0 0 320 (-8480) (-320) 0) (f8 0 64 (-256) (-320) 0 (-256) 0 0) (f8 0 (-256) 64 0 128 64 (-256) 0)
private def m10 := f64 (f8 0 31108 28996 27268 25924 24964 24388 0) (f8 33796 31300 29188 27460 26116 25156 24580 24388) (f8 34372 31876 29764 28036 26692 25732 25156 24964) (f8 35332 32836 30724 28996 27652 26692 26116 25924) (f8 36676 34180 32068 30340 28996 28036 27460 27268) (f8 38404 35908 33796 32068 30724 29764 29188 28996) (f8 0 38020 35908 34180 32836 31876 31300 31108) (f8 0 40516 38404 36676 35332 34372 33796 0)
private def m11 := f64 (f8 0 (-1024) (-7200) (-4864) (-2112) (-2560) (-14396) 0) (f8 (-1024) (-1472) (-1920) (-1664) (-1664) (-2112) (-5056) (-2112)) (f8 (-1472) (-1920) (-1472) (-1216) (-1280) (-1728) (-2112) (-7200)) (f8 (-1920) (-1664) (-1216) (-768) (-3776) (-1984) (-1664) (-2112)) (f8 (-4864) (-1664) (-1216) (-320) (-3776) (-1984) (-1664) (-4864)) (f8 (-1664) (-1920) (-1472) (-1216) (-1216) (-1536) (-1984) (-7200)) (f8 0 (-1472) (-1920) (-1664) (-1664) (-1984) (-2432) (-1984)) (f8 0 (-1024) (-1472) (-4864) (-2112) (-1664) (-1984) 0)
private def m12 := f64 (f8 0 1984 1664 2112 1536 1472 1024 0) (f8 1984 2432 1984 1664 1664 1920 1472 1920) (f8 2432 1984 1536 1216 (-704) 576 1920 1664) (f8 2112 1664 1984 768 (-3520) (-704) 1664 2112) (f8 2112 1664 1984 (-3520) 768 1216 1664 1920) (f8 2560 2112 1728 1280 1216 1472 1920 224) (f8 0 2560 2112 1664 1664 1920 1472 (-4540)) (f8 0 3008 2560 2112 2112 1472 (-4892) 0)
private def m13 := f64 (f8 0 (-12697) (-6272) (-1728) (-1728) (-1248) (-1728) 0) (f8 (-800) (-1280) (-1728) (-1248) (-1248) (-1888) (-2208) (-1728)) (f8 (-6272) (-1632) (-1248) (-1248) (-1728) (-1248) (-1728) (-1248)) (f8 (-4064) (-1248) (-1728) (-3744) (-3744) (-768) (-1248) (-1728)) (f8 (-4064) (-1248) (-1824) (-1440) (-960) (-768) (-1248) (-4064)) (f8 (-6272) (-1888) (-1440) (-960) (-768) (-1248) (-1728) (-2208)) (f8 0 (-2368) (-1888) (-1248) (-1248) (-1728) (-1504) (-12828)) (f8 0 (-12665) (-2368) (-4064) (-1728) (-2208) (-13180) 0)
private def m14 := f64 (f8 0 1984 2208 1728 1504 320 2848 0) (f8 1984 1504 1728 1248 1248 1632 2368 2848) (f8 2208 1728 1248 (-1376) (-1376) 1440 1728 320) (f8 1728 1248 (-1376) 960 1440 (-1376) 1248 1728) (f8 1728 1248 768 (-4320) 1728 1728 1248 1504) (f8 1248 1728 1248 1728 1248 1248 1632 1280) (f8 0 2208 1728 1248 1248 1728 1280 (-4188)) (f8 0 1728 1248 1728 1728 2208 1760 0)
private def a0 := f8 (-384) (-416) (-384) (-416) (-448) (-384) (-416) (-384)
private def a1 := f8 0 (-32) 0 (-32) 32 0 (-32) 0
private def a2 := f8 704 256 512 448 384 288 192 128
private def a3 := f8 2880 2944 3008 3200 3392 3680 3968 4448
private def a4 := f8 433 625 (-50) (-1810) (-1810) 0 1553 1457
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,16,a1⟩,⟨15,(-7),32,a2⟩,⟨7,12,0,a3⟩,⟨39,0,16,a4⟩]
private def a5 := f8 (-96) (-64) (-384) (-32) (-32) 0 0 32
private def a6 := f8 (-128) (-96) (-96) (-64) (-64) (-32) (-32) 0
private def a7 := f8 (-64) (-32) (-32) 0 0 0 32 32
private def a8 := f8 (-128) (-128) (-96) (-96) (-96) (-64) (-64) (-32)
private def a9 := f8 0 0 0 32 32 64 64 96
private def a10 := f8 32 64 32 64 32 64 128 128
private def sx1 : List ChainStep := [⟨11,(-9),0,a5⟩,⟨35,0,0,a6⟩,⟨5,7,0,a7⟩,⟨17,0,0,a8⟩,⟨41,0,0,a9⟩,⟨53,0,8,a10⟩]
private def a11 := f8 (-128) (-288) (-452) (-2596) (-3940) (-868) (-6368) (-9504)
private def a12 := f8 (-64) 128 (-192) 416 416 256 96 0
private def a13 := f8 (-256) (-416) (-704) (-800) (-704) (-576) (-384) (-288)
private def a14 := f8 384 384 384 384 384 384 384 384
private def a15 := f8 32108 32108 32108 32108 32108 32108 32108 32108
private def a16 := f8 (-30404) (-30404) (-30404) (-30404) (-30404) (-30404) (-30404) (-30404)
private def a17 := f8 (-5288) (-1896) (-1896) (-1896) (-1896) (-1896) (-1896) (-1896)
private def a18 := f8 0 0 0 (-192) (-192) 0 0 0
private def sx2 : List ChainStep := [⟨27,7,0,a11⟩,⟨13,0,0,a12⟩,⟨41,0,24,a13⟩,⟨6,0,0,a14⟩,⟨20,0,0,a15⟩,⟨34,0,0,a16⟩,⟨48,0,0,a17⟩,⟨62,0,24,a18⟩]
private def a19 := f8 (-20436) (-20820) (-21186) (-21488) (-21488) (-21236) (-20983) (-20436)
private def a20 := f8 366 0 (-384) (-4914) (-5010) (-2642) 82 334
private def a21 := f8 19970 19636 19252 18885 18885 19170 19554 19938
private def a22 := f8 1232 1232 1232 1232 1232 1232 1232 1232
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a19⟩,⟨41,0,0,a20⟩,⟨62,0,48,a21⟩,⟨6,7,0,a22⟩,⟨13,0,0,a23⟩,⟨27,0,0,a24⟩,⟨34,0,0,a25⟩,⟨48,0,0,a26⟩]
private def a27 := f8 764 380 188 (-576) (-192) 188 569 761
private def a28 := f8 (-188) (-380) (-764) (-1337) (-1145) (-764) (-384) 0
private def a29 := f8 (-2876) (-3068) (-3452) (-3833) (-3644) (-3452) (-3068) (-2688)
private def a30 := f8 28 28 28 28 28 28 28 28
private def a31 := f8 0 0 0 0 0 0 0 0
private def a32 := f8 2876 2876 2876 2876 2876 2876 2876 2876
private def a33 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,0,0,a27⟩,⟨35,0,0,a28⟩,⟨53,0,24,a29⟩,⟨8,0,0,a30⟩,⟨26,0,0,a31⟩,⟨44,0,0,a32⟩,⟨62,0,0,a33⟩]
private def a34 := f8 (-36) 0 224 736 448 160 (-64) (-288)
private def a35 := f8 64 (-160) (-448) (-736) (-960) (-736) (-224) (-188)
private def a36 := f8 (-160) 224 224 224 224 224 224 224
private def a37 := f8 (-64) (-64) (-64) (-64) (-484) (-64) (-64) (-64)
private def a38 := f8 0 0 0 0 0 0 0 64
private def a39 := f8 (-64) (-64) (-64) (-64) (-64) (-64) 0 0
private def a40 := f8 24 24 24 (-1231) 24 24 88 88
private def sx5 : List ChainStep := [⟨26,0,0,a34⟩,⟨53,0,56,a35⟩,⟨8,0,0,a36⟩,⟨17,0,0,a37⟩,⟨35,0,0,a38⟩,⟨44,0,0,a39⟩,⟨62,0,24,a40⟩]
private def a41 := f8 (-498) 311 0 0 0 0 82 247
private def a42 := f8 247 64 (-165) (-247) (-247) (-165) 0 0
private def a43 := f8 10 10 10 10 10 (-630) (-54) 10
private def a44 := f8 0 0 (-64) (-64) (-224) (-64) (-64) 0
private def sx6 : List ChainStep := [⟨19,(-7),0,a41⟩,⟨39,0,10,a42⟩,⟨9,7,0,a43⟩,⟨49,0,16,a44⟩]
private def a45 := f8 64 224 (-352) 224 224 64 0 64
private def a46 := f8 (-224) (-160) (-224) (-384) (-384) (-224) (-384) (-224)
private def a47 := f8 160 160 160 160 160 160 160 160
private def a48 := f8 2336 2464 2464 2464 2464 2464 2464 2464
private def a49 := f8 0 0 0 0 0 (-64) (-32) 0
private def sx7 : List ChainStep := [⟨21,0,0,a45⟩,⟨43,0,40,a46⟩,⟨10,0,0,a47⟩,⟨32,0,0,a48⟩,⟨54,0,40,a49⟩]
private def a50 := f8 (-384) (-192) (-800) 0 0 (-192) (-192) (-384)
private def a51 := f8 192 0 0 (-192) (-192) 0 0 192
private def a52 := f8 192 0 192 192 192 192 192 192
private def a53 := f8 1936 2192 2192 2192 2192 2192 2192 2192
private def sx8 : List ChainStep := [⟨25,0,0,a50⟩,⟨51,0,48,a51⟩,⟨12,0,0,a52⟩,⟨38,0,48,a53⟩]
private def a54 := f8 (-896) (-896) (-896) (-896) (-896) (-896) (-896) (-896)
private def a55 := f8 0 896 896 896 896 896 896 896
private def a56 := f8 64 64 64 64 64 64 64 64
private def sx9 : List ChainStep := [⟨16,0,0,a54⟩,⟨33,0,0,a55⟩,⟨50,0,64,a56⟩]
private def a57 := f8 (-512) 0 0 0 0 0 0 0
private def a58 := f8 (-512) 0 0 0 0 0 0 0
private def a59 := f8 72 72 72 72 72 72 72 72
private def sx10 : List ChainStep := [⟨18,0,0,a57⟩,⟨37,0,0,a58⟩,⟨56,0,72,a59⟩]
private def b0 := f8 7 14 7 0 (-7) 7 (-501) 7
private def b1 := f8 0 7 0 14 7 0 (-7) 0
private def b2 := f8 121 185 281 377 473 569 665 729
private def b3 := f8 1856 1312 864 544 256 64 0 (-64)
private def b4 := f8 320 768 576 384 192 128 64 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,25,b1⟩,⟨15,7,32,b2⟩,⟨7,(-14),0,b3⟩,⟨39,0,16,b4⟩]
private def b5 := f8 (-416) (-384) (-288) (-256) (-224) (-128) (-736) (-96)
private def b6 := f8 (-160) (-128) (-128) (-32) 0 32 128 128
private def b7 := f8 (-32) 0 0 32 32 64 64 160
private def b8 := f8 (-224) (-224) (-192) (-160) (-793) (-32) (-32) 0
private def b9 := f8 0 32 32 32 64 96 128 224
private def b10 := f8 29140 29140 29172 29172 29204 29236 29268 29364
private def sy1 : List ChainStep := [⟨11,(-7),0,b5⟩,⟨35,0,0,b6⟩,⟨5,7,0,b7⟩,⟨17,0,0,b8⟩,⟨41,0,0,b9⟩,⟨53,0,8,b10⟩]
private def b11 := f8 (-9028) (-6492) (-672) (-768) (-576) (-480) (-288) (-384)
private def b12 := f8 96 0 96 288 192 (-96) (-192) (-288)
private def b13 := f8 (-576) (-672) (-960) (-1056) (-1152) (-1248) (-1152) (-960)
private def b14 := f8 706 1344 1344 1344 1344 1344 1344 0
private def b15 := f8 0 (-256) 0 0 0 0 0 0
private def b16 := f8 (-96) (-96) (-96) (-96) (-96) (-96) (-288) (-96)
private def b17 := f8 0 0 0 0 0 0 0 (-3392)
private def b18 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),0,b11⟩,⟨13,0,0,b12⟩,⟨41,0,24,b13⟩,⟨6,0,0,b14⟩,⟨20,0,0,b15⟩,⟨34,0,0,b16⟩,⟨48,0,0,b17⟩,⟨62,0,0,b18⟩]
private def b19 := f8 (-142) (-597) (-1052) (-1337) (-1337) (-1228) (-1013) (-284)
private def b20 := f8 142 (-313) (-3072) (-1052) (-1052) (-943) (-109) 0
private def b21 := f8 1385 1029 574 190 190 299 514 1243
private def b22 := f8 (-2754) 0 0 0 0 0 0 0
private def b23 := f8 5424 5808 5296 5808 5808 5808 5808 5808
private def b24 := f8 (-5808) (-5808) (-9876) (-9236) (-5808) (-5808) (-5808) (-5808)
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 (-1128) 24 24 24 24 24 24 24
private def sy3 : List ChainStep := [⟨20,0,0,b19⟩,⟨41,0,0,b20⟩,⟨62,0,48,b21⟩,⟨6,(-7),0,b22⟩,⟨13,0,0,b23⟩,⟨27,0,0,b24⟩,⟨34,0,0,b25⟩,⟨48,0,24,b26⟩]
private def b27 := f8 775 391 199 100 0 11 203 587
private def b28 := f8 (-86) (-470) (-662) (-762) (-751) (-559) (-175) (-275)
private def b29 := f8 188 100 (-388) (-487) (-576) (-576) (-384) 0
private def b30 := f8 (-612) 0 0 0 0 0 0 (-647)
private def b31 := f8 0 0 0 0 0 0 0 0
private def b32 := f8 0 0 0 0 0 0 0 0
private def b33 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,0,0,b27⟩,⟨35,0,0,b28⟩,⟨53,0,24,b29⟩,⟨8,0,0,b30⟩,⟨26,0,0,b31⟩,⟨44,0,0,b32⟩,⟨62,0,0,b33⟩]
private def b34 := f8 (-576) (-288) 0 388 676 (-160) (-448) (-736)
private def b35 := f8 (-388) (-676) (-2116) (-1799) (-1511) (-1223) (-836) (-548)
private def b36 := f8 1095 1124 1124 1124 1124 1124 1124 1131
private def b37 := f8 14956 14956 14956 14956 14956 14985 14185 14985
private def b38 := f8 (-38273) (-38273) (-38273) (-38273) (-38273) (-38273) (-38244) (-38244)
private def b39 := f8 23252 23260 23260 23260 23260 23260 23260 23288
private def b40 := f8 (-4) 24 24 24 24 24 24 31
private def sy5 : List ChainStep := [⟨26,0,0,b34⟩,⟨53,0,72,b35⟩,⟨8,0,0,b36⟩,⟨17,0,0,b37⟩,⟨35,0,0,b38⟩,⟨44,0,0,b39⟩,⟨62,0,24,b40⟩]
private def b41 := f8 17129 17129 17029 16882 16210 17029 17029 16928
private def b42 := f8 (-21643) (-21643) (-21497) (-21643) (-21744) (-21744) (-21744) (-21598)
private def b43 := f8 4726 4726 4662 4726 4726 4662 4726 4726
private def b44 := f8 64 0 0 64 0 0 64 128
private def sy6 : List ChainStep := [⟨19,(-7),0,b41⟩,⟨39,0,10,b42⟩,⟨9,7,0,b43⟩,⟨49,0,16,b44⟩]
private def b45 := f8 4112 4272 4112 4272 4272 4112 4176 4112
private def b46 := f8 (-1792) (-1856) (-1792) (-1952) (-1952) (-1792) (-1952) (-1792)
private def b47 := f8 (-2320) (-2320) (-2320) (-2320) (-2320) (-2320) (-2448) (-2928)
private def b48 := f8 0 0 0 0 0 0 0 0
private def b49 := f8 3536 3536 3536 3536 3536 3536 3344 3536
private def sy7 : List ChainStep := [⟨21,0,0,b45⟩,⟨43,0,40,b46⟩,⟨10,0,0,b47⟩,⟨32,0,0,b48⟩,⟨54,0,40,b49⟩]
private def b50 := f8 (-192) 0 0 192 192 0 (-32) (-192)
private def b51 := f8 11360 11200 11168 10976 10976 11168 11168 11360
private def b52 := f8 (-11168) (-11168) (-11168) (-11168) (-11168) (-11168) (-11168) (-11168)
private def b53 := f8 (-256) 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b50⟩,⟨51,0,48,b51⟩,⟨12,0,0,b52⟩,⟨38,0,48,b53⟩]
private def b54 := f8 (-1408) (-1408) (-1408) (-1408) (-1408) (-1408) (-1408) (-5568)
private def b55 := f8 1408 1408 1408 1408 1408 1408 1408 512
private def b56 := f8 (-256) 0 0 (-256) 0 0 0 0
private def sy9 : List ChainStep := [⟨16,0,0,b54⟩,⟨33,0,0,b55⟩,⟨50,0,64,b56⟩]
private def b57 := f8 (-2992) (-2992) (-2992) (-2992) (-2992) (-2992) (-2992) (-2992)
private def b58 := f8 0 0 0 0 0 0 0 0
private def b59 := f8 3064 3064 3064 3064 3064 2936 3064 3064
private def sy10 : List ChainStep := [⟨18,0,0,b57⟩,⟨37,0,0,b58⟩,⟨56,0,72,b59⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a14 (xIdx s) + a22 (xIdx s) + b14 (yIdx s) + b22 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 9 => a43 (xIdx s) + b43 (yIdx s)
  | 10 => a47 (xIdx s) + b47 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a52 (xIdx s) + b52 (yIdx s)
  | 13 => a12 (xIdx s) + a23 (xIdx s) + b12 (yIdx s) + b23 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a54 (xIdx s) + b54 (yIdx s)
  | 17 => a8 (xIdx s) + a27 (xIdx s) + a37 (xIdx s) + b8 (yIdx s) + b27 (yIdx s) + b37 (yIdx s)
  | 18 => a57 (xIdx s) + b57 (yIdx s)
  | 19 => m4 s + a41 (xIdx s) + b41 (yIdx s)
  | 20 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 21 => a45 (xIdx s) + b45 (yIdx s)
  | 22 => m6 s
  | 24 => m8 s
  | 25 => a50 (xIdx s) + b50 (yIdx s)
  | 26 => a31 (xIdx s) + a34 (xIdx s) + b31 (yIdx s) + b34 (yIdx s)
  | 27 => m10 s + a11 (xIdx s) + a24 (xIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 28 => m11 s
  | 30 => m13 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a48 (xIdx s) + b48 (yIdx s)
  | 33 => a55 (xIdx s) + b55 (yIdx s)
  | 34 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 35 => m1 s + a6 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b6 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => a58 (xIdx s) + b58 (yIdx s)
  | 38 => a53 (xIdx s) + b53 (yIdx s)
  | 39 => m5 s + a4 (xIdx s) + a42 (xIdx s) + b4 (yIdx s) + b42 (yIdx s)
  | 41 => a9 (xIdx s) + a13 (xIdx s) + a20 (xIdx s) + b9 (yIdx s) + b13 (yIdx s) + b20 (yIdx s)
  | 43 => a46 (xIdx s) + b46 (yIdx s)
  | 44 => m3 s + a32 (xIdx s) + a39 (xIdx s) + b32 (yIdx s) + b39 (yIdx s)
  | 45 => m7 s
  | 48 => a17 (xIdx s) + a26 (xIdx s) + b17 (yIdx s) + b26 (yIdx s)
  | 49 => m9 s + a44 (xIdx s) + b44 (yIdx s)
  | 50 => a56 (xIdx s) + b56 (yIdx s)
  | 51 => a51 (xIdx s) + b51 (yIdx s)
  | 53 => a10 (xIdx s) + a29 (xIdx s) + a35 (xIdx s) + b10 (yIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 54 => a49 (xIdx s) + b49 (yIdx s)
  | 56 => a59 (xIdx s) + b59 (yIdx s)
  | 57 => m12 s
  | 61 => m14 s
  | 62 => a18 (xIdx s) + a21 (xIdx s) + a33 (xIdx s) + a40 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b33 (yIdx s) + b40 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2140125 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 16 * ((X s1 + X s2 + (-9)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -32 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m4 s1 + m5 s2 - 21 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -315 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m6 s1 + m7 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -2400 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m8 s1 + m9 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m10 s - 48 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 24196 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m11 s1 + m12 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m13 s1 + m14 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 3249 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -216 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 14 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 2424 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 2192 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 67 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 29172 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 72 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 3496 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -64 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 48) (hq29 : q 29 = 63) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) (hne_35_55 : q 35 ≠ 55) (hne_35_57 : q 35 ≠ 57) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 35 then Or.inr (fun e => hne_35_55 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 35 then Or.inr (fun e => hne_35_57 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2140125 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -32 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-9) := by rw [Sx_12, hq23, hq47, hq59, Xf_48, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_48, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) + m5 (q 39) - 21 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -315 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m6 (q 22) + m7 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -2400 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m8 (q 24) + m9 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m10 (q 27) - 48 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 24196 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + 7 := by rw [Sx_28, hq55, Xf_56]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-7) := by rw [Sy_28, hq55, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m11 (q 28) + m12 (q 57) - 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m13 (q 30) + m14 (q 61) - 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (16 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 3249 := by
    convert chainVal_zero_le_dpList xq sx0 3249 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_48, Xf_7, Xf_56]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) - (8 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq47, hq59, Xf_48, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 13) + a13 (xq 41) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) - (24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ -216 := by
    convert chainVal_zero_le_dpList xq sx2 (-216) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a19 (xq 20) + a20 (xq 41) + a21 (xq 62) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) - (24 * Sx q 18 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18]; ring
  have hcx_5 : (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) - (56 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) - (10 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx6 14 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 2424 := by
    convert chainVal_zero_le_dpList xq sx7 2424 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ 2192 := by
    convert chainVal_zero_le_dpList xq sx8 2192 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (25 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 67 := by
    convert chainVal_zero_le_dpList yq sy0 67 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_48, Yf_7, Yf_56]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) - (8 * Sy q 6 ^ 2) ≤ 29172 := by
    convert chainVal_zero_le_dpList yq sy1 29172 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq47, hq59, Yf_48, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 13) + b13 (yq 41) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) - (24 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, hq55, Yf_56]; ring
  have hcy_3 : (b19 (yq 20) + b20 (yq 41) + b21 (yq 62) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq55, Yf_56]; ring
  have hcy_4 : (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) - (24 * Sy q 18 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18]; ring
  have hcy_5 : (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) - (72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) - (10 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 72 := by
    convert chainVal_zero_le_dpList yq sy6 72 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 3496 := by
    convert chainVal_zero_le_dpList yq sy7 3496 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ -64 := by
    convert chainVal_zero_le_dpList yq sy9 (-64) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_7, Yf_48, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 19) + m5 (q 39)) + (m6 (q 22) + m7 (q 45)) + (m8 (q 24) + m9 (q 49)) + (m10 (q 27)) + (m11 (q 28) + m12 (q 57)) + (m13 (q 30) + m14 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 13) + a13 (xq 41) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) + (a19 (xq 20) + a20 (xq 41) + a21 (xq 62) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) + (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) + (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) + (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) + (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) + (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) + (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 13) + b13 (yq 41) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) + (b19 (yq 20) + b20 (yq 41) + b21 (yq 62) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) + (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) + (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) + (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) + (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) + (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) + (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a14 (xq 6) + a22 (xq 6) + b14 (yq 6) + b22 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a30 (xq 8) + a36 (xq 8) + b30 (yq 8) + b36 (yq 8)) + (a43 (xq 9) + b43 (yq 9)) + (a47 (xq 10) + b47 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a52 (xq 12) + b52 (yq 12)) + (a12 (xq 13) + a23 (xq 13) + b12 (yq 13) + b23 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a54 (xq 16) + b54 (yq 16)) + (a8 (xq 17) + a27 (xq 17) + a37 (xq 17) + b8 (yq 17) + b27 (yq 17) + b37 (yq 17)) + (a57 (xq 18) + b57 (yq 18)) + (m4 (q 19) + a41 (xq 19) + b41 (yq 19)) + (a15 (xq 20) + a19 (xq 20) + b15 (yq 20) + b19 (yq 20)) + (a45 (xq 21) + b45 (yq 21)) + (m6 (q 22)) + 0 + (m8 (q 24)) + (a50 (xq 25) + b50 (yq 25)) + (a31 (xq 26) + a34 (xq 26) + b31 (yq 26) + b34 (yq 26)) + (m10 (q 27) + a11 (xq 27) + a24 (xq 27) + b11 (yq 27) + b24 (yq 27)) + (m11 (q 28)) + 0 + (m13 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a48 (xq 32) + b48 (yq 32)) + (a55 (xq 33) + b55 (yq 33)) + (a16 (xq 34) + a25 (xq 34) + b16 (yq 34) + b25 (yq 34)) + (m1 (q 35) + a6 (xq 35) + a28 (xq 35) + a38 (xq 35) + b6 (yq 35) + b28 (yq 35) + b38 (yq 35)) + 0 + (a58 (xq 37) + b58 (yq 37)) + (a53 (xq 38) + b53 (yq 38)) + (m5 (q 39) + a4 (xq 39) + a42 (xq 39) + b4 (yq 39) + b42 (yq 39)) + 0 + (a9 (xq 41) + a13 (xq 41) + a20 (xq 41) + b9 (yq 41) + b13 (yq 41) + b20 (yq 41)) + 0 + (a46 (xq 43) + b46 (yq 43)) + (m3 (q 44) + a32 (xq 44) + a39 (xq 44) + b32 (yq 44) + b39 (yq 44)) + (m7 (q 45)) + 0 + 0 + (a17 (xq 48) + a26 (xq 48) + b17 (yq 48) + b26 (yq 48)) + (m9 (q 49) + a44 (xq 49) + b44 (yq 49)) + (a56 (xq 50) + b56 (yq 50)) + (a51 (xq 51) + b51 (yq 51)) + 0 + (a10 (xq 53) + a29 (xq 53) + a35 (xq 53) + b10 (yq 53) + b29 (yq 53) + b35 (yq 53)) + (a49 (xq 54) + b49 (yq 54)) + 0 + (a59 (xq 56) + b59 (yq 56)) + (m12 (q 57)) + 0 + 0 + 0 + (m14 (q 61)) + (a18 (xq 62) + a21 (xq 62) + a33 (xq 62) + a40 (xq 62) + b18 (yq 62) + b21 (yq 62) + b33 (yq 62) + b40 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 21 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 48 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 16 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 6 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 18 ^ 2 + 56 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2 + 10 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 25 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 6 ^ 2 + 24 * Sy q 14 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 24 * Sy q 18 ^ 2 + 72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2 + 10 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 144 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L8

namespace L9
private def U := f64 (f8 (-2159) (-1839) (-1739) (-1311) (-1679) 6183 (-2919) (-2299)) (f8 0 54 (-1763) 2758 0 9463 4853 1537) (f8 (-2352) 0 (-1674) 7905 1687 78 (-1774) 0) (f8 (-783) 46 1 1816 (-1630) 27244 (-1534) 0) (f8 (-487) 0 0 0 (-2159) (-588) (-555) 0) (f8 (-2159) 1 (-2159) 1558 1 (-1030) (-2159) 28420) (f8 0 1715 (-809) 0 (-2159) 1 (-252) 25676) (f8 0 (-510) (-2159) 34692 (-2159) (-463) 0 6201)
private def V := f64 (f8 0 13483 9886 8342 8342 9886 13504 0) (f8 13431 8342 5791 4639 4639 5791 8354 13591) (f8 9886 5791 3695 2799 2799 3695 5791 9886) (f8 8342 4639 2799 2287 2287 2799 4639 8342) (f8 8342 4639 2799 2287 2287 2799 4639 8342) (f8 9886 5791 3695 2799 2799 3695 5791 9886) (f8 13439 8358 5791 4639 4639 5791 8362 13509) (f8 0 13435 9897 8342 8342 9897 13456 0)
private def okI (i : Fin 64) : Bool := i.val != 29 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 23 && s.val == 48) && !(i.val == 23 && s.val == 57)
private def m0 := f64 (f8 0 (-3927) (-3895) (-3863) (-3877) (-3907) (-3939) 0) (f8 (-3909) (-3895) (-3863) (-3831) (-3845) (-4320) (-3907) (-3939)) (f8 (-3877) (-3845) (-3813) (-3781) (-5792) (-3845) (-3877) (-3907)) (f8 (-3845) (-3813) (-3781) (-3685) (-3781) (-3813) (-3845) (-3813)) (f8 (-3830) (-3798) (-5792) (-3781) (-3813) (-3845) (-3877) (-3883)) (f8 (-3862) (-3830) (-5200) (-3813) (-3781) (-3813) (-3883) (-3915)) (f8 (-3894) (-3911) (-3895) (-3863) (-3851) (-3883) (-3915) (-3947)) (f8 0 (-3943) (-3927) (-3895) (-3883) (-3915) (-3947) 0)
private def m1 := f64 (f8 0 3947 3915 3883 3895 3927 3943 0) (f8 3947 3569 3845 3813 3845 3877 3565 3894) (f8 3915 3845 3813 3781 3813 3845 3830 3862) (f8 3845 3877 3845 3813 3717 3749 1808 3830) (f8 3813 1800 0 (-1309) 3685 3717 3813 3845) (f8 3845 3877 3845 3749 3717 3749 3845 3877) (f8 3939 3907 3877 3845 3813 3845 3557 3909) (f8 0 3939 3907 3877 3863 3895 3927 0)
private def m2 := f64 (f8 0 (-3717) (-208) 56 (-32) (-1847) (-3737) 0) (f8 (-296) (-208) (-120) (-32) (-32) (-32) 56 (-32)) (f8 (-1847) (-344) 88 56 56 56 (-344) (-1847)) (f8 (-144) (-56) 56 320 (-296) 56 (-32) (-32)) (f8 (-1167) (-32) 56 (-296) 144 56 (-32) (-120)) (f8 (-88) 0 88 56 56 88 0 (-88)) (f8 (-3672) 88 0 (-32) (-32) (-120) (-88) (-176)) (f8 0 (-3669) (-88) (-120) (-120) (-208) (-120) 0)
private def m3 := f64 (f8 0 120 208 (-311) 120 88 (-2113) 0) (f8 176 88 0 32 32 0 (-88) 0) (f8 88 0 (-88) (-56) (-56) (-144) 0 88) (f8 120 32 (-56) (-976) (-976) (-144) 32 120) (f8 (-311) 32 (-368) (-976) (-976) (-232) 32 144) (f8 120 32 (-56) (-144) (-232) (-144) 0 232) (f8 (-2048) (-56) 32 32 32 0 88 296) (f8 0 (-2045) 120 32 (-56) 32 296 0)
private def m4 := f64 (f8 0 8268 8364 8524 8748 9036 9388 0) (f8 7820 7852 7948 8108 8332 8620 8972 9388) (f8 7468 7500 7596 7756 7980 8268 8620 9036) (f8 7180 7212 7308 7468 7692 7980 8332 8748) (f8 6956 6988 7084 7244 7468 7756 8108 8524) (f8 6796 6828 6924 7084 7308 7596 7948 8364) (f8 0 6732 6828 6988 7212 7500 7852 8268) (f8 0 0 6796 6956 7180 7468 7820 0)
private def m5 := f64 (f8 0 0 80 96 163 83 163 0) (f8 0 80 160 176 96 163 83 160) (f8 80 160 240 256 176 96 160 80) (f8 96 176 (-496) 496 256 176 96 160) (f8 176 256 176 256 (-1200) 160 96 160) (f8 96 176 96 176 160 80 160 80) (f8 16 96 160 96 176 160 192 160) (f8 0 160 80 160 160 80 112 0)
private def m6 := f64 (f8 0 304 336 256 256 336 54 0) (f8 256 224 256 240 320 (-553) 320 400) (f8 336 256 336 256 240 320 240 320) (f8 256 320 256 240 0 80 160 240) (f8 256 320 (-2553) (-3721) (-3705) (-2553) 240 320) (f8 336 256 320 80 0 (-1777) 256 336) (f8 256 333 253 320 240 256 336 416) (f8 0 253 333 253 320 336 416 0)
private def m7 := f64 (f8 0 224 112 0 (-711) 112 224 0) (f8 (-2920) 112 0 112 112 0 112 0) (f8 (-112) 0 112 144 32 112 0 (-1295)) (f8 0 112 224 224 112 224 112 0) (f8 48 112 32 560 224 224 112 144) (f8 160 48 160 224 32 112 (-80) (-192)) (f8 (-2928) (-192) (-80) 112 112 0 (-192) (-304)) (f8 0 (-2925) (-1306) (-711) 0 (-112) (-80) 0)
private def m8 := f64 (f8 0 16 48 (-64) (-64) 48 240 0) (f8 240 48 (-64) (-176) (-176) (-112) 0 (-112)) (f8 (-96) (-64) (-448) (-400) (-512) (-400) (-112) (-224)) (f8 (-208) (-176) (-288) (-512) (-624) (-512) (-176) (-112)) (f8 (-96) (-176) (-768) (-176) (-1472) (-400) (-176) (-231)) (f8 48 (-64) (-176) (-96) (-768) (-176) (-64) 48) (f8 (-64) (-176) (-64) (-176) (-176) (-64) (-176) (-1750)) (f8 0 (-1677) (-570) (-64) (-64) (-176) (-1697) 0)
private def m9 := f64 (f8 0 (-2773) 120 79 0 120 (-2793) 0) (f8 (-2720) 99 0 120 120 0 95 0) (f8 120 0 72 192 240 120 0 (-1159)) (f8 79 120 (-24) 120 0 120 120 (-607)) (f8 0 120 120 0 (-120) 0 120 79) (f8 (-1159) 0 120 0 0 120 0 120) (f8 (-2728) (-120) 0 120 120 0 (-120) 0) (f8 0 (-2725) 120 0 79 (-120) (-2745) 0)
private def m10 := f64 (f8 0 240 41 (-79) 0 (-120) (-1497) 0) (f8 (-1424) 120 0 (-120) (-120) 0 120 240) (f8 (-375) 0 (-120) 0 0 (-120) 0 120) (f8 (-79) (-120) 0 120 0 (-776) (-120) 0) (f8 0 (-120) (-776) (-1512) (-1512) 0 (-120) (-79)) (f8 120 0 (-120) (-240) (-192) (-72) 0 (-120)) (f8 0 (-95) 0 (-120) (-120) 0 (-99) (-1502)) (f8 0 0 (-120) 0 (-79) (-120) 0 0)
private def m11 := f64 (f8 0 (-70) (-57) (-70) (-105) (-70) (-105) 0) (f8 0 (-35) (-70) (-105) (-139) (-105) (-139) (-105)) (f8 (-35) (-1326) (-105) (-139) (-105) (-70) (-1341) (-70)) (f8 0 (-35) (-70) (-105) (-70) (-35) (-1974) (-35)) (f8 35 0 (-35) 0 (-35) 0 (-35) 0) (f8 0 (-35) (-70) (-35) (-70) (-35) 0 (-35)) (f8 35 0 (-35) 0 (-35) (-48) (-35) (-70)) (f8 0 35 0 35 0 (-13) 0 0)
private def m12 := f64 (f8 0 0 13 0 (-35) 0 (-35) 0) (f8 70 35 48 35 0 35 0 (-35)) (f8 35 0 35 70 35 70 35 0) (f8 0 35 0 (-4714) 0 35 0 (-35)) (f8 35 70 35 70 35 70 35 0) (f8 70 105 70 105 139 105 70 35) (f8 105 139 105 139 105 70 35 0) (f8 0 105 70 105 70 57 70 0)
private def a0 := f8 22 15 11 4 0 (-24) (-28) (-35)
private def a1 := f8 46 39 35 (-178) 7 0 (-4) (-11)
private def a2 := f8 245 211 183 150 55 22 (-11) (-39)
private def a3 := f8 1945 1961 1964 1980 1996 2044 2107 2161
private def a4 := f8 (-1991) (-1929) (-1913) (-1874) (-1811) (-1748) (-2189) (-1729)
private def a5 := f8 239 255 258 (-432) 273 0 401 455
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,7,a1⟩,⟨15,(-7),8,a2⟩,⟨7,7,0,a3⟩,⟨23,0,0,a4⟩,⟨39,0,4,a5⟩]
private def a6 := f8 (-668) (-261) 0 (-778) (-32) 0 0 32
private def a7 := f8 80 (-96) (-64) (-96) (-96) (-64) (-64) (-32)
private def a8 := f8 88 0 (-56) (-88) (-88) (-56) (-56) (-24)
private def a9 := f8 (-7073) (-7065) (-7065) (-7065) (-7065) (-7065) (-7065) (-7065)
private def a10 := f8 7013 7013 7013 7013 7013 7013 7021 7002
private def a11 := f8 (-656) (-656) (-656) (-656) (-656) (-648) (-640) (-640)
private def a12 := f8 6398 6398 6398 6390 6398 6398 6406 6414
private def sx1 : List ChainStep := [⟨23,(-7),0,a6⟩,⟨11,(-7),0,a7⟩,⟨35,0,4,a8⟩,⟨5,7,0,a9⟩,⟨17,0,0,a10⟩,⟨41,0,0,a11⟩,⟨53,0,2,a12⟩]
private def a13 := f8 7 0 41 121 249 421 631 889
private def a14 := f8 8 32 3 77 77 48 24 0
private def a15 := f8 32 8 (-21) (-45) (-45) (-21) 0 24
private def a16 := f8 (-39) (-39) (-39) (-39) (-39) (-39) (-39) (-39)
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 6 6 6 6 (-42) (-42) 6 6
private def sx2 : List ChainStep := [⟨27,7,5,a13⟩,⟨13,0,0,a14⟩,⟨41,0,6,a15⟩,⟨6,0,0,a16⟩,⟨20,0,0,a17⟩,⟨34,0,0,a18⟩,⟨48,0,0,a19⟩,⟨62,0,6,a20⟩]
private def a21 := f8 (-205) (-289) (-385) (-409) (-409) (-341) (-345) (-205)
private def a22 := f8 205 160 (-517) 0 0 69 176 245
private def a23 := f8 136 112 16 (-69) (-69) 0 96 176
private def a24 := f8 (-830) 41 41 41 41 41 41 (-580)
private def a25 := f8 0 0 0 0 0 (-123) 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def a27 := f8 0 0 0 0 0 0 0 0
private def a28 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a21⟩,⟨41,0,0,a22⟩,⟨62,0,12,a23⟩,⟨6,7,0,a24⟩,⟨13,0,0,a25⟩,⟨27,0,0,a26⟩,⟨34,0,0,a27⟩,⟨48,0,0,a28⟩]
private def a29 := f8 (-6300) (-6396) (-6444) (-6644) (-6644) (-6444) (-6521) (-6308)
private def a30 := f8 6332 6396 6300 5123 5123 6300 6396 6484
private def a31 := f8 (-2152) (-2200) (-2296) (-2432) (-2344) (-2296) (-2208) (-2112)
private def a32 := f8 2166 2166 2166 2166 2166 2166 2166 2166
private def a33 := f8 0 0 0 0 0 0 0 0
private def a34 := f8 0 0 0 0 0 0 0 0
private def a35 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,0,0,a29⟩,⟨35,0,0,a30⟩,⟨53,0,6,a31⟩,⟨8,0,0,a32⟩,⟨26,0,0,a33⟩,⟨44,0,0,a34⟩,⟨62,0,5,a35⟩]
private def a36 := f8 (-80) 0 72 288 216 64 (-8) (-80)
private def a37 := f8 368 296 144 72 0 72 288 360
private def a38 := f8 (-300) (-292) (-292) (-292) (-292) (-292) (-292) (-288)
private def a39 := f8 (-4) (-4) (-4) (-4) (-4) (-4) 0 4
private def a40 := f8 (-8) (-8) (-8) (-8) (-8) (-8) 0 0
private def a41 := f8 4 8 8 8 8 8 8 16
private def a42 := f8 (-7) (-7) (-7) (-7) (-7) (-7) 1 1
private def sx5 : List ChainStep := [⟨26,0,0,a36⟩,⟨53,0,18,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,1,a42⟩]
private def a43 := f8 (-4642) (-4818) (-4954) (-5026) (-5026) (-4954) (-4882) (-4810)
private def a44 := f8 5194 5018 4882 4810 4810 4882 4954 5026
private def a45 := f8 16 8 0 8 8 0 (-8) 8
private def a46 := f8 133 125 117 117 125 117 0 125
private def sx6 : List ChainStep := [⟨19,(-7),0,a43⟩,⟨39,0,8,a44⟩,⟨9,7,0,a45⟩,⟨49,0,4,a46⟩]
private def a47 := f8 (-160) (-144) (-160) (-120) (-120) (-160) (-160) (-160)
private def a48 := f8 0 0 0 (-40) (-40) 0 (-16) 0
private def a49 := f8 160 160 160 160 160 160 160 (-823)
private def a50 := f8 0 0 0 0 0 0 0 0
private def a51 := f8 0 0 0 0 0 (-41) (-16) 0
private def sx7 : List ChainStep := [⟨21,0,0,a47⟩,⟨43,0,10,a48⟩,⟨10,0,0,a49⟩,⟨32,0,0,a50⟩,⟨54,0,10,a51⟩]
private def a52 := f8 (-48) 0 (-48) 0 0 (-48) (-8) (-56)
private def a53 := f8 8 (-40) 0 (-48) (-48) 0 (-48) 0
private def a54 := f8 48 48 48 48 48 48 48 48
private def a55 := f8 (-87) 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a52⟩,⟨51,0,12,a53⟩,⟨12,0,0,a54⟩,⟨38,0,12,a55⟩]
private def a56 := f8 (-1150) (-87) (-87) (-87) (-87) (-87) (-87) (-1150)
private def a57 := f8 0 0 0 0 0 0 0 (-247)
private def a58 := f8 16 103 103 23 23 103 103 16
private def sx9 : List ChainStep := [⟨16,0,0,a56⟩,⟨33,0,0,a57⟩,⟨50,0,16,a58⟩]
private def a59 := f8 0 0 0 0 0 0 0 (-151)
private def a60 := f8 (-151) 0 0 (-48) (-48) 0 0 (-151)
private def a61 := f8 0 0 (-9) 0 0 (-9) 0 0
private def sx10 : List ChainStep := [⟨18,0,0,a59⟩,⟨37,0,0,a60⟩,⟨56,0,18,a61⟩]
private def b0 := f8 3130 3141 3141 3147 3148 3154 3155 3165
private def b1 := f8 (-3165) (-3154) (-3154) (-3147) (-3147) (-3141) (-3140) (-3130)
private def b2 := f8 (-309) (-284) (-259) (-179) (-240) 25 50 75
private def b3 := f8 67 51 38 26 13 0 (-16) (-23)
private def b4 := f8 16 0 (-13) (-26) (-38) (-51) (-67) (-77)
private def b5 := f8 90 (-9) (-395) (-819) 35 (-391) 7 0
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,6,b1⟩,⟨15,7,8,b2⟩,⟨7,(-7),0,b3⟩,⟨23,0,0,b4⟩,⟨39,0,4,b5⟩]
private def b6 := f8 15 0 (-19) (-675) (-465) (-653) (-420) (-418)
private def b7 := f8 (-400) (-424) (-443) (-458) (-473) (-443) (-411) (-400)
private def b8 := f8 0 (-24) (-43) (-58) (-66) (-55) (-23) 0
private def b9 := f8 455 463 463 455 455 463 468 471
private def b10 := f8 0 (-7) (-7) (-7) 1 9 14 22
private def b11 := f8 (-657) (-657) (-665) (-665) (-657) (-653) (-645) (-637)
private def b12 := f8 627 619 619 619 627 632 640 648
private def sy1 : List ChainStep := [⟨23,7,0,b6⟩,⟨11,(-7),0,b7⟩,⟨35,0,4,b8⟩,⟨5,7,0,b9⟩,⟨17,0,0,b10⟩,⟨41,0,0,b11⟩,⟨53,0,2,b12⟩]
private def b13 := f8 160 101 1200 768 432 200 80 0
private def b14 := f8 (-7691) (-7715) (-7707) (-7683) (-7683) (-7715) (-7728) (-7760)
private def b15 := f8 7765 7733 7709 7688 7664 7664 7688 7696
private def b16 := f8 (-13) (-13) (-13) (-13) (-13) (-13) (-13) (-197)
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 1571 1571 1571 1571 1571 1571 1571 1571
private def b19 := f8 (-1571) (-1571) (-1571) (-1571) (-1571) (-1571) (-1571) (-1571)
private def b20 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-7),12,b13⟩,⟨13,0,0,b14⟩,⟨41,0,6,b15⟩,⟨6,0,0,b16⟩,⟨20,0,0,b17⟩,⟨34,0,0,b18⟩,⟨48,0,0,b19⟩,⟨62,0,6,b20⟩]
private def b21 := f8 181 145 49 (-24) (-24) 0 96 181
private def b22 := f8 78 (-11) (-107) (-1345) (-181) (-96) 0 24
private def b23 := f8 73 0 (-202) (-185) (-185) (-107) (-11) 19
private def b24 := f8 1359 1359 1359 1359 1359 1359 1359 673
private def b25 := f8 (-1489) (-1421) (-1557) (-1421) (-1421) (-1421) (-1421) (-1421)
private def b26 := f8 1613 1613 431 1613 1613 1613 1613 1613
private def b27 := f8 (-1613) (-1613) (-1613) (-1613) (-1613) (-1613) (-1613) (-1613)
private def b28 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b21⟩,⟨41,0,0,b22⟩,⟨62,0,12,b23⟩,⟨6,(-7),0,b24⟩,⟨13,0,0,b25⟩,⟨27,0,0,b26⟩,⟨34,0,0,b27⟩,⟨48,0,0,b28⟩]
private def b29 := f8 (-87) (-137) (-230) (-377) (-333) (-246) (-201) (-114)
private def b30 := f8 201 109 16 (-1195) (-45) 0 87 131
private def b31 := f8 75 (-17) (-110) (-202) (-170) (-126) (-39) 5
private def b32 := f8 607 604 599 596 596 599 599 591
private def b33 := f8 3 0 (-5) (-8) (-8) (-8) (-5) (-13)
private def b34 := f8 (-514) (-519) (-527) (-530) (-530) (-530) (-527) (-531)
private def b35 := f8 3997 3994 3986 3981 3981 3981 3984 3981
private def sy4 : List ChainStep := [⟨17,0,0,b29⟩,⟨35,0,0,b30⟩,⟨53,0,6,b31⟩,⟨8,0,0,b32⟩,⟨26,0,0,b33⟩,⟨44,0,0,b34⟩,⟨62,0,1,b35⟩]
private def b36 := f8 719 870 874 946 946 874 850 778
private def b37 := f8 168 96 72 0 0 72 77 149
private def b38 := f8 (-3232) (-3232) (-3232) (-3232) (-3232) (-3232) (-3232) (-3232)
private def b39 := f8 2280 2286 2286 2286 2286 2286 2286 2286
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 0 0 0 0 0 0 0 0
private def b42 := f8 0 0 0 (-40) (-373) 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b36⟩,⟨53,0,18,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,5,b42⟩]
private def b43 := f8 155 112 0 (-80) (-80) 0 80 155
private def b44 := f8 150 37 (-75) (-155) (-155) (-80) 0 80
private def b45 := f8 (-3) (-3) (-19) (-3) (-3) (-19) (-8) 8
private def b46 := f8 11 (-5) (-5) 11 (-5) (-5) (-13) 27
private def sy6 : List ChainStep := [⟨19,(-7),0,b43⟩,⟨39,0,8,b44⟩,⟨9,7,0,b45⟩,⟨49,0,4,b46⟩]
private def b47 := f8 0 40 0 40 40 0 40 0
private def b48 := f8 40 0 40 0 0 40 0 40
private def b49 := f8 (-40) (-40) (-40) (-56) (-40) (-40) (-40) (-40)
private def b50 := f8 0 0 0 0 0 0 0 0
private def b51 := f8 10 10 (-15) 10 10 10 10 10
private def sy7 : List ChainStep := [⟨21,0,0,b47⟩,⟨43,0,10,b48⟩,⟨10,0,0,b49⟩,⟨32,0,0,b50⟩,⟨54,0,10,b51⟩]
private def b52 := f8 13 13 21 69 69 21 0 13
private def b53 := f8 1714 1727 1706 1658 1658 1706 1714 1714
private def b54 := f8 (-1727) (-1727) (-1727) (-1727) (-1727) (-1727) (-1727) (-2790)
private def b55 := f8 (-48) 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b52⟩,⟨51,0,12,b53⟩,⟨12,0,0,b54⟩,⟨38,0,12,b55⟩]
private def b56 := f8 (-303) 712 760 760 760 760 760 (-303)
private def b57 := f8 (-895) (-895) (-895) (-895) (-895) (-895) (-895) (-895)
private def b58 := f8 144 151 151 151 151 151 151 144
private def sy9 : List ChainStep := [⟨16,0,0,b56⟩,⟨33,0,0,b57⟩,⟨50,0,16,b58⟩]
private def b59 := f8 (-768) 103 103 103 103 103 103 0
private def b60 := f8 (-206) (-103) (-103) (-103) (-103) (-103) (-103) (-206)
private def b61 := f8 (-342) (-342) (-351) (-342) (-342) (-342) (-342) (-342)
private def sy10 : List ChainStep := [⟨18,0,0,b59⟩,⟨37,0,0,b60⟩,⟨56,0,18,b61⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a9 (xIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a32 (xIdx s) + a38 (xIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 9 => a45 (xIdx s) + b45 (yIdx s)
  | 10 => a49 (xIdx s) + b49 (yIdx s)
  | 11 => a7 (xIdx s) + b7 (yIdx s)
  | 12 => a54 (xIdx s) + b54 (yIdx s)
  | 13 => a14 (xIdx s) + a25 (xIdx s) + b14 (yIdx s) + b25 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a56 (xIdx s) + b56 (yIdx s)
  | 17 => a10 (xIdx s) + a29 (xIdx s) + a39 (xIdx s) + b10 (yIdx s) + b29 (yIdx s) + b39 (yIdx s)
  | 18 => a59 (xIdx s) + b59 (yIdx s)
  | 19 => a43 (xIdx s) + b43 (yIdx s)
  | 20 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 21 => a47 (xIdx s) + b47 (yIdx s)
  | 22 => m2 s
  | 23 => m4 s + a4 (xIdx s) + a6 (xIdx s) + b4 (yIdx s) + b6 (yIdx s)
  | 24 => m5 s
  | 25 => a52 (xIdx s) + b52 (yIdx s)
  | 26 => a33 (xIdx s) + a36 (xIdx s) + b33 (yIdx s) + b36 (yIdx s)
  | 27 => a13 (xIdx s) + a26 (xIdx s) + b13 (yIdx s) + b26 (yIdx s)
  | 28 => m7 s
  | 30 => m9 s
  | 31 => m11 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a50 (xIdx s) + b50 (yIdx s)
  | 33 => a57 (xIdx s) + b57 (yIdx s)
  | 34 => a18 (xIdx s) + a27 (xIdx s) + b18 (yIdx s) + b27 (yIdx s)
  | 35 => a8 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b8 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 37 => a60 (xIdx s) + b60 (yIdx s)
  | 38 => a55 (xIdx s) + b55 (yIdx s)
  | 39 => a5 (xIdx s) + a44 (xIdx s) + b5 (yIdx s) + b44 (yIdx s)
  | 41 => a11 (xIdx s) + a15 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b15 (yIdx s) + b22 (yIdx s)
  | 43 => a48 (xIdx s) + b48 (yIdx s)
  | 44 => m1 s + a34 (xIdx s) + a41 (xIdx s) + b34 (yIdx s) + b41 (yIdx s)
  | 45 => m3 s
  | 48 => a19 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b28 (yIdx s)
  | 49 => m6 s + a46 (xIdx s) + b46 (yIdx s)
  | 50 => a58 (xIdx s) + b58 (yIdx s)
  | 51 => a53 (xIdx s) + b53 (yIdx s)
  | 53 => a12 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b12 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 54 => a51 (xIdx s) + b51 (yIdx s)
  | 56 => a61 (xIdx s) + b61 (yIdx s)
  | 57 => m8 s
  | 61 => m10 s
  | 62 => a20 (xIdx s) + a23 (xIdx s) + a35 (xIdx s) + a42 (xIdx s) + b20 (yIdx s) + b23 (yIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 63 => m12 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 533498 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_24_ok : ∀ s : Fin 64, okS s = true → okP 23 s = true → m4 s - 8 * ((X s + (-7)) ^ 2 + (Y s + 7) ^ 2) ≤ 6668 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m5 s1 + m6 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 416 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m7 s1 + m8 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m9 s1 + m10 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m11 s1 + m12 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 11 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 444 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 5614 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 11 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ -5 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 133 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -10 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ -18 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -309 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 3985 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -4 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -360 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq29 : q 29 = 63) (hq47 : q 47 = 7) (hq55 : q 55 = 56) (hq59 : q 59 = 0) (hne_23_48 : q 23 ≠ 48) (hne_23_57 : q 23 ≠ 57) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 23 then Or.inr (fun e => hne_23_48 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 23 then Or.inr (fun e => hne_23_57 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk29 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 533498 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 1 * W i * R (q i)) = 1 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m2 (q 22) + m3 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_24 : m4 (q 23) - 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) ≤ 6668 := by
    have hb := b2_24_ok (q 23) (hokS 23 (by decide)) (hokP 23)
    have hsx : Sx q 24 = X (q 23) + (-7) := by rw [Sx_24, hq47, Xf_7]; try ring
    have hsy : Sy q 24 = Y (q 23) + 7 := by rw [Sy_24, hq47, Yf_7]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m5 (q 24) + m6 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 416 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m7 (q 28) + m8 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ -64 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m9 (q 30) + m10 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m11 (q 31) + m12 (q 63) - 8 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 11 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39)) - (7 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 444 := by
    convert chainVal_zero_le_dpList xq sx0 444 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq47, hq55, Xf_7, Xf_56]; ring
  have hcx_1 : (a6 (xq 23) + a7 (xq 11) + a8 (xq 35) + a9 (xq 5) + a10 (xq 17) + a11 (xq 41) + a12 (xq 53)) - (4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 5614 := by
    convert chainVal_zero_le_dpList xq sx1 5614 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq29, hq47, hq59, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a13 (xq 27) + a14 (xq 13) + a15 (xq 41) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) - (5 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx2 11 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq55, Xf_56]; ring
  have hcx_3 : (a21 (xq 20) + a22 (xq 41) + a23 (xq 62) + a24 (xq 6) + a25 (xq 13) + a26 (xq 27) + a27 (xq 34) + a28 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_56]; ring
  have hcx_4 : (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) - (6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2) ≤ -5 := by
    convert chainVal_zero_le_dpList xq sx4 (-5) dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (18 * Sx q 27 ^ 2 + 1 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 133 := by
    convert chainVal_zero_le_dpList xq sx6 133 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList xq sx7 (-10) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a52 (xq 25) + a53 (xq 51) + a54 (xq 12) + a55 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a56 (xq 16) + a57 (xq 33) + a58 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a59 (xq 18) + a60 (xq 37) + a61 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ -18 := by
    convert chainVal_zero_le_dpList xq sx10 (-18) dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39)) - (6 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -309 := by
    convert chainVal_zero_le_dpList yq sy0 (-309) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq47, hq55, Yf_7, Yf_56]; ring
  have hcy_1 : (b6 (yq 23) + b7 (yq 11) + b8 (yq 35) + b9 (yq 5) + b10 (yq 17) + b11 (yq 41) + b12 (yq 53)) - (4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq29, hq47, hq59, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b13 (yq 27) + b14 (yq 13) + b15 (yq 41) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) - (12 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList yq sy2 (-6) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq55, Yf_56]; ring
  have hcy_3 : (b21 (yq 20) + b22 (yq 41) + b23 (yq 62) + b24 (yq 6) + b25 (yq 13) + b26 (yq 27) + b27 (yq 34) + b28 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_56]; ring
  have hcy_4 : (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) - (6 * Sy q 18 ^ 2 + 1 * Sy q 9 ^ 2) ≤ 3985 := by
    convert chainVal_zero_le_dpList yq sy4 3985 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (18 * Sy q 27 ^ 2 + 5 * Sy q 9 ^ 2) ≤ -4 := by
    convert chainVal_zero_le_dpList yq sy5 (-4) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ -360 := by
    convert chainVal_zero_le_dpList yq sy10 (-360) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 23)) + (m5 (q 24) + m6 (q 49)) + (m7 (q 28) + m8 (q 57)) + (m9 (q 30) + m10 (q 61)) + (m11 (q 31) + m12 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39)) + (a6 (xq 23) + a7 (xq 11) + a8 (xq 35) + a9 (xq 5) + a10 (xq 17) + a11 (xq 41) + a12 (xq 53)) + (a13 (xq 27) + a14 (xq 13) + a15 (xq 41) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) + (a21 (xq 20) + a22 (xq 41) + a23 (xq 62) + a24 (xq 6) + a25 (xq 13) + a26 (xq 27) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) + (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) + (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) + (a52 (xq 25) + a53 (xq 51) + a54 (xq 12) + a55 (xq 38)) + (a56 (xq 16) + a57 (xq 33) + a58 (xq 50)) + (a59 (xq 18) + a60 (xq 37) + a61 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39)) + (b6 (yq 23) + b7 (yq 11) + b8 (yq 35) + b9 (yq 5) + b10 (yq 17) + b11 (yq 41) + b12 (yq 53)) + (b13 (yq 27) + b14 (yq 13) + b15 (yq 41) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) + (b21 (yq 20) + b22 (yq 41) + b23 (yq 62) + b24 (yq 6) + b25 (yq 13) + b26 (yq 27) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) + (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) + (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) + (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) + (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) + (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a9 (xq 5) + b9 (yq 5)) + (a16 (xq 6) + a24 (xq 6) + b16 (yq 6) + b24 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a32 (xq 8) + a38 (xq 8) + b32 (yq 8) + b38 (yq 8)) + (a45 (xq 9) + b45 (yq 9)) + (a49 (xq 10) + b49 (yq 10)) + (a7 (xq 11) + b7 (yq 11)) + (a54 (xq 12) + b54 (yq 12)) + (a14 (xq 13) + a25 (xq 13) + b14 (yq 13) + b25 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a56 (xq 16) + b56 (yq 16)) + (a10 (xq 17) + a29 (xq 17) + a39 (xq 17) + b10 (yq 17) + b29 (yq 17) + b39 (yq 17)) + (a59 (xq 18) + b59 (yq 18)) + (a43 (xq 19) + b43 (yq 19)) + (a17 (xq 20) + a21 (xq 20) + b17 (yq 20) + b21 (yq 20)) + (a47 (xq 21) + b47 (yq 21)) + (m2 (q 22)) + (m4 (q 23) + a4 (xq 23) + a6 (xq 23) + b4 (yq 23) + b6 (yq 23)) + (m5 (q 24)) + (a52 (xq 25) + b52 (yq 25)) + (a33 (xq 26) + a36 (xq 26) + b33 (yq 26) + b36 (yq 26)) + (a13 (xq 27) + a26 (xq 27) + b13 (yq 27) + b26 (yq 27)) + (m7 (q 28)) + 0 + (m9 (q 30)) + (m11 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a50 (xq 32) + b50 (yq 32)) + (a57 (xq 33) + b57 (yq 33)) + (a18 (xq 34) + a27 (xq 34) + b18 (yq 34) + b27 (yq 34)) + (a8 (xq 35) + a30 (xq 35) + a40 (xq 35) + b8 (yq 35) + b30 (yq 35) + b40 (yq 35)) + 0 + (a60 (xq 37) + b60 (yq 37)) + (a55 (xq 38) + b55 (yq 38)) + (a5 (xq 39) + a44 (xq 39) + b5 (yq 39) + b44 (yq 39)) + 0 + (a11 (xq 41) + a15 (xq 41) + a22 (xq 41) + b11 (yq 41) + b15 (yq 41) + b22 (yq 41)) + 0 + (a48 (xq 43) + b48 (yq 43)) + (m1 (q 44) + a34 (xq 44) + a41 (xq 44) + b34 (yq 44) + b41 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a19 (xq 48) + a28 (xq 48) + b19 (yq 48) + b28 (yq 48)) + (m6 (q 49) + a46 (xq 49) + b46 (yq 49)) + (a58 (xq 50) + b58 (yq 50)) + (a53 (xq 51) + b53 (yq 51)) + 0 + (a12 (xq 53) + a31 (xq 53) + a37 (xq 53) + b12 (yq 53) + b31 (yq 53) + b37 (yq 53)) + (a51 (xq 54) + b51 (yq 54)) + 0 + (a61 (xq 56) + b61 (yq 56)) + (m8 (q 57)) + 0 + 0 + 0 + (m10 (q 61)) + (a20 (xq 62) + a23 (xq 62) + a35 (xq 62) + a42 (xq 62) + b20 (yq 62) + b23 (yq 62) + b35 (yq 62) + b42 (yq 62)) + (m12 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 8 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 7 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 5 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 5 * Sx q 9 ^ 2 + 18 * Sx q 27 ^ 2 + 1 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 6 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 12 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 1 * Sy q 9 ^ 2 + 18 * Sy q 27 ^ 2 + 5 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 4 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_24, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L9

theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro q h59 h29 h47 h55
  dsimp only
  rw [obj_eq_target q]
  by_cases hb_23_57 : q 23 = 57
  ·
    by_cases hb_35_55 : q 35 = 55
    ·
      exact L0.bound q hb_23_57 h29 hb_35_55 h47 h55 h59
    by_cases hb_35_48 : q 35 = 48
    ·
      exact L1.bound q hb_23_57 h29 hb_35_48 h47 h55 h59
    exact L2.bound q hb_23_57 h29 h47 h55 h59 hb_35_48 hb_35_55
  by_cases hb_23_48 : q 23 = 48
  ·
    by_cases hb_35_57 : q 35 = 57
    ·
      by_cases hb_39_15 : q 39 = 15
      ·
        by_cases hb_19_58 : q 19 = 58
        ·
          exact L3.bound q hb_19_58 hb_23_48 h29 hb_35_57 hb_39_15 h47 h55 h59
        by_cases hb_19_61 : q 19 = 61
        ·
          exact L4.bound q hb_19_61 hb_23_48 h29 hb_35_57 hb_39_15 h47 h55 h59
        exact L5.bound q hb_23_48 h29 hb_35_57 hb_39_15 h47 h55 h59 hb_19_58 hb_19_61
      exact L6.bound q hb_23_48 h29 hb_35_57 h47 h55 h59 hb_39_15
    by_cases hb_35_55 : q 35 = 55
    ·
      exact L7.bound q hb_23_48 h29 hb_35_55 h47 h55 h59
    exact L8.bound q hb_23_48 h29 h47 h55 h59 hb_35_55 hb_35_57
  exact L9.bound q h29 h47 h55 h59 hb_23_48 hb_23_57

end OMA.P_h2_r1_h2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.P_h2_r1_h2.solve
