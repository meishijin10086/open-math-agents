import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Proof of subcase q 23 = 56 of oeis-a261177 H2.R1 via coupled divisor-chain LP dual certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_h2_r1_h1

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
private def U := f64 (f8 (-27418) (-24858) (-24058) (-20634) (-23578) (-12560) (-29796) 1) (f8 (-20282) 2774 (-24570) 7314 (-25114) 0 (-1621) 0) (f8 (-40884) 0 (-21562) 0 4043 (-9109) (-22490) 202272) (f8 (-10010) (-7285) (-1781) 1 (-22298) 217952 (-22426) (-546)) (f8 0 0 0 51133 (-27418) (-15674) 0 151552) (f8 (-27418) 45921 (-27418) 2731 15627 (-20250) (-27418) 227360) (f8 (-22714) 0 (-14842) 2507 (-27418) 1 (-26852) 155104) (f8 (-14229) (-15642) (-27418) 277536 (-27418) (-13850) 0 30742)
private def V := f64 (f8 0 117877 89141 76789 76789 89141 118581 0) (f8 117877 76789 56474 47258 47258 56474 77109 0) (f8 89141 56474 39706 32538 32538 39706 56474 89141) (f8 76789 47258 32538 28442 28442 32538 47258 76789) (f8 76789 47258 32538 28442 28442 32538 47258 76789) (f8 89141 56474 39706 32538 32538 39706 56474 89141) (f8 118005 76917 56474 47258 47258 56474 77237 118453) (f8 0 0 89141 76789 76789 89141 118411 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 39 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-1638) 896 563 397 397 563 0) (f8 1331 832 397 64 (-102) (-102) 64 0) (f8 832 333 0 (-269) (-23550) (-17368) (-6987) 64) (f8 499 0 (-333) (-499) (-602) (-602) (-435) (-102)) (f8 333 (-166) (-23614) (-666) (-666) (-23614) (-435) (-102)) (f8 333 (-166) (-499) (-666) (-23614) (-499) (-333) 0) (f8 499 0 (-333) (-499) (-499) (-333) (-166) (-166)) (f8 0 0 0 (-998) (-166) 0 (-2121) 0)
private def m1 := f64 (f8 0 1818 (-3443) 1229 896 730 730 0) (f8 1894 (-8354) 1062 730 397 230 230 0) (f8 1395 (-22112) (-39341) 397 64 (-35330) (-102) 64) (f8 1062 563 230 64 (-45178) (-36756) (-269) (-102)) (f8 896 397 64 (-102) (-102) (-269) (-269) (-102)) (f8 730 230 (-102) (-269) (-269) (-102) (-102) 64) (f8 730 230 (-102) (-269) (-21831) (-102) 230 397) (f8 0 0 0 (-166) (-166) 0 333 0)
private def m2 := f64 (f8 0 (-939) (-1024) (-768) (-768) (-1024) (-832) 0) (f8 (-6144) (-768) (-768) (-6949) (-1024) (-832) (-1088) 0) (f8 (-1024) (-768) 0 (-16037) (-16037) (-11301) (-832) (-1088)) (f8 (-768) (-6949) 256 256 (-23845) (-16037) (-768) (-768)) (f8 (-768) (-6949) 0 (-23845) (-23845) (-16037) (-512) (-768)) (f8 (-1024) (-768) (-11301) 0 (-256) (-512) (-960) (-1216)) (f8 (-768) (-512) (-768) (-512) (-512) (-960) (-1216) (-1472)) (f8 0 0 (-1024) (-768) (-768) (-1216) (-1472) 0)
private def m3 := f64 (f8 0 1472 1024 768 768 1024 768 0) (f8 1472 1024 (-10085) 512 256 (-10085) 512 0) (f8 1024 768 512 256 (-29925) 256 512 1024) (f8 768 512 768 (-40421) (-40421) 0 256 768) (f8 768 768 (-29925) 0 (-40421) (-29925) (-15461) 768) (f8 1024 832 (-22501) (-29925) (-29925) 0 256 1024) (f8 1344 1088 832 1024 512 256 512 896) (f8 0 0 1024 768 768 1024 939 0)
private def m4 := f64 (f8 0 24704 23680 23168 23168 23680 24704 0) (f8 21632 20096 19072 18560 18560 19072 20096 0) (f8 17536 16000 14976 14464 14464 14976 16000 17536) (f8 13952 12416 11392 10880 10880 11392 12416 13952) (f8 10880 9344 8320 7808 7808 8320 9344 10880) (f8 8320 6784 5760 5248 5248 5760 6784 8320) (f8 6272 4736 3712 3200 3200 3712 4736 6272) (f8 0 0 2176 1664 1664 2176 3200 0)
private def m5 := f64 (f8 0 (-31451) (-16539) (-2816) (-2816) (-2560) (-32155) 0) (f8 (-31451) (-2112) (-4608) (-2112) (-2112) (-1856) (-2304) 0) (f8 (-16539) (-2112) (-1408) (-1408) (-1408) (-1664) (-4608) (-16539)) (f8 (-3008) (-2304) (-1408) 0 (-704) (-1408) (-2304) (-3008)) (f8 (-11099) (-2112) (-1408) 704 0 (-1408) (-2112) (-11099)) (f8 (-1152) (-1856) (-1152) (-1408) (-1408) (-1152) (-4608) (-2112)) (f8 (-448) (-2304) (-3008) (-2304) (-2112) (-4608) (-1152) (-448)) (f8 0 0 (-3712) (-3008) (-11099) (-2112) (-448) 0)
private def m6 := f64 (f8 0 448 1152 2816 3008 3712 (-15451) 0) (f8 (-14747) 1152 1856 2112 2112 1856 0 0) (f8 (-3931) 1856 704 0 0 704 1856 1152) (f8 2816 2112 (-1088) 0 (-704) (-1088) 2112 1856) (f8 3008 2112 0 (-5952) 0 704 2112 3008) (f8 3712 2368 1664 1408 704 1408 2112 (-3931)) (f8 (-14875) 2304 1856 2112 2112 2112 (-987) 0) (f8 0 0 2560 2816 2816 3520 0 0)
private def m7 := f64 (f8 0 (-17883) (-5760) (-5979) (-5120) (-5760) (-5120) 0) (f8 (-17883) (-5376) (-5120) (-4480) (-5632) (-5120) (-4800) 0) (f8 (-5376) (-4736) (-4096) (-3456) (-2560) (-3520) (-5120) (-5760)) (f8 (-4736) (-4096) (-2176) (-2560) (-1920) (-2560) (-4480) (-5120)) (f8 (-5376) (-4736) (-2816) (-896) 0 (-10368) (-5120) (-5760)) (f8 (-5760) (-5120) (-7808) (-10368) (-10368) (-3648) (-5120) (-5760)) (f8 (-5120) (-4480) (-5120) (-5632) (-4480) (-5120) (-5760) (-18459)) (f8 0 0 (-5760) (-5760) (-5979) (-8603) (-6400) 0)
private def m8 := f64 (f8 0 6400 5760 5120 5760 5760 5120 0) (f8 6400 4928 (-1381) 2560 (-5477) 4096 4480 0) (f8 5760 3200 1280 0 1280 2176 4096 5760) (f8 5760 2560 640 0 0 (-17381) 3456 5376) (f8 5120 3200 1280 640 0 0 0 4736) (f8 5760 (-1381) (-11237) 2560 3200 (-11237) 3456 5376) (f8 5440 4800 3840 3200 (-5477) 4736 5376 6016) (f8 0 0 5760 5120 5120 5760 2987 0)
private def m9 := f64 (f8 0 (-2688) (-11163) (-896) (-896) (-1792) (-896) 0) (f8 (-24539) (-1792) (-896) 0 0 (-896) 0 0) (f8 (-11163) (-896) 0 (-640) 896 0 (-896) (-1792)) (f8 (-896) 0 896 0 (-4224) 896 0 (-896)) (f8 (-896) 0 896 (-4224) (-4224) 896 0 (-896)) (f8 (-11163) (-896) 0 896 896 (-128) (-896) (-11163)) (f8 (-24667) (-1792) (-896) 0 0 (-896) 0 (-25115)) (f8 0 0 (-11163) (-6491) (-6491) 0 (-25073) 0)
private def m10 := f64 (f8 0 896 (-2971) 896 896 1792 2688 0) (f8 896 0 896 0 0 896 1792 0) (f8 1792 896 0 (-4736) (-896) 0 896 1792) (f8 896 0 (-4736) (-10368) 0 (-4736) 0 896) (f8 896 0 (-4736) 0 0 (-4736) 0 896) (f8 1792 896 0 (-4736) 0 (-2176) 896 1792) (f8 896 0 896 0 0 896 1792 (-12827)) (f8 0 0 1792 896 896 1792 2688 0)
private def m11 := f64 (f8 0 (-22043) (-960) (-4763) 0 960 (-22747) 0) (f8 (-1920) (-960) 0 960 960 0 (-960) 0) (f8 (-960) 0 960 1920 1920 960 0 960) (f8 (-4763) 960 (-192) 2880 4800 (-192) 960 0) (f8 539 960 (-192) 1920 4800 1920 960 (-4763)) (f8 (-9179) 0 960 (-192) (-192) 1152 0 (-9179)) (f8 (-22171) 859 0 960 960 192 (-5211) 0) (f8 0 0 (-960) (-4763) 192 1152 1499 0)
private def m12 := f64 (f8 0 (-11675) (-2907) (-192) 0 960 101 0) (f8 0 (-539) (-192) (-960) (-960) 0 (-859) 0) (f8 960 (-192) (-2880) (-3840) (-2880) (-960) 0 (-2907)) (f8 0 (-960) (-3840) (-4800) (-3840) (-960) (-960) (-539)) (f8 0 (-960) (-3840) (-4800) (-3840) (-1920) (-960) 0) (f8 (-960) 0 (-2880) (-3840) (-2880) (-960) 0 960) (f8 (-11803) 960 0 (-960) (-960) 0 960 1920) (f8 0 0 (-2907) 0 (-539) 960 1920 0)
private def m13 := f64 (f8 0 15273 15269 15273 15269 15264 15269 0) (f8 15291 15278 15273 15278 15273 15269 15273 0) (f8 15287 15282 15278 (-14085) 15287 15282 15287 15301) (f8 15291 0 15291 15287 (-24197) (-14025) 510 15296) (f8 15287 15291 15296 (-24261) 15287 (-14057) 15287 15291) (f8 15282 15287 (-6953) (-14089) 15301 15296 15301 15296) (f8 15287 15291 15305 15310 15305 15301 15296 15291) (f8 0 0 15319 15314 15310 15314 15301 0)
private def m14 := f64 (f8 0 (-15310) (-15314) (-17266) (-15314) (-15319) (-15314) 0) (f8 (-15291) (-15305) (-15310) (-15305) (-15310) (-15314) (-15310) 0) (f8 (-15296) (-15301) (-15296) (-44667) (-15305) (-15301) (-25554) (-15282)) (f8 (-15291) (-15296) (-15291) (-54811) (-15291) (-44608) (-15291) (-15287)) (f8 (-15296) (-15291) (-15278) (-15282) (-54848) (-44677) (-15287) (-15291)) (f8 (-15301) (-15296) (-15282) (-15287) (-15282) (-15287) (-15282) (-15287)) (f8 (-15296) (-15291) (-15278) (-30624) (-30592) (-15273) (-15287) (-15291)) (f8 0 0 (-15264) (-15269) (-15273) (-15269) (-15282) 0)
private def a0 := f8 91 (-5) 64 (-32) 0 69 (-27) 41
private def a1 := f8 (-637) (-733) (-664) (-760) (-692) (-660) (-756) (-687)
private def a2 := f8 724 596 568 440 413 285 258 130
private def a3 := f8 (-2789) (-2661) (-2277) (-1637) (-896) 0 1152 2304
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,8,a1⟩,⟨15,(-7),64,a2⟩,⟨7,9,32,a3⟩]
private def a4 := f8 922 832 922 0 896 986 1075 1318
private def a5 := f8 (-243) (-486) (-397) (-8102) (-8657) (-333) (-90) 0
private def a6 := f8 (-1040) (-949) (-949) (-885) (-885) (-821) (-821) (-757)
private def a7 := f8 (-64) (-64) 0 0 64 64 128 213
private def a8 := f8 277 277 341 341 405 405 469 555
private def a9 := f8 34581 34645 34645 29461 34709 34773 34859 34859
private def sx1 : List ChainStep := [⟨11,(-7),0,a4⟩,⟨35,0,11,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,16,a9⟩]
private def a10 := f8 7189 4501 7445 5077 5077 11317 7573 17653
private def a11 := f8 (-7189) (-6997) (-7701) (-6293) (-6485) (-6933) (-7125) (-7317)
private def a12 := f8 (-4672) (-4864) (-5312) (-5504) (-5696) (-9664) (-4992) (-4800)
private def a13 := f8 4800 4800 4800 4800 4800 4800 4800 4800
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 22475 22475 22475 22475 22475 22475 22475 22475
private def sx2 : List ChainStep := [⟨27,7,56,a10⟩,⟨13,0,0,a11⟩,⟨41,0,48,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,0,a17⟩]
private def a18 := f8 (-981) (-1621) (-2069) (-2624) (-2624) (-2432) (-1749) (-981)
private def a19 := f8 1536 768 0 (-9024) (-8896) 128 896 1088
private def a20 := f8 448 (-107) (-875) (-1643) (-1643) (-1003) (-235) 0
private def a21 := f8 1184 1184 1184 1184 1184 1184 1184 (-5691)
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,96,a20⟩,⟨6,7,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,48,a25⟩]
private def a26 := f8 12075 11307 10859 9749 10304 10859 11413 11968
private def a27 := f8 (-10628) (-10965) (-11541) (-12523) (-11968) (-11541) (-10859) (-10304)
private def a28 := f8 (-555) (-1003) (-1771) (-2155) (-2155) (-1771) (-1216) (-533)
private def a29 := f8 432 432 432 432 432 432 432 432
private def a30 := f8 0 0 0 0 0 0 0 0
private def a31 := f8 0 0 0 0 0 0 0 0
private def a32 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,0,0,a26⟩,⟨35,0,0,a27⟩,⟨53,0,48,a28⟩,⟨8,0,0,a29⟩,⟨26,0,0,a30⟩,⟨44,0,0,a31⟩,⟨62,0,0,a32⟩]
private def a33 := f8 (-1152) (-576) 0 896 320 (-128) (-704) (-1280)
private def a34 := f8 1152 576 0 (-448) (-1024) (-448) 448 1024
private def a35 := f8 128 128 128 128 128 128 128 128
private def a36 := f8 0 0 0 0 0 0 0 0
private def a37 := f8 0 0 0 0 0 0 0 0
private def a38 := f8 0 0 0 0 0 0 0 0
private def a39 := f8 48 48 48 48 48 48 48 48
private def sx5 : List ChainStep := [⟨26,0,0,a33⟩,⟨53,0,144,a34⟩,⟨8,0,0,a35⟩,⟨17,0,0,a36⟩,⟨35,0,0,a37⟩,⟨44,0,0,a38⟩,⟨62,0,48,a39⟩]
private def a40 := f8 12491 12491 934 11686 5606 10150 11558 12619
private def a41 := f8 (-12491) (-12491) (-13551) (-12491) (-12491) (-12491) (-12619) (-12491)
private def a42 := f8 1739 1611 1611 1611 1291 1611 1611 1739
private def sx6 : List ChainStep := [⟨19,(-12),0,a40⟩,⟨9,7,0,a41⟩,⟨49,0,32,a42⟩]
private def a43 := f8 0 0 (-320) 0 0 (-320) (-64) 0
private def a44 := f8 (-320) (-256) 0 (-320) (-320) 0 (-384) (-320)
private def a45 := f8 (-2880) 0 0 0 0 0 0 0
private def a46 := f8 320 320 320 320 320 320 320 320
private def a47 := f8 421 421 0 421 421 0 421 421
private def sx7 : List ChainStep := [⟨21,0,0,a43⟩,⟨43,0,80,a44⟩,⟨10,0,0,a45⟩,⟨32,0,0,a46⟩,⟨54,0,80,a47⟩]
private def a48 := f8 (-2304) (-1920) (-1920) (-1536) (-1536) (-1920) (-2048) (-2304)
private def a49 := f8 768 512 384 0 0 384 384 768
private def a50 := f8 1536 1536 1536 1536 1536 1536 1536 1536
private def a51 := f8 (-15189) (-14586) (-14586) (-14586) (-14586) (-14586) (-14586) (-14970)
private def sx8 : List ChainStep := [⟨25,0,0,a48⟩,⟨51,0,96,a49⟩,⟨12,0,0,a50⟩,⟨38,0,96,a51⟩]
private def a52 := f8 0 0 0 0 0 0 0 0
private def a53 := f8 0 0 0 0 0 0 0 0
private def a54 := f8 128 128 128 128 128 128 128 (-475)
private def sx9 : List ChainStep := [⟨16,0,0,a52⟩,⟨33,0,0,a53⟩,⟨50,0,128,a54⟩]
private def a55 := f8 (-1152) (-1152) (-1152) (-1152) (-1152) (-1152) (-1152) (-8027)
private def a56 := f8 (-731) 0 0 0 (-384) 0 0 0
private def a57 := f8 1296 1296 1296 1296 1296 1296 1296 1296
private def sx10 : List ChainStep := [⟨18,0,0,a55⟩,⟨37,0,0,a56⟩,⟨56,0,144,a57⟩]
private def b0 := f8 (-9) (-87) (-18) (-50) (-82) (-14) (-597) (-23)
private def b1 := f8 14 (-64) 5 (-27) (-59) 9 (-69) 0
private def b2 := f8 (-338) (-375) (-183) 9 201 165 357 549
private def b3 := f8 (-7505) (-8401) (-9041) (-9617) (-10001) (-10293) (-10449) (-10577)
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,30,b1⟩,⟨15,7,64,b2⟩,⟨7,(-5),32,b3⟩]
private def b4 := f8 (-333) (-154) (-333) (-422) (-422) (-333) (-602) 0
private def b5 := f8 538 269 90 0 0 90 269 422
private def b6 := f8 11 11 11 11 11 11 11 11
private def b7 := f8 0 0 0 0 0 0 0 0
private def b8 := f8 0 0 0 0 0 0 0 0
private def b9 := f8 0 0 0 0 0 0 0 0
private def sy1 : List ChainStep := [⟨11,(-7),0,b4⟩,⟨35,0,11,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,16,b9⟩]
private def b10 := f8 3392 704 0 (-2368) 384 0 0 (-256)
private def b11 := f8 (-384) (-192) 0 192 128 (-320) (-512) (-704)
private def b12 := f8 512 320 (-128) (-576) (-768) (-576) 0 192
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 192 192 192 192 192 192 192 192
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 48 48 48 (-336) (-336) 48 48 48
private def sy2 : List ChainStep := [⟨27,(-5),48,b10⟩,⟨13,0,0,b11⟩,⟨41,0,48,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,48,b17⟩]
private def b18 := f8 0 (-1003) (-1088) (-1643) (-1643) (-1451) (-1323) 0
private def b19 := f8 533 (-235) (-5568) (-1557) (-1557) (-917) (-149) 85
private def b20 := f8 555 0 (-981) (-3776) (-1536) (-853) (-85) 107
private def b21 := f8 (-5777) 1099 1099 1099 1099 1099 1099 (-3723)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 10389 10389 10389 10389 10389 10389 10389 10389
private def b24 := f8 (-10389) (-10389) (-10389) (-10389) (-10389) (-10389) (-10389) (-10389)
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,96,b20⟩,⟨6,(-5),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 1152 384 0 (-768) (-384) 0 (-1152) 1152
private def b27 := f8 384 (-384) (-768) (-9451) (-9451) (-4779) 0 384
private def b28 := f8 (-1152) (-1536) (-2304) (-2688) (-7488) (-2304) (-1920) (-1152)
private def b29 := f8 1200 1200 1200 1200 1200 1200 1200 1200
private def b30 := f8 0 0 0 0 0 0 0 0
private def b31 := f8 0 0 0 0 0 0 0 0
private def b32 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,0,0,b26⟩,⟨35,0,0,b27⟩,⟨53,0,48,b28⟩,⟨8,0,0,b29⟩,⟨26,0,0,b30⟩,⟨44,0,0,b31⟩,⟨62,0,0,b32⟩]
private def b33 := f8 (-1408) (-832) (-256) 576 0 (-576) (-1152) (-1728)
private def b34 := f8 (-576) (-1152) (-1728) (-2304) (-2880) (-2304) (-1472) (-896)
private def b35 := f8 2304 2304 2304 2304 2304 2304 2304 2304
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def b38 := f8 0 0 0 0 0 0 0 0
private def b39 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b33⟩,⟨53,0,144,b34⟩,⟨8,0,0,b35⟩,⟨17,0,0,b36⟩,⟨35,0,0,b37⟩,⟨44,0,0,b38⟩,⟨62,0,48,b39⟩]
private def b40 := f8 (-3227) (-384) 0 (-128) (-128) 0 (-128) (-3675)
private def b41 := f8 128 128 0 128 128 (-933) 0 128
private def b42 := f8 0 (-128) (-128) 0 (-128) (-128) 0 384
private def sy6 : List ChainStep := [⟨19,0,0,b40⟩,⟨9,7,0,b41⟩,⟨49,0,32,b42⟩]
private def b43 := f8 (-1280) (-1280) (-1600) (-1280) (-1280) (-1600) (-1280) (-1280)
private def b44 := f8 0 0 320 0 0 320 (-384) 0
private def b45 := f8 1280 1280 1280 1280 1280 1280 1280 320
private def b46 := f8 (-14362) (-14362) (-14362) (-14362) (-14362) (-14362) (-14362) (-14362)
private def b47 := f8 14442 14442 14021 14442 14442 14021 14442 14442
private def sy7 : List ChainStep := [⟨21,0,0,b43⟩,⟨43,0,80,b44⟩,⟨10,0,0,b45⟩,⟨32,0,0,b46⟩,⟨54,0,80,b47⟩]
private def b48 := f8 (-768) (-384) (-384) 0 0 (-384) (-704) (-768)
private def b49 := f8 768 704 384 0 0 384 384 768
private def b50 := f8 0 0 0 0 0 0 (-384) (-384)
private def b51 := f8 384 0 0 0 0 0 0 (-603)
private def sy8 : List ChainStep := [⟨25,0,0,b48⟩,⟨51,0,96,b49⟩,⟨12,0,0,b50⟩,⟨38,0,96,b51⟩]
private def b52 := f8 17306 17306 17306 17306 17306 17306 17306 17306
private def b53 := f8 (-19189) (-17306) (-17306) (-17306) (-17306) (-17306) (-17306) (-17306)
private def b54 := f8 (-475) 128 128 128 128 128 128 (-475)
private def sy9 : List ChainStep := [⟨16,0,0,b52⟩,⟨33,0,0,b53⟩,⟨50,0,128,b54⟩]
private def b55 := f8 (-6875) 0 0 0 0 0 0 0
private def b56 := f8 0 0 0 0 (-384) 0 0 0
private def b57 := f8 144 144 144 144 144 (-21) (-21) 144
private def sy10 : List ChainStep := [⟨18,0,0,b55⟩,⟨37,0,0,b56⟩,⟨56,0,144,b57⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a29 (xIdx s) + a35 (xIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 9 => a41 (xIdx s) + b41 (yIdx s)
  | 10 => a45 (xIdx s) + b45 (yIdx s)
  | 11 => m0 s + a4 (xIdx s) + b4 (yIdx s)
  | 12 => a50 (xIdx s) + b50 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a52 (xIdx s) + b52 (yIdx s)
  | 17 => a7 (xIdx s) + a26 (xIdx s) + a36 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b36 (yIdx s)
  | 18 => a55 (xIdx s) + b55 (yIdx s)
  | 19 => m4 s + a40 (xIdx s) + b40 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a43 (xIdx s) + b43 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a48 (xIdx s) + b48 (yIdx s)
  | 26 => a30 (xIdx s) + a33 (xIdx s) + b30 (yIdx s) + b33 (yIdx s)
  | 27 => a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => m13 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a46 (xIdx s) + b46 (yIdx s)
  | 33 => a53 (xIdx s) + b53 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 35 => m1 s + a5 (xIdx s) + a27 (xIdx s) + a37 (xIdx s) + b5 (yIdx s) + b27 (yIdx s) + b37 (yIdx s)
  | 37 => a56 (xIdx s) + b56 (yIdx s)
  | 38 => a51 (xIdx s) + b51 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a44 (xIdx s) + b44 (yIdx s)
  | 44 => m3 s + a31 (xIdx s) + a38 (xIdx s) + b31 (yIdx s) + b38 (yIdx s)
  | 45 => m6 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m8 s + a42 (xIdx s) + b42 (yIdx s)
  | 50 => a54 (xIdx s) + b54 (yIdx s)
  | 51 => a49 (xIdx s) + b49 (yIdx s)
  | 53 => a9 (xIdx s) + a28 (xIdx s) + a34 (xIdx s) + b9 (yIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 54 => a47 (xIdx s) + b47 (yIdx s)
  | 56 => a57 (xIdx s) + b57 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a32 (xIdx s) + a39 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b32 (yIdx s) + b39 (yIdx s)
  | 63 => m14 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 4373160 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 20 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -232 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 64 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s : Fin 64, okS s = true → okP 19 s = true → m4 s - 64 * ((X s + (-12)) ^ 2 + (Y s + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 176 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 160 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 224 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 240 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m13 s1 + m14 s2 - 1 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 5 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -3382 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 35076 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 22475 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -48 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 1739 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 341 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -14586 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -10765 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 10 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -48 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq55 : q 55 = 57) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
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
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 64, W i * R (q i)) ≤ 4373160 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 8 * W i * R (q i)) = 8 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 20 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -232 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_56, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_56, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) - 64 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide)) (hokP 19)
    have hsx : Sx q 20 = X (q 19) + (-12) := by rw [Sx_20, hq39, hq59, Xf_15, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + 0 := by rw [Sy_20, hq39, hq59, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m5 (q 22) + m6 (q 45) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m7 (q 24) + m8 (q 49) - 160 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m9 (q 28) + m10 (q 57) - 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m11 (q 30) + m12 (q 61) - 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m13 (q 31) + m14 (q 63) - 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 5 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) - (8 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -3382 := by
    convert chainVal_zero_le_dpList xq sx0 (-3382) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, hq55, Xf_56, Xf_15, Xf_7, Xf_57]; ring
  have hcx_1 : (a4 (xq 11) + a5 (xq 35) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (11 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2) ≤ 35076 := by
    convert chainVal_zero_le_dpList xq sx1 35076 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (56 * Sx q 28 ^ 2 + 48 * Sx q 14 ^ 2) ≤ 22475 := by
    convert chainVal_zero_le_dpList xq sx2 22475 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, hq55, Xf_57]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (96 * Sx q 21 ^ 2 + 48 * Sx q 7 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx3 (-48) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq55, Xf_57]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 35) + a28 (xq 53) + a29 (xq 8) + a30 (xq 26) + a31 (xq 44) + a32 (xq 62)) - (48 * Sx q 18 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18]; ring
  have hcx_5 : (a33 (xq 26) + a34 (xq 53) + a35 (xq 8) + a36 (xq 17) + a37 (xq 35) + a38 (xq 44) + a39 (xq 62)) - (144 * Sx q 27 ^ 2 + 48 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a40 (xq 19) + a41 (xq 9) + a42 (xq 49)) - (32 * Sx q 10 ^ 2) ≤ 1739 := by
    convert chainVal_zero_le_dpList xq sx6 1739 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq39, hq59, Xf_63, Xf_15, Xf_0]; ring
  have hcx_7 : (a43 (xq 21) + a44 (xq 43) + a45 (xq 10) + a46 (xq 32) + a47 (xq 54)) - (80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 341 := by
    convert chainVal_zero_le_dpList xq sx7 341 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a48 (xq 25) + a49 (xq 51) + a50 (xq 12) + a51 (xq 38)) - (96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2) ≤ -14586 := by
    convert chainVal_zero_le_dpList xq sx8 (-14586) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a52 (xq 16) + a53 (xq 33) + a54 (xq 50)) - (128 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a55 (xq 18) + a56 (xq 37) + a57 (xq 56)) - (144 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) - (30 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ -10765 := by
    convert chainVal_zero_le_dpList yq sy0 (-10765) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, hq55, Yf_56, Yf_15, Yf_7, Yf_57]; ring
  have hcy_1 : (b4 (yq 11) + b5 (yq 35) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (11 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy1 10 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (48 * Sy q 28 ^ 2 + 48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq55, Yf_57]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (96 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_57]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 35) + b28 (yq 53) + b29 (yq 8) + b30 (yq 26) + b31 (yq 44) + b32 (yq 62)) - (48 * Sy q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18]; ring
  have hcy_5 : (b33 (yq 26) + b34 (yq 53) + b35 (yq 8) + b36 (yq 17) + b37 (yq 35) + b38 (yq 44) + b39 (yq 62)) - (144 * Sy q 27 ^ 2 + 48 * Sy q 9 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList yq sy5 (-48) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b40 (yq 19) + b41 (yq 9) + b42 (yq 49)) - (32 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq39, hq59, Yf_63, Yf_15, Yf_0]; ring
  have hcy_7 : (b43 (yq 21) + b44 (yq 43) + b45 (yq 10) + b46 (yq 32) + b47 (yq 54)) - (80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b48 (yq 25) + b49 (yq 51) + b50 (yq 12) + b51 (yq 38)) - (96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b52 (yq 16) + b53 (yq 33) + b54 (yq 50)) - (128 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b55 (yq 18) + b56 (yq 37) + b57 (yq 56)) - (144 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 19)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (m13 (q 31) + m14 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) + (a4 (xq 11) + a5 (xq 35) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 35) + a28 (xq 53) + a29 (xq 8) + a30 (xq 26) + a31 (xq 44) + a32 (xq 62)) + (a33 (xq 26) + a34 (xq 53) + a35 (xq 8) + a36 (xq 17) + a37 (xq 35) + a38 (xq 44) + a39 (xq 62)) + (a40 (xq 19) + a41 (xq 9) + a42 (xq 49)) + (a43 (xq 21) + a44 (xq 43) + a45 (xq 10) + a46 (xq 32) + a47 (xq 54)) + (a48 (xq 25) + a49 (xq 51) + a50 (xq 12) + a51 (xq 38)) + (a52 (xq 16) + a53 (xq 33) + a54 (xq 50)) + (a55 (xq 18) + a56 (xq 37) + a57 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) + (b4 (yq 11) + b5 (yq 35) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 35) + b28 (yq 53) + b29 (yq 8) + b30 (yq 26) + b31 (yq 44) + b32 (yq 62)) + (b33 (yq 26) + b34 (yq 53) + b35 (yq 8) + b36 (yq 17) + b37 (yq 35) + b38 (yq 44) + b39 (yq 62)) + (b40 (yq 19) + b41 (yq 9) + b42 (yq 49)) + (b43 (yq 21) + b44 (yq 43) + b45 (yq 10) + b46 (yq 32) + b47 (yq 54)) + (b48 (yq 25) + b49 (yq 51) + b50 (yq 12) + b51 (yq 38)) + (b52 (yq 16) + b53 (yq 33) + b54 (yq 50)) + (b55 (yq 18) + b56 (yq 37) + b57 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a29 (xq 8) + a35 (xq 8) + b29 (yq 8) + b35 (yq 8)) + (a41 (xq 9) + b41 (yq 9)) + (a45 (xq 10) + b45 (yq 10)) + (m0 (q 11) + a4 (xq 11) + b4 (yq 11)) + (a50 (xq 12) + b50 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a52 (xq 16) + b52 (yq 16)) + (a7 (xq 17) + a26 (xq 17) + a36 (xq 17) + b7 (yq 17) + b26 (yq 17) + b36 (yq 17)) + (a55 (xq 18) + b55 (yq 18)) + (m4 (q 19) + a40 (xq 19) + b40 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a43 (xq 21) + b43 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a48 (xq 25) + b48 (yq 25)) + (a30 (xq 26) + a33 (xq 26) + b30 (yq 26) + b33 (yq 26)) + (a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (m13 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a46 (xq 32) + b46 (yq 32)) + (a53 (xq 33) + b53 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + (m1 (q 35) + a5 (xq 35) + a27 (xq 35) + a37 (xq 35) + b5 (yq 35) + b27 (yq 35) + b37 (yq 35)) + 0 + (a56 (xq 37) + b56 (yq 37)) + (a51 (xq 38) + b51 (yq 38)) + 0 + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a44 (xq 43) + b44 (yq 43)) + (m3 (q 44) + a31 (xq 44) + a38 (xq 44) + b31 (yq 44) + b38 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m8 (q 49) + a42 (xq 49) + b42 (yq 49)) + (a54 (xq 50) + b54 (yq 50)) + (a49 (xq 51) + b49 (yq 51)) + 0 + (a9 (xq 53) + a28 (xq 53) + a34 (xq 53) + b9 (yq 53) + b28 (yq 53) + b34 (yq 53)) + (a47 (xq 54) + b47 (yq 54)) + 0 + (a57 (xq 56) + b57 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a32 (xq 62) + a39 (xq 62) + b17 (yq 62) + b20 (yq 62) + b32 (yq 62) + b39 (yq 62)) + (m14 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (20 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 64 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 160 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 1 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 8 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 11 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2 + 56 * Sx q 28 ^ 2 + 48 * Sx q 14 ^ 2 + 96 * Sx q 21 ^ 2 + 48 * Sx q 7 ^ 2 + 48 * Sx q 18 ^ 2 + 144 * Sx q 27 ^ 2 + 48 * Sx q 9 ^ 2 + 32 * Sx q 10 ^ 2 + 80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2 + 128 * Sx q 17 ^ 2 + 144 * Sx q 19 ^ 2 + 30 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 11 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2 + 96 * Sy q 21 ^ 2 + 48 * Sy q 18 ^ 2 + 144 * Sy q 27 ^ 2 + 48 * Sy q 9 ^ 2 + 32 * Sy q 10 ^ 2 + 80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2 + 128 * Sy q 17 ^ 2 + 144 * Sy q 19 ^ 2) + 32 ≤ 8 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L0

namespace L1
private def U := f64 (f8 (-13932) (-12652) (-12252) (-10540) (-12012) 0 (-11447) 0) (f8 0 840 (-24509) 17104 (-12191) (-3771) (-1653) 69) (f8 (-10770) 0 (-20177) 0 23654 0 (-12171) 101136) (f8 (-7084) (-3383) (-10143) 1 (-10994) 108976 (-11339) 11004) (f8 0 (-9797) 0 0 (-13932) 0 (-7516) 75776) (f8 (-13932) 0 (-13932) 1003 1 (-9644) (-13932) 113680) (f8 0 2498 (-7964) 1 (-13932) 1 0 77552) (f8 (-6204) (-8421) (-13932) 138768 (-13932) (-7244) 0 6737)
private def V := f64 (f8 0 0 44670 38597 38597 44670 59069 0) (f8 59091 38597 28460 23852 23852 28460 38720 0) (f8 44773 28460 20076 16492 16492 20076 28460 44773) (f8 38597 23852 16492 14444 14444 16492 23852 38597) (f8 38597 23852 16492 14444 14444 16492 23852 38597) (f8 44773 28460 20076 16492 16492 20076 28460 44773) (f8 59230 38860 28460 23852 23852 28460 38821 59415) (f8 0 59447 44876 38700 38700 44876 59582 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 39 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 1 && s.val != 7 && s.val != 15 && s.val != 56 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 0 320 192 128 128 192 0) (f8 (-1043) 192 (-3692) 0 (-64) (-64) 0 0) (f8 192 (-3783) (-128) (-192) (-11783) (-192) (-128) 0) (f8 64 (-128) (-256) (-16391) (-16391) (-11783) (-192) (-64)) (f8 0 (-192) (-11808) (-16416) (-384) (-11808) (-5216) (-64)) (f8 0 (-192) (-8711) (-384) (-384) (-8711) (-192) 0) (f8 64 (-128) (-3719) (-320) (-5767) (-256) (-128) 0) (f8 0 0 (-128) (-608) (-192) (-128) (-882) 0)
private def m1 := f64 (f8 0 0 320 256 192 128 128 0) (f8 384 192 64 0 0 (-9225) (-64) 0) (f8 192 (-11656) (-128) (-192) (-192) (-17971) (-192) (-128)) (f8 64 (-128) (-256) (-320) (-26712) (-256) (-15046) (-4200)) (f8 0 (-192) (-320) (-384) (-22704) (-18512) (-256) (-192)) (f8 0 (-11693) (-18008) (-20664) (-384) (-320) (-192) (-128)) (f8 0 (-192) (-320) (-384) (-384) (-320) (-192) 0) (f8 0 (-128) (-256) (-320) (-320) (-256) (-128) 0)
private def m2 := f64 (f8 0 0 243 371 371 243 222 0) (f8 128 256 269 371 (-2855) 256 133 0) (f8 141 (-1511) (-5031) (-7399) 256 128 256 128) (f8 269 397 (-7399) (-11303) 128 0 128 256) (f8 256 384 512 384 0 (-7399) 0 256) (f8 128 256 128 256 128 0 0 32) (f8 125 (-3) 0 128 281 (-1511) 32 (-96)) (f8 0 (-131) (-71) 153 153 (-71) 153 0)
private def m3 := f64 (f8 0 0 (-25) (-153) (-153) (-25) 131 0) (f8 96 (-32) (-153) (-281) (-153) 0 (-128) 0) (f8 (-128) 0 (-11911) (-15623) (-256) (-384) (-256) (-128)) (f8 (-256) (-128) 128 (-20871) (-20871) (-512) (-384) (-256)) (f8 (-256) (-128) 0 (-20871) (-256) (-384) (-397) (-269)) (f8 (-128) (-256) (-128) (-15635) (-243) (-141) (-269) (-141)) (f8 (-5) (-1523) (-5715) (-243) (-371) (-269) (-256) (-128)) (f8 0 (-222) (-243) (-371) (-371) (-243) (-357) 0)
private def m4 := f64 (f8 0 0 11840 11584 11584 11840 12352 0) (f8 10816 10048 9536 9280 9280 9536 10048 0) (f8 8768 8000 7488 7232 7232 7488 8000 8768) (f8 6976 6208 5696 5440 5440 5696 6208 6976) (f8 5440 4672 4160 3904 3904 4160 4672 5440) (f8 4160 3392 2880 2624 2624 2880 3392 4160) (f8 3136 2368 1856 1600 1600 1856 2368 3136) (f8 0 1600 1088 832 832 1088 1600 0)
private def m5 := f64 (f8 0 0 (-7443) (-480) (-704) (-7443) (-14929) 0) (f8 (-14951) (-128) (-1600) (-352) (-352) (-1600) 128 0) (f8 (-128) (-1600) (-128) 0 0 128 (-224) 128) (f8 (-4825) (-352) 0 (-1408) 352 0 (-352) 0) (f8 (-480) (-352) 0 352 0 0 (-352) (-352)) (f8 (-832) (-480) (-128) 0 0 0 (-1600) (-1408)) (f8 (-15090) (-128) (-1600) (-448) (-448) (-1600) (-1408) (-1760)) (f8 0 (-15307) (-7648) (-4928) (-4928) (-7648) (-1056) 0)
private def m6 := f64 (f8 0 0 1152 800 800 832 (-7985) 0) (f8 1760 (-953) 352 352 352 480 (-1076) 0) (f8 (-2649) 352 0 0 0 128 480 832) (f8 352 352 (-1248) 0 (-352) 0 352 480) (f8 (-953) 352 0 (-3680) 0 0 352 480) (f8 (-128) 224 (-352) 0 (-1248) (-352) 480 (-2649)) (f8 (-8146) (-1216) 224 352 352 224 128 (-8331)) (f8 0 0 (-2752) 704 480 832 0 0)
private def m7 := f64 (f8 0 0 (-960) (-640) (-640) (-960) (-6993) 0) (f8 (-640) (-960) (-640) (-640) (-960) (-640) (-960) 0) (f8 (-832) (-512) (-832) (-3328) (-640) (-960) (-704) (-1024)) (f8 (-512) (-832) (-512) (-6144) (-320) (-3328) (-384) (-704)) (f8 (-832) (-512) (-3328) 0 (-6144) (-3328) (-384) (-704)) (f8 (-1024) (-704) (-640) (-320) (-3328) (-2048) (-704) (-2425)) (f8 (-704) (-1024) (-704) (-960) (-960) (-704) (-1024) (-7339)) (f8 0 (-704) (-2528) (-704) (-1024) (-1024) (-7506) 0)
private def m8 := f64 (f8 0 0 1024 1024 704 1024 704 0) (f8 1344 1024 704 960 640 704 1024 0) (f8 1024 704 1024 (-10567) 320 640 704 1024) (f8 704 384 (-10506) (-15114) 0 (-10506) 512 832) (f8 704 384 640 (-15015) 320 (-10407) 832 512) (f8 1024 704 960 (-10567) (-10503) 832 512 832) (f8 1280 960 640 960 (-4039) 640 832 640) (f8 0 1280 960 640 544 960 1280 0)
private def m9 := f64 (f8 0 0 (-8) (-32) (-57) (-81) (-89) 0) (f8 16 24 0 (-24) (-49) (-73) (-81) 0) (f8 8 0 (-8) (-32) (-40) (-49) (-73) (-81)) (f8 (-16) (-8) (-16) (-24) (-12076) (-40) (-49) (-57)) (f8 (-24) (-16) (-24) (-12084) (-24) (-32) (-40) (-32)) (f8 (-32) (-40) (-49) (-40) (-32) (-24) (-32) (-24)) (f8 (-57) (-65) (-57) (-49) (-40) (-32) (-8) (-16)) (f8 0 (-73) (-65) (-57) (-32) (-24) (-16) 0)
private def m10 := f64 (f8 0 0 24 32 40 65 73 0) (f8 16 8 16 40 49 57 49 0) (f8 24 16 24 32 (-20125) 32 24 32) (f8 32 40 32 (-23124) 32 (-16339) 16 24) (f8 40 49 40 32 (-23074) 16 8 0) (f8 65 57 49 40 16 (-8) (-16) (-8)) (f8 89 65 57 32 8 (-16) (-24) (-16)) (f8 0 89 65 40 16 (-8) (-16) 0)
private def m11 := f64 (f8 0 0 (-5836) (-3603) (-3603) (-441) (-12554) 0) (f8 (-12576) (-3603) (-633) (-377) (-377) (-889) (-3725) 0) (f8 (-377) (-825) (-377) 71 7 (-441) (-1145) (-5939)) (f8 (-3603) (-377) 71 71 (-2489) 0 (-377) (-377)) (f8 (-3603) (-377) 71 (-2489) (-2489) 71 (-377) (-825)) (f8 (-5939) (-825) (-377) 71 71 (-441) (-633) (-5939)) (f8 (-12715) (-377) (-825) (-377) (-377) (-825) (-1081) (-12900)) (f8 0 (-12932) (-377) (-825) (-3705) (-6041) (-13067) 0)
private def m12 := f64 (f8 0 0 1273 825 825 (-985) (-5656) 0) (f8 1529 224 825 377 377 825 377 0) (f8 1081 633 377 (-71) (-71) (-711) 825 1273) (f8 825 377 (-71) 0 377 (-71) 377 224) (f8 224 377 0 (-4807) (-71) (-71) 377 224) (f8 (-1088) 633 441 (-7) (-71) 377 825 0) (f8 (-5816) 1337 825 377 377 633 0 0) (f8 0 0 0 121 121 0 0 0)
private def m13 := f64 (f8 0 0 384 (-2457) (-2457) (-4563) (-11025) 0) (f8 (-11047) (-2457) (-256) 384 384 (-96) (-2580) 0) (f8 480 0 288 (-192) (-192) 192 (-96) (-576)) (f8 153 384 (-192) (-672) (-192) (-192) 384 (-96)) (f8 (-96) 384 288 (-192) (-2112) 384 384 (-96)) (f8 384 (-96) 384 0 480 192 (-96) (-4665)) (f8 (-11186) (-576) (-96) 384 384 (-96) 153 633) (f8 0 (-11403) 384 (-2560) (-2560) (-576) (-96) 0)
private def m14 := f64 (f8 0 0 576 96 96 (-384) 96 0) (f8 (-5671) (-153) 96 (-384) (-384) 96 576 0) (f8 (-153) 96 (-1600) (-480) 0 (-384) 96 (-384)) (f8 96 (-384) (-384) (-5952) 0 (-288) (-384) 96) (f8 96 (-384) 96 192 672 96 (-384) (-153)) (f8 576 0 (-192) 96 (-3008) (-288) 0 (-480)) (f8 1056 576 96 (-384) (-384) 96 0 0) (f8 0 0 (-1440) 96 (-256) (-384) 0 0)
private def m15 := f64 (f8 0 0 (-241) (-206) (-241) (-276) (-241) 0) (f8 (-67) (-171) (-206) (-241) (-206) (-241) (-276) 0) (f8 (-35) (-136) (-171) (-14782) (-171) (-206) (-241) (-276)) (f8 0 (-35) (-136) (-171) (-136) (-171) (-206) (-241)) (f8 (-35) 0 (-35) (-70) (-19891) (-14971) (-241) (-276)) (f8 0 (-35) (-70) (-14747) (-70) (-11281) (-206) (-241)) (f8 35 0 (-35) 0 (-7533) (-70) (-174) (-209)) (f8 0 (-35) 0 35 0 (-35) (-139) 0)
private def m16 := f64 (f8 0 0 35 0 (-35) 0 35 0) (f8 209 104 70 35 0 35 0 0) (f8 241 139 104 70 (-14424) 70 35 0) (f8 276 241 139 104 (-19388) (-14468) (-7395) 35) (f8 241 206 (-14328) 136 104 (-14362) 35 0) (f8 276 (-4818) (-10970) 171 206 (-11005) 70 35) (f8 310 276 241 (-7340) 241 206 102 67) (f8 0 241 276 241 206 241 136 0)
private def a0 := f8 85 (-70) (-120) (-276) (-49) (-155) (-310) (-361)
private def a1 := f8 361 206 155 0 (-106) 120 (-35) (-85)
private def a2 := f8 871 679 487 192 0 (-192) (-487) (-679)
private def a3 := f8 (-4549) (-5125) (-5573) (-6316) (-6316) (-6508) (-6572) (-6636)
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,34,a1⟩,⟨15,(-7),32,a2⟩,⟨7,(-5),16,a3⟩]
private def a4 := f8 (-13150) (-13376) (-13413) (-13477) (-13452) (-13413) (-13349) (-13196)
private def a5 := f8 20460 20234 20197 20133 20158 20222 20375 20414
private def a6 := f8 (-7005) (-6980) (-6980) (-6955) (-6955) (-6929) (-6929) (-6904)
private def a7 := f8 0 0 25 25 51 51 76 101
private def a8 := f8 (-83) (-83) (-57) (-57) (-32) (-32) (-7) 25
private def a9 := f8 29355 29380 29380 26698 26820 28333 29463 29463
private def sx1 : List ChainStep := [⟨11,(-7),0,a4⟩,⟨35,0,8,a5⟩,⟨5,7,0,a6⟩,⟨17,0,0,a7⟩,⟨41,0,0,a8⟩,⟨53,0,8,a9⟩]
private def a10 := f8 417 (-1315) 4224 2592 (-1262) 480 0 (-96)
private def a11 := f8 0 96 192 288 281 (-199) (-103) (-199)
private def a12 := f8 295 199 (-89) (-185) (-4481) (-96) 0 96
private def a13 := f8 0 0 0 0 0 0 0 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 11580 11580 11580 11580 11580 11580 11580 11580
private def a16 := f8 (-11580) (-11580) (-11580) (-11580) (-11580) (-11580) (-11580) (-15100)
private def a17 := f8 24 24 24 24 24 24 24 24
private def sx2 : List ChainStep := [⟨27,(-7),48,a10⟩,⟨13,0,0,a11⟩,⟨41,0,24,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,24,a17⟩]
private def a18 := f8 103 (-179) (-561) (-942) (-942) (-788) (-704) 0
private def a19 := f8 487 (-23) (-407) (-5059) (-788) (-2645) 0 154
private def a20 := f8 9148 8767 8257 7489 7873 8257 8641 8815
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 (-96) 0 0 0 0 0 0 0
private def a23 := f8 (-8312) (-8312) (-12614) (-12166) (-8312) (-8312) (-8312) (-8312)
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a18⟩,⟨41,0,0,a19⟩,⟨62,0,48,a20⟩,⟨6,(-7),0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,0,a25⟩]
private def a26 := f8 834 450 192 (-251) 0 205 409 660
private def a27 := f8 424 (-104) (-217) (-660) (-409) (-205) 0 251
private def a28 := f8 (-8591) (-8849) (-9233) (-9425) (-9425) (-9221) (-8970) (-8765)
private def a29 := f8 (-13) 0 0 (-13) (-13) 0 0 0
private def a30 := f8 0 13 0 0 0 13 13 13
private def a31 := f8 8327 8339 8327 8327 8327 8339 8339 8339
private def a32 := f8 0 0 0 0 0 0 0 13
private def sx4 : List ChainStep := [⟨17,0,0,a26⟩,⟨35,0,0,a27⟩,⟨53,0,24,a28⟩,⟨8,0,0,a29⟩,⟨26,0,0,a30⟩,⟨44,0,0,a31⟩,⟨62,0,19,a32⟩]
private def a33 := f8 (-484) (-242) 0 242 144 (-136) (-416) (-696)
private def a34 := f8 454 174 (-106) (-386) (-484) (-242) 0 242
private def a35 := f8 204 242 242 204 204 242 242 204
private def a36 := f8 38 38 38 0 0 0 0 (-95)
private def a37 := f8 38 0 0 0 (-4284) 0 0 0
private def a38 := f8 (-38) (-38) (-76) (-76) (-76) (-76) (-76) (-76)
private def a39 := f8 38 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a33⟩,⟨53,0,69,a34⟩,⟨8,0,0,a35⟩,⟨17,0,0,a36⟩,⟨35,0,0,a37⟩,⟨44,0,0,a38⟩,⟨62,0,4,a39⟩]
private def a40 := f8 (-4299) 5918 493 5819 5918 5879 5819 5940
private def a41 := f8 (-5799) (-5837) (-5898) (-5777) (-5837) (-6452) (-6061) (-5940)
private def a42 := f8 64 (-39) (-103) (-163) (-263) (-103) (-615) (-77)
private def sx6 : List ChainStep := [⟨19,(-12),0,a40⟩,⟨9,7,0,a41⟩,⟨49,0,16,a42⟩]
private def a43 := f8 (-57) 0 (-160) 0 0 (-224) (-384) (-263)
private def a44 := f8 103 224 0 (-160) (-160) 0 (-160) (-103)
private def a45 := f8 (-3769) 160 160 160 160 160 160 (-320)
private def a46 := f8 0 0 0 0 0 0 0 0
private def a47 := f8 0 0 (-231) 0 0 (-231) 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a43⟩,⟨43,0,40,a44⟩,⟨10,0,0,a45⟩,⟨32,0,0,a46⟩,⟨54,0,40,a47⟩]
private def a48 := f8 13 205 13 205 205 13 0 (-192)
private def a49 := f8 205 13 0 (-192) (-192) 0 (-192) 0
private def a50 := f8 (-13) (-13) (-13) (-13) (-13) (-13) (-13) (-13)
private def a51 := f8 0 0 0 (-192) 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a48⟩,⟨51,0,48,a49⟩,⟨12,0,0,a50⟩,⟨38,0,48,a51⟩]
private def a52 := f8 (-39) (-39) (-39) (-39) (-39) (-39) (-231) (-231)
private def a53 := f8 (-921) 0 0 0 0 0 0 0
private def a54 := f8 103 103 103 103 103 103 103 0
private def sx9 : List ChainStep := [⟨16,0,0,a52⟩,⟨33,0,0,a53⟩,⟨50,0,64,a54⟩]
private def a55 := f8 0 0 0 0 0 0 0 0
private def a56 := f8 0 0 0 0 0 0 0 (-448)
private def a57 := f8 72 72 72 72 72 72 72 (-31)
private def sx10 : List ChainStep := [⟨18,0,0,a55⟩,⟨37,0,0,a56⟩,⟨56,0,72,a57⟩]
private def b0 := f8 (-3653) (-3750) (-3550) (-3633) (-3715) (-3515) (-3612) (-3412)
private def b1 := f8 62 (-35) 165 83 0 200 103 303
private def b2 := f8 (-106) (-42) 278 470 790 278 907 0
private def b3 := f8 960 512 192 0 (-64) (-128) (-192) (-281)
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,29,b1⟩,⟨15,7,32,b2⟩,⟨7,(-5),16,b3⟩]
private def b4 := f8 384 192 64 0 0 64 (-448) 256
private def b5 := f8 128 (-64) (-192) (-256) (-256) (-192) (-64) 0
private def b6 := f8 8 8 8 8 8 8 8 8
private def b7 := f8 5226 5226 5226 5226 5226 5226 5226 5226
private def b8 := f8 0 0 0 0 0 0 0 0
private def b9 := f8 (-5226) (-5226) (-5226) (-5258) (-5226) (-5226) (-5226) (-5226)
private def sy1 : List ChainStep := [⟨11,(-7),0,b4⟩,⟨35,0,8,b5⟩,⟨5,7,0,b6⟩,⟨17,0,0,b7⟩,⟨41,0,0,b8⟩,⟨53,0,8,b9⟩]
private def b10 := f8 1639 4249 2617 1369 (-1269) 25 (-71) 0
private def b11 := f8 (-217) (-121) (-25) 71 71 (-435) (-147) (-243)
private def b12 := f8 (-1223) (-1319) (-1440) (-5882) (-5882) (-1440) (-1344) (-1248)
private def b13 := f8 1536 1536 1536 1536 1536 1536 1536 (-1609)
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 24 24 24 24 24 24 24 24
private def sy2 : List ChainStep := [⟨27,(-5),48,b10⟩,⟨13,0,0,b11⟩,⟨41,0,24,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,24,b17⟩]
private def b18 := f8 (-22109) (-22610) (-22770) (-23154) (-23154) (-22955) (-22571) (-22109)
private def b19 := f8 22551 22109 19393 21307 21307 21691 22088 22352
private def b20 := f8 2519 2101 1440 0 0 1440 2121 2320
private def b21 := f8 (-1669) (-1669) (-1669) (-1669) (-1669) (-1669) (-1669) (-1669)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 16977 16977 16977 16977 16977 16977 16977 16977
private def b24 := f8 (-16977) (-16977) (-16977) (-16977) (-16977) (-16977) (-16977) (-16977)
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b18⟩,⟨41,0,0,b19⟩,⟨62,0,48,b20⟩,⟨6,(-5),0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩]
private def b26 := f8 322 (-711) (-192) (-721) (-456) (-192) 0 322
private def b27 := f8 187 0 (-2453) (-4789) (-4789) (-2453) (-135) 130
private def b28 := f8 (-259) (-643) (-835) (-1022) (-1022) (-1934) (-509) (-322)
private def b29 := f8 (-9134) (-9134) (-9134) (-9134) (-9134) (-9134) (-9134) (-9134)
private def b30 := f8 9671 9671 9671 9671 9671 9671 9671 9671
private def b31 := f8 0 0 0 0 0 0 0 0
private def b32 := f8 24 24 24 24 24 24 24 24
private def sy4 : List ChainStep := [⟨17,0,0,b26⟩,⟨35,0,0,b27⟩,⟨53,0,24,b28⟩,⟨8,0,0,b29⟩,⟨26,0,0,b30⟩,⟨44,0,0,b31⟩,⟨62,0,24,b32⟩]
private def b33 := f8 (-1445) (-1120) (-840) (-560) (-665) (-945) (-1138) (-1417)
private def b34 := f8 858 578 385 105 0 280 560 840
private def b35 := f8 560 560 560 560 560 560 560 560
private def b36 := f8 0 0 0 (-271) 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def b38 := f8 0 0 0 0 0 0 0 0
private def b39 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b33⟩,⟨53,0,69,b34⟩,⟨8,0,0,b35⟩,⟨17,0,0,b36⟩,⟨35,0,0,b37⟩,⟨44,0,0,b38⟩,⟨62,0,0,b39⟩]
private def b40 := f8 (-1880) (-683) 64 0 0 64 (-818) (-2066)
private def b41 := f8 0 0 (-391) 0 0 (-64) 0 0
private def b42 := f8 64 0 0 0 (-64) 0 64 256
private def sy6 : List ChainStep := [⟨19,0,0,b40⟩,⟨9,7,0,b41⟩,⟨49,0,16,b42⟩]
private def b43 := f8 (-5397) (-5237) (-5397) (-5237) (-5237) (-5397) (-5237) (-5397)
private def b44 := f8 160 0 160 0 0 160 (-64) 160
private def b45 := f8 8552 12481 12481 12481 12481 12481 12481 12481
private def b46 := f8 (-7244) (-7244) (-7244) (-7244) (-7244) (-7244) (-7244) (-7244)
private def b47 := f8 (-6197) (-6197) (-6428) (-6197) (-6197) (-6428) (-6197) (-6197)
private def sy7 : List ChainStep := [⟨21,0,0,b43⟩,⟨43,0,40,b44⟩,⟨10,0,0,b45⟩,⟨32,0,0,b46⟩,⟨54,0,40,b47⟩]
private def b48 := f8 (-1819) (-1627) (-1716) (-1524) (-1524) (-1716) (-1837) (-1819)
private def b49 := f8 1627 1645 1524 1332 1332 1524 1371 1627
private def b50 := f8 192 192 192 192 192 192 192 192
private def b51 := f8 0 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b48⟩,⟨51,0,48,b49⟩,⟨12,0,0,b50⟩,⟨38,0,48,b51⟩]
private def b52 := f8 (-5388) (-1395) (-1203) (-1203) (-1203) (-1203) (-1203) (-1203)
private def b53 := f8 0 921 921 921 921 921 921 921
private def b54 := f8 345 345 345 64 64 345 345 64
private def sy9 : List ChainStep := [⟨16,0,0,b52⟩,⟨33,0,0,b53⟩,⟨50,0,64,b54⟩]
private def b55 := f8 8597 8597 8597 8597 8597 8597 8597 5180
private def b56 := f8 (-8060) (-8060) (-8060) (-8252) (-8252) (-8060) (-8060) (-8597)
private def b57 := f8 (-465) (-465) (-465) (-465) (-465) (-568) (-568) (-465)
private def sy10 : List ChainStep := [⟨18,0,0,b55⟩,⟨37,0,0,b56⟩,⟨56,0,72,b57⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a29 (xIdx s) + a35 (xIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 9 => a41 (xIdx s) + b41 (yIdx s)
  | 10 => a45 (xIdx s) + b45 (yIdx s)
  | 11 => m0 s + a4 (xIdx s) + b4 (yIdx s)
  | 12 => a50 (xIdx s) + b50 (yIdx s)
  | 13 => a11 (xIdx s) + a22 (xIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a52 (xIdx s) + b52 (yIdx s)
  | 17 => a7 (xIdx s) + a26 (xIdx s) + a36 (xIdx s) + b7 (yIdx s) + b26 (yIdx s) + b36 (yIdx s)
  | 18 => a55 (xIdx s) + b55 (yIdx s)
  | 19 => m4 s + a40 (xIdx s) + b40 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a43 (xIdx s) + b43 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a48 (xIdx s) + b48 (yIdx s)
  | 26 => m9 s + a30 (xIdx s) + a33 (xIdx s) + b30 (yIdx s) + b33 (yIdx s)
  | 27 => a10 (xIdx s) + a23 (xIdx s) + b10 (yIdx s) + b23 (yIdx s)
  | 28 => m11 s
  | 30 => m13 s
  | 31 => m15 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a46 (xIdx s) + b46 (yIdx s)
  | 33 => a53 (xIdx s) + b53 (yIdx s)
  | 34 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 35 => m1 s + a5 (xIdx s) + a27 (xIdx s) + a37 (xIdx s) + b5 (yIdx s) + b27 (yIdx s) + b37 (yIdx s)
  | 37 => a56 (xIdx s) + b56 (yIdx s)
  | 38 => a51 (xIdx s) + b51 (yIdx s)
  | 41 => a8 (xIdx s) + a12 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 43 => a44 (xIdx s) + b44 (yIdx s)
  | 44 => m3 s + a31 (xIdx s) + a38 (xIdx s) + b31 (yIdx s) + b38 (yIdx s)
  | 45 => m6 s
  | 48 => a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 49 => m8 s + a42 (xIdx s) + b42 (yIdx s)
  | 50 => a54 (xIdx s) + b54 (yIdx s)
  | 51 => a49 (xIdx s) + b49 (yIdx s)
  | 53 => m10 s + a9 (xIdx s) + a28 (xIdx s) + a34 (xIdx s) + b9 (yIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 54 => a47 (xIdx s) + b47 (yIdx s)
  | 56 => a57 (xIdx s) + b57 (yIdx s)
  | 57 => m12 s
  | 61 => m14 s
  | 62 => a17 (xIdx s) + a20 (xIdx s) + a32 (xIdx s) + a39 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b32 (yIdx s) + b39 (yIdx s)
  | 63 => m16 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2189977 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -400 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s : Fin 64, okS s = true → okP 19 s = true → m4 s - 32 * ((X s + (-12)) ^ 2 + (Y s + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_27_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 26 s1 = true → okP 53 s2 = true → m9 s1 + m10 s2 - 2 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 1 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m11 s1 + m12 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m13 s1 + m14 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m15 s1 + m16 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 14 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -7237 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 29381 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ -17 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -40 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -3644 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 64 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -6237 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -1 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq55 : q 55 = 1) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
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
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2189977 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 8 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -400 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_56, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_56, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) - 32 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide)) (hokP 19)
    have hsx : Sx q 20 = X (q 19) + (-12) := by rw [Sx_20, hq39, hq59, Xf_15, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + 0 := by rw [Sy_20, hq39, hq59, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m5 (q 22) + m6 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m7 (q 24) + m8 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m9 (q 26) + m10 (q 53) - 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ 1 := by
    have hb := b2_27_ok (q 26) (q 53) (fun e => (by decide : (26 : Fin 64) ≠ 53) (q.injective e)) (hokS 26 (by decide)) (hokS 53 (by decide)) (hokP 26) (hokP 53)
    have hsx : Sx q 27 = X (q 26) + X (q 53) + 0 := by rw [Sx_27]; try ring
    have hsy : Sy q 27 = Y (q 26) + Y (q 53) + 0 := by rw [Sy_27]; try ring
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
  have h2d_32 : m15 (q 31) + m16 (q 63) - 8 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 14 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) - (34 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -7237 := by
    convert chainVal_zero_le_dpList xq sx0 (-7237) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, hq55, Xf_56, Xf_15, Xf_7, Xf_1]; ring
  have hcx_1 : (a4 (xq 11) + a5 (xq 35) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) - (8 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2) ≤ 29381 := by
    convert chainVal_zero_le_dpList xq sx1 29381 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq55, Xf_1]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq55, Xf_1]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 35) + a28 (xq 53) + a29 (xq 8) + a30 (xq 26) + a31 (xq 44) + a32 (xq 62)) - (24 * Sx q 18 ^ 2 + 19 * Sx q 9 ^ 2) ≤ -17 := by
    convert chainVal_zero_le_dpList xq sx4 (-17) dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a33 (xq 26) + a34 (xq 53) + a35 (xq 8) + a36 (xq 17) + a37 (xq 35) + a38 (xq 44) + a39 (xq 62)) - (69 * Sx q 27 ^ 2 + 4 * Sx q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx5 2 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a40 (xq 19) + a41 (xq 9) + a42 (xq 49)) - (16 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq39, hq59, Xf_63, Xf_15, Xf_0]; ring
  have hcx_7 : (a43 (xq 21) + a44 (xq 43) + a45 (xq 10) + a46 (xq 32) + a47 (xq 54)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -40 := by
    convert chainVal_zero_le_dpList xq sx7 (-40) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a48 (xq 25) + a49 (xq 51) + a50 (xq 12) + a51 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a52 (xq 16) + a53 (xq 33) + a54 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a55 (xq 18) + a56 (xq 37) + a57 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) - (29 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -3644 := by
    convert chainVal_zero_le_dpList yq sy0 (-3644) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, hq55, Yf_56, Yf_15, Yf_7, Yf_1]; ring
  have hcy_1 : (b4 (yq 11) + b5 (yq 35) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) - (8 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 24 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq55, Yf_1]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) - (48 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq55, Yf_1]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 35) + b28 (yq 53) + b29 (yq 8) + b30 (yq 26) + b31 (yq 44) + b32 (yq 62)) - (24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b33 (yq 26) + b34 (yq 53) + b35 (yq 8) + b36 (yq 17) + b37 (yq 35) + b38 (yq 44) + b39 (yq 62)) - (69 * Sy q 27 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27]; ring
  have hcy_6 : (b40 (yq 19) + b41 (yq 9) + b42 (yq 49)) - (16 * Sy q 10 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList yq sy6 64 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq39, hq59, Yf_63, Yf_15, Yf_0]; ring
  have hcy_7 : (b43 (yq 21) + b44 (yq 43) + b45 (yq 10) + b46 (yq 32) + b47 (yq 54)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -6237 := by
    convert chainVal_zero_le_dpList yq sy7 (-6237) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b48 (yq 25) + b49 (yq 51) + b50 (yq 12) + b51 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b52 (yq 16) + b53 (yq 33) + b54 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList yq sy9 (-1) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b55 (yq 18) + b56 (yq 37) + b57 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 19)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 26) + m10 (q 53)) + (m11 (q 28) + m12 (q 57)) + (m13 (q 30) + m14 (q 61)) + (m15 (q 31) + m16 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7)) + (a4 (xq 11) + a5 (xq 35) + a6 (xq 5) + a7 (xq 17) + a8 (xq 41) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 13) + a12 (xq 41) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 41) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 17) + a27 (xq 35) + a28 (xq 53) + a29 (xq 8) + a30 (xq 26) + a31 (xq 44) + a32 (xq 62)) + (a33 (xq 26) + a34 (xq 53) + a35 (xq 8) + a36 (xq 17) + a37 (xq 35) + a38 (xq 44) + a39 (xq 62)) + (a40 (xq 19) + a41 (xq 9) + a42 (xq 49)) + (a43 (xq 21) + a44 (xq 43) + a45 (xq 10) + a46 (xq 32) + a47 (xq 54)) + (a48 (xq 25) + a49 (xq 51) + a50 (xq 12) + a51 (xq 38)) + (a52 (xq 16) + a53 (xq 33) + a54 (xq 50)) + (a55 (xq 18) + a56 (xq 37) + a57 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7)) + (b4 (yq 11) + b5 (yq 35) + b6 (yq 5) + b7 (yq 17) + b8 (yq 41) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 13) + b12 (yq 41) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 41) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 17) + b27 (yq 35) + b28 (yq 53) + b29 (yq 8) + b30 (yq 26) + b31 (yq 44) + b32 (yq 62)) + (b33 (yq 26) + b34 (yq 53) + b35 (yq 8) + b36 (yq 17) + b37 (yq 35) + b38 (yq 44) + b39 (yq 62)) + (b40 (yq 19) + b41 (yq 9) + b42 (yq 49)) + (b43 (yq 21) + b44 (yq 43) + b45 (yq 10) + b46 (yq 32) + b47 (yq 54)) + (b48 (yq 25) + b49 (yq 51) + b50 (yq 12) + b51 (yq 38)) + (b52 (yq 16) + b53 (yq 33) + b54 (yq 50)) + (b55 (yq 18) + b56 (yq 37) + b57 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a13 (xq 6) + a21 (xq 6) + b13 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a29 (xq 8) + a35 (xq 8) + b29 (yq 8) + b35 (yq 8)) + (a41 (xq 9) + b41 (yq 9)) + (a45 (xq 10) + b45 (yq 10)) + (m0 (q 11) + a4 (xq 11) + b4 (yq 11)) + (a50 (xq 12) + b50 (yq 12)) + (a11 (xq 13) + a22 (xq 13) + b11 (yq 13) + b22 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a52 (xq 16) + b52 (yq 16)) + (a7 (xq 17) + a26 (xq 17) + a36 (xq 17) + b7 (yq 17) + b26 (yq 17) + b36 (yq 17)) + (a55 (xq 18) + b55 (yq 18)) + (m4 (q 19) + a40 (xq 19) + b40 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a43 (xq 21) + b43 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a48 (xq 25) + b48 (yq 25)) + (m9 (q 26) + a30 (xq 26) + a33 (xq 26) + b30 (yq 26) + b33 (yq 26)) + (a10 (xq 27) + a23 (xq 27) + b10 (yq 27) + b23 (yq 27)) + (m11 (q 28)) + 0 + (m13 (q 30)) + (m15 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a46 (xq 32) + b46 (yq 32)) + (a53 (xq 33) + b53 (yq 33)) + (a15 (xq 34) + a24 (xq 34) + b15 (yq 34) + b24 (yq 34)) + (m1 (q 35) + a5 (xq 35) + a27 (xq 35) + a37 (xq 35) + b5 (yq 35) + b27 (yq 35) + b37 (yq 35)) + 0 + (a56 (xq 37) + b56 (yq 37)) + (a51 (xq 38) + b51 (yq 38)) + 0 + 0 + (a8 (xq 41) + a12 (xq 41) + a19 (xq 41) + b8 (yq 41) + b12 (yq 41) + b19 (yq 41)) + 0 + (a44 (xq 43) + b44 (yq 43)) + (m3 (q 44) + a31 (xq 44) + a38 (xq 44) + b31 (yq 44) + b38 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a16 (xq 48) + a25 (xq 48) + b16 (yq 48) + b25 (yq 48)) + (m8 (q 49) + a42 (xq 49) + b42 (yq 49)) + (a54 (xq 50) + b54 (yq 50)) + (a49 (xq 51) + b49 (yq 51)) + 0 + (m10 (q 53) + a9 (xq 53) + a28 (xq 53) + a34 (xq 53) + b9 (yq 53) + b28 (yq 53) + b34 (yq 53)) + (a47 (xq 54) + b47 (yq 54)) + 0 + (a57 (xq 56) + b57 (yq 56)) + (m12 (q 57)) + 0 + 0 + 0 + (m14 (q 61)) + (a17 (xq 62) + a20 (xq 62) + a32 (xq 62) + a39 (xq 62) + b17 (yq 62) + b20 (yq 62) + b32 (yq 62) + b39 (yq 62)) + (m16 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 32 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 8 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 34 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2 + 48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 18 ^ 2 + 19 * Sx q 9 ^ 2 + 69 * Sx q 27 ^ 2 + 4 * Sx q 9 ^ 2 + 16 * Sx q 10 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 29 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 24 * Sy q 7 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2 + 69 * Sy q 27 ^ 2 + 16 * Sy q 10 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 16 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_27, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L1

namespace L2
private def U := f64 (f8 (-71429) (-66309) (-64709) (-57861) (-63749) (-42816) (-60078) 0) (f8 (-23177) (-35690) 0 0 (-63749) (-30401) (-21986) (-7435)) (f8 0 1 (-62021) 0 (-12308) (-36651) (-64388) 404544) (f8 (-48030) (-34923) 1 19841 (-62980) 435904 (-57604) 1) (f8 (-45374) (-112342) (-36523) 0 (-71429) (-47838) (-45662) 303104) (f8 (-71429) 94553 (-71429) (-74864) 43862 (-54276) (-71429) 454720) (f8 (-62021) (-2307) 0 (-10731) (-71429) 18475 (-40651) 1) (f8 (-42667) (-46084) (-71429) 555072 (-71429) (-48132) 1 26429)
private def V := f64 (f8 0 252333 194795 170091 170091 194787 252478 0) (f8 252081 170152 129438 111109 111109 129438 170538 0) (f8 194820 129438 96005 81669 81669 96005 129438 194820) (f8 170091 111109 81669 73477 73477 81669 111109 170091) (f8 170091 111109 81669 73477 73477 81669 111109 170091) (f8 194795 129438 96005 81669 81669 96005 129438 194795) (f8 252412 170731 129438 111109 111109 129438 170870 253398) (f8 0 252912 194828 170099 170091 194820 253057 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 39 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 56 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 55 && s.val == 1) && !(i.val == 55 && s.val == 57)
private def m0 := f64 (f8 0 4028 2517 1510 1007 1007 1510 0) (f8 4028 2517 1007 0 (-21872) (-503) 0 0) (f8 2517 1007 0 (-1007) (-46277) (-1510) (-1007) 0) (f8 1510 0 (-1007) (-66331) (-64829) (-2014) (-1510) (-503)) (f8 1007 (-503) (-47856) (-2014) (-2014) (-2014) (-1510) (-503)) (f8 1007 (-503) (-35397) (-2014) (-2014) (-1510) (-1007) 0) (f8 1510 0 (-1007) (-1510) (-1510) (-1007) 0 (-1007)) (f8 0 1007 0 (-503) (-503) 0 (-1510) 0)
private def m1 := f64 (f8 0 2014 5035 3524 2517 2014 2014 0) (f8 6042 (-18034) (-36411) 2014 1007 503 503 0) (f8 4531 (-45749) (-71406) 1007 0 (-503) (-503) 0) (f8 3524 (-44485) 1007 (-91176) (-503) (-1007) (-1007) (-503)) (f8 2517 1007 0 (-503) (-91184) (-1007) (-1007) (-503)) (f8 2014 (-37607) (-63264) (-74161) (-74169) (-71858) (-37462) 0) (f8 2014 (-19290) (-37088) (-1007) (-1007) (-503) 503 1007) (f8 0 1007 0 (-503) (-503) 0 1007 0)
private def m2 := f64 (f8 0 123 253 765 774 248 (-264) 0) (f8 123 635 765 1277 1286 760 248 0) (f8 183 695 695 765 695 183 695 183) (f8 695 695 183 695 183 (-29922) 183 695) (f8 695 183 (-329) 183 (-329) 183 512 1024) (f8 183 (-329) (-329) 183 183 512 0 (-84)) (f8 567 55 183 695 1207 428 (-84) (-596)) (f8 0 (-457) 55 687 695 (-32) (-544) 0)
private def m3 := f64 (f8 0 544 (-183) (-695) (-687) (-175) 457 0) (f8 596 84 (-695) (-1207) (-33278) (-183) (-55) 0) (f8 (-512) 0 (-47358) (-695) (-183) 329 329 (-183)) (f8 (-1024) (-512) (-183) 329 (-183) 329 (-183) (-695)) (f8 (-695) (-33335) 329 (-183) (-695) (-183) (-33278) (-695)) (f8 (-183) (-22481) (-47358) (-62206) (-765) (-47358) (-22424) (-183)) (f8 264 (-248) (-22424) (-33278) (-1277) (-765) (-5487) (-123)) (f8 0 264 (-262) (-774) (-765) (-253) (-123) 0)
private def m4 := f64 (f8 0 58612 56564 55540 55540 56564 58612 0) (f8 52468 49396 47348 46324 46324 47348 49396 0) (f8 44276 41204 39156 38132 38132 39156 41204 44276) (f8 37108 34036 31988 30964 30964 31988 34036 37108) (f8 30964 27892 25844 24820 24820 25844 27892 30964) (f8 25844 22772 20724 19700 19700 20724 22772 25844) (f8 21748 18676 16628 15604 15604 16628 18676 21748) (f8 0 15604 13556 12532 12532 13556 15604 0)
private def m5 := f64 (f8 0 (-60072) (-30182) 0 (-3200) (-4608) (-60217) 0) (f8 (-59820) (-5222) (-998) (-1408) (-1792) (-3200) (-4608) 0) (f8 (-30207) (-3814) 410 0 0 (-512) (-1920) (-30207)) (f8 (-2816) (-1408) 0 (-5632) (-5632) 0 (-1408) (-1408)) (f8 (-19302) (-1408) 0 (-5632) 0 0 (-1408) (-19302)) (f8 410 (-998) (-512) 0 0 (-512) (-2816) (-30182)) (f8 1818 (-19942) (-6298) (-1408) (-1792) (-1920) (-20081) (-61137)) (f8 0 (-60651) (-30216) 0 (-1408) (-30207) (-60797) 0)
private def m6 := f64 (f8 0 (-32296) 2816 1408 0 1408 (-32441) 0) (f8 (-32044) 3328 1920 1408 1408 1920 (-4262) 0) (f8 4224 1920 512 0 0 512 998 (-10623)) (f8 2816 1408 (-4992) (-14720) 1408 (-4992) 1408 998) (f8 1408 1408 0 (-14720) 1408 (-4992) 1408 (-3814)) (f8 (-10598) 1920 512 0 (-4992) (-410) 998 4224) (f8 (-32375) (-4454) 1920 1408 1408 998 (-4593) 6630) (f8 0 6016 4608 (-3823) 0 (-10623) 3814 0)
private def m7 := f64 (f8 0 (-24335) (-5709) 0 1280 0 (-24480) 0) (f8 (-1280) (-521) 1280 1280 2560 1280 (-908) 0) (f8 0 1280 2560 5120 2714 1434 1280 0) (f8 2109 3389 2560 1280 0 154 1434 154) (f8 1280 2560 1280 0 (-1280) 0 154 1280) (f8 0 1280 2560 1280 0 0 1280 0) (f8 1280 0 1280 2560 1280 1280 1956 1280) (f8 0 1280 0 1280 1280 0 0 0)
private def m8 := f64 (f8 0 (-676) 0 (-1280) (-1280) 0 (-2084) 0) (f8 (-1280) (-1956) (-1280) (-1280) (-2560) (-1280) 0 0) (f8 0 (-1280) 0 0 (-1280) (-34065) (-1280) 0) (f8 (-1280) (-154) (-46345) 1280 0 (-46353) (-2560) (-1280)) (f8 (-154) (-1434) (-154) (-2560) (-3840) (-2560) (-3389) (-2109)) (f8 0 (-1280) (-1434) (-3840) (-5120) (-3840) (-2109) (-829)) (f8 1280 0 (-1280) (-2560) (-22298) (-2560) 0 1280) (f8 0 1280 0 (-1280) 0 0 1280 0)
private def m9 := f64 (f8 0 0 (-29) (-38) (-48) (-76) (-105) 0) (f8 0 10 (-19) (-48) (-57) (-86) (-114) 0) (f8 (-10) (-19) (-29) (-38) (-48) (-76) (-105) (-114)) (f8 (-19) (-29) (-38) (-48) (-51445) (-48) (-76) (-86)) (f8 (-29) (-38) (-48) (-38) (-50423) (-38) (-29) (-38)) (f8 (-57) (-67) (-57) (-48) (-33921) (-29) 0 10) (f8 (-86) (-95) (-86) (-57) (-29) 0 29 19) (f8 0 (-105) (-95) (-67) (-38) (-10) 19 0)
private def m10 := f64 (f8 0 (-19) (-10) 19 48 76 105 0) (f8 (-19) (-29) (-19) 10 (-46244) 67 76 0) (f8 (-10) (-19) (-10) 19 48 57 48 38) (f8 0 10 19 48 38 48 38 29) (f8 29 38 48 57 48 38 29 19) (f8 76 67 57 48 38 10 0 10) (f8 124 95 67 57 29 0 (-10) 0) (f8 0 86 57 48 38 10 0 0)
private def m11 := f64 (f8 0 0 94 0 94 0 94 0) (f8 189 94 0 94 189 94 0 0) (f8 94 0 94 (-66055) 94 0 (-94) (-189)) (f8 189 94 189 94 0 (-94) 0 (-94)) (f8 94 0 94 0 94 0 94 0) (f8 189 94 189 94 189 (-49187) 0 (-94)) (f8 283 189 283 189 283 189 94 0) (f8 0 94 189 94 189 94 189 0)
private def m12 := f64 (f8 0 0 (-94) (-189) (-94) (-189) (-94) 0) (f8 0 (-94) (-189) (-283) (-189) (-283) (-189) 0) (f8 94 0 (-94) (-189) (-94) (-189) (-94) (-189)) (f8 0 (-23838) 0 (-94) 0 (-94) 0 (-94)) (f8 94 (-23932) 94 0 (-94) (-70828) (-94) (-189)) (f8 189 94 0 (-70750) 0 (-94) 0 (-94)) (f8 94 0 (-35188) (-41682) (-41596) 0 (-94) (-189)) (f8 0 0 0 (-94) 0 (-94) 0 0)
private def m13 := f64 (f8 0 (-47272) (-2970) 2406 614 (-1178) (-2970) 0) (f8 (-47020) (-11171) (-1178) 1792 1792 614 (-1792) 0) (f8 (-1280) 512 2304 512 614 2406 0 (-1792)) (f8 512 1792 1792 0 (-6656) 3584 1792 (-11110)) (f8 1792 1792 3584 2304 (-6656) 3584 1792 0) (f8 0 0 1536 512 512 1792 0 1792) (f8 (-47351) (-11750) 0 1792 1792 0 1792 0) (f8 0 3584 1792 0 0 1792 0 0)
private def m14 := f64 (f8 0 0 (-1792) 0 0 (-1792) (-26425) 0) (f8 (-26028) (-2467) 0 (-1792) (-1792) 0 (-2854) 0) (f8 (-1792) 0 (-1792) (-512) (-512) (-1792) 0 0) (f8 0 (-1792) (-11264) (-1792) (-22528) (-3584) (-1792) (-1792)) (f8 0 (-1792) (-3584) (-1792) (-512) (-1792) (-1792) (-512)) (f8 1792 (-614) (-2406) (-614) (-512) (-2304) (-512) 1280) (f8 3584 (-3046) (-614) (-1792) (-1792) (-512) 1280 (-27345)) (f8 0 2970 1178 (-614) (-2406) (-7679) 4762 0)
private def m15 := f64 (f8 0 (-47912) (-22118) (-13286) (-3840) (-5760) (-48057) 0) (f8 (-7680) (-13347) (-4378) (-1920) (-1920) (-3840) (-13734) 0) (f8 (-22143) (-3840) (-1920) (-1920) (-3840) (-1920) (-3840) (-22143)) (f8 (-2842) (-1920) (-1920) 0 (-1920) 0 (-1920) (-13286)) (f8 (-13286) (-1920) 0 1920 0 0 (-1920) (-3840)) (f8 (-22118) (-3840) (-1920) (-4224) (-1920) (-1920) (-3840) (-5760)) (f8 (-3840) (-2394) (-3840) (-1920) (-1920) (-3840) (-2781) (-3840)) (f8 0 (-474) (-22152) (-3840) (-13286) (-1920) (-861) 0)
private def m16 := f64 (f8 0 861 (-1894) 3840 3840 2394 (-19641) 0) (f8 (-19244) 2781 3840 1920 1920 3840 2394 0) (f8 5760 3840 1920 1920 0 1920 3840 5760) (f8 3840 1920 0 0 (-20352) (-8576) 1920 3840) (f8 3840 1920 (-8576) 1920 0 1920 1920 2842) (f8 (-1894) 3840 1920 3840 1920 1920 3840 4762) (f8 7680 5760 3840 1920 1920 3840 2063 7680) (f8 0 7680 (-1928) 3840 3840 5760 8218 0)
private def m17 := f64 (f8 0 (-327) (-382) (-327) (-273) (-327) (-273) 0) (f8 (-109) (-273) (-327) (-382) (-30761) (-273) (-218) 0) (f8 (-164) (-218) (-273) (-327) (-273) (-218) (-55) 109) (f8 (-218) (-164) (-109) (-164) (-218) (-57824) 0 55) (f8 (-273) (-218) (-164) (-109) (-55) 0 (-55) 0) (f8 (-327) (-273) (-109) (-55) 0 55 0 (-55)) (f8 (-273) (-218) (-55) 109 55 109 (-55) (-109)) (f8 0 (-55) 109 55 109 164 0 0)
private def m18 := f64 (f8 0 (-109) (-164) (-109) (-55) (-109) (-55) 0) (f8 109 (-55) (-109) (-55) (-109) (-55) 0 0) (f8 55 0 (-55) 0 (-55) 0 164 327) (f8 0 55 0 (-74977) 109 164 218 273) (f8 (-55) 0 (-59962) 109 164 (-59916) 164 218) (f8 (-109) (-55) 109 273 (-58607) (-44519) 218 164) (f8 (-55) 0 164 (-26782) 382 327 164 109) (f8 0 164 327 273 327 382 218 0)
private def a0 := f8 1417 1089 1060 0 (-328) 1249 922 893
private def a1 := f8 496 168 139 (-189) 1388 328 0 (-29)
private def a2 := f8 2452 1172 (-108) (-1388) (-2668) (-3948) (-5228) (-5917)
private def a3 := f8 4096 4352 4599 4846 4669 4413 4236 4096
private def a4 := f8 3766 3626 3370 3193 (-13234) (-4391) 3510 3766
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,238,a1⟩,⟨15,(-7),128,a2⟩,⟨7,2,0,a3⟩,⟨55,0,64,a4⟩]
private def a5 := f8 (-119) (-25) 60 (-77) 0 85 170 264
private def a6 := f8 (-289) (-204) (-127) (-16854) (-179) (-8269) 0 85
private def a7 := f8 (-339) (-262) (-186) (-314) (-237) (-161) (-84) (-7)
private def a8 := f8 (-561) (-485) (-408) (-536) (-459) (-383) (-306) (-230)
private def a9 := f8 841 918 790 866 943 1020 1096 1173
private def a10 := f8 (-586) (-750) (-5639) (-561) (-9702) (-408) (-331) (-459)
private def sx1 : List ChainStep := [⟨11,(-7),0,a5⟩,⟨35,0,1,a6⟩,⟨5,7,0,a7⟩,⟨17,0,0,a8⟩,⟨41,0,0,a9⟩,⟨53,0,32,a10⟩]
private def a11 := f8 331 105 0 (-105) (-211) (-99) (-204) (-342)
private def a12 := f8 342 204 (-8460) (-7) 105 0 (-105) (-331)
private def a13 := f8 (-1279) (-831) (-447) 0 0 (-779) (-1163) (-1547)
private def a14 := f8 1163 779 0 (-384) (-384) 0 447 831
private def a15 := f8 384 384 384 384 384 384 384 384
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a11⟩,⟨55,0,168,a12⟩,⟨13,0,0,a13⟩,⟨41,0,96,a14⟩,⟨6,0,0,a15⟩,⟨20,0,0,a16⟩,⟨34,0,0,a17⟩,⟨48,0,0,a18⟩,⟨62,0,0,a19⟩]
private def a20 := f8 4267 1867 554 (-982) (-982) 0 1536 4267
private def a21 := f8 (-3626) (-5162) (-7918) (-9454) (-9454) (-7918) (-5187) (-4205)
private def a22 := f8 5829 3072 1221 0 0 1536 3097 5249
private def a23 := f8 (-449) (-449) (-449) (-449) (-449) (-449) (-449) (-449)
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 (-768) (-768) (-768) (-768) (-768) (-768) (-768) (-768)
private def a27 := f8 0 0 0 0 0 0 0 0
private def a28 := f8 0 0 0 (-17178) (-768) (-768) 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a20⟩,⟨41,0,0,a21⟩,⟨62,0,192,a22⟩,⟨6,0,0,a23⟩,⟨13,0,0,a24⟩,⟨27,0,0,a25⟩,⟨34,0,0,a26⟩,⟨48,0,0,a27⟩,⟨55,0,96,a28⟩]
private def a29 := f8 3840 2304 1536 768 0 1536 2653 3894
private def a30 := f8 (-672) (-2208) (-2976) (-3744) (-20419) (-2976) (-1735) (-618)
private def a31 := f8 (-54) (-822) (-2358) (-3126) (-3894) (-2358) (-1241) 0
private def a32 := f8 0 0 0 0 0 0 0 0
private def a33 := f8 (-20050) (-20050) (-20050) (-20050) (-20050) (-20050) (-20050) (-20050)
private def a34 := f8 20050 20050 20050 20050 20050 20050 20050 20050
private def a35 := f8 96 96 96 96 96 96 96 96
private def sx4 : List ChainStep := [⟨17,0,0,a29⟩,⟨35,0,0,a30⟩,⟨53,0,96,a31⟩,⟨8,0,0,a32⟩,⟨26,0,0,a33⟩,⟨44,0,0,a34⟩,⟨62,0,96,a35⟩]
private def a36 := f8 (-1226) 474 1617 3187 2165 1022 0 (-1142)
private def a37 := f8 4329 3187 2165 (-9919) 0 1142 2712 3855
private def a38 := f8 (-29566) (-27160) (-27160) (-27160) (-27160) (-27160) (-27160) (-29018)
private def a39 := f8 23974 23974 23974 23974 23974 23974 23974 23555
private def a40 := f8 0 0 0 0 0 0 0 0
private def a41 := f8 0 0 0 0 0 0 0 0
private def a42 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a36⟩,⟨53,0,285,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,0,a42⟩]
private def a43 := f8 (-69) (-512) (-21806) (-239) (-256) (-3349) (-512) 0
private def a44 := f8 8 (-53) (-495) 17 17 (-239) (-256) 0
private def a45 := f8 17 0 (-256) (-256) 0 (-187) (-248) (-17)
private def sx6 : List ChainStep := [⟨19,(-12),0,a43⟩,⟨9,7,0,a44⟩,⟨49,0,64,a45⟩]
private def a46 := f8 (-632) 0 (-640) 0 0 (-640) 0 (-640)
private def a47 := f8 0 (-640) 0 (-640) (-640) 0 (-640) (-8)
private def a48 := f8 0 0 0 0 0 0 0 0
private def a49 := f8 800 800 800 800 800 800 800 800
private def a50 := f8 0 (-61) (-819) 0 0 0 (-640) 0
private def sx7 : List ChainStep := [⟨21,0,0,a46⟩,⟨43,0,160,a47⟩,⟨10,0,0,a48⟩,⟨32,0,0,a49⟩,⟨54,0,160,a50⟩]
private def a51 := f8 (-760) 8 0 768 768 0 0 (-768)
private def a52 := f8 1536 768 768 0 0 768 760 1528
private def a53 := f8 (-768) (-768) (-768) (-768) (-768) (-768) (-768) (-768)
private def a54 := f8 (-1229) 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a51⟩,⟨51,0,192,a52⟩,⟨12,0,0,a53⟩,⟨38,0,192,a54⟩]
private def a55 := f8 0 0 0 0 0 0 0 0
private def a56 := f8 (-7065) (-3277) (-3277) (-3277) (-3277) (-3277) (-3277) (-3277)
private def a57 := f8 0 1229 1229 1229 1229 1229 1229 0
private def sx9 : List ChainStep := [⟨16,0,0,a55⟩,⟨33,0,0,a56⟩,⟨50,0,256,a57⟩]
private def a58 := f8 (-13670) 0 0 0 0 0 0 (-13670)
private def a59 := f8 (-1382) 0 0 0 0 0 0 (-1382)
private def a60 := f8 288 288 288 288 288 288 288 288
private def sx10 : List ChainStep := [⟨18,0,0,a58⟩,⟨37,0,0,a59⟩,⟨56,0,288,a60⟩]
private def b0 := f8 12155 11793 12042 12290 11747 11996 11634 11882
private def b1 := f8 (-13570) (-13931) (-13683) (-17571) (-13978) (-13729) (-14091) (-13842)
private def b2 := f8 (-5236) (-4468) (-3300) (-2133) (-965) 919 1687 2855
private def b3 := f8 (-46760) (-46504) (-46248) (-45819) (-46187) (-46634) (-46811) (-46760)
private def b4 := f8 53479 35183 44450 37113 37317 52659 53427 53595
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,229,b1⟩,⟨15,7,128,b2⟩,⟨7,0,0,b3⟩,⟨55,0,64,b4⟩]
private def b5 := f8 (-391) (-289) (-212) (-349) (-1851) (-187) (-94) 0
private def b6 := f8 (-25) 77 136 0 77 162 255 349
private def b7 := f8 (-560) (-484) (-407) (-535) (-458) (-382) (-305) (-237)
private def b8 := f8 (-331) (-255) (-383) (-306) (-230) (-153) (-77) 0
private def b9 := f8 (-24833) (-24757) (-24885) (-24808) (-24731) (-24655) (-24578) (-24502)
private def b10 := f8 25088 25165 25037 24909 24831 24959 25343 25419
private def sy1 : List ChainStep := [⟨11,(-7),0,b5⟩,⟨35,0,1,b6⟩,⟨5,7,0,b7⟩,⟨17,0,0,b8⟩,⟨41,0,0,b9⟩,⟨53,0,32,b10⟩]
private def b11 := f8 105 (-184) (-290) 1347 (-29) (-318) (-424) (-713)
private def b12 := f8 819 529 424 (-952) (-1242) (-7683) 290 0
private def b13 := f8 (-103) 281 665 1049 1058 279 (-105) (-489)
private def b14 := f8 0 (-384) (-1163) (-1547) (-1539) (-1155) (-771) (-387)
private def b15 := f8 (-2108) 384 384 384 384 384 384 (-2296)
private def b16 := f8 0 0 (-876) 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 21212 21212 21212 21212 21212 21212 21212 21212
private def sy2 : List ChainStep := [⟨27,0,0,b11⟩,⟨55,0,168,b12⟩,⟨13,0,0,b13⟩,⟨41,0,96,b14⟩,⟨6,0,0,b15⟩,⟨20,0,0,b16⟩,⟨34,0,0,b17⟩,⟨48,0,0,b18⟩,⟨62,0,96,b19⟩]
private def b20 := f8 0 (-1925) (-3989) (-5249) (-5249) (-4608) (-3297) 0
private def b21 := f8 3713 1925 (-1359) (-2620) (-18572) (-1084) 1988 2630
private def b22 := f8 5073 2064 0 (-1536) (-6248) (-513) 2001 3989
private def b23 := f8 (-12500) (-2261) (-2261) (-2261) (-2261) (-2261) (-2261) (-13252)
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 0 0 0 0 0 0 0 0
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b20⟩,⟨41,0,0,b21⟩,⟨62,0,192,b22⟩,⟨6,0,0,b23⟩,⟨13,0,0,b24⟩,⟨27,0,0,b25⟩,⟨34,0,0,b26⟩,⟨48,0,0,b27⟩,⟨55,0,0,b28⟩]
private def b29 := f8 (-17274) (-21181) (-19311) (-22562) (-22630) (-19532) (-18764) (-17568)
private def b30 := f8 20108 19311 9247 68 0 17828 19025 19793
private def b31 := f8 45 (-1216) (-2161) (-11490) (-3003) (-2235) (-1446) (-418)
private def b32 := f8 337 337 293 116 116 293 293 116
private def b33 := f8 (-177) (-177) (-221) (-398) (-398) (-398) (-221) (-398)
private def b34 := f8 221 45 0 0 0 0 0 (-45)
private def b35 := f8 221 221 (-534) (-534) 0 0 177 0
private def sy4 : List ChainStep := [⟨17,0,0,b29⟩,⟨35,0,0,b30⟩,⟨53,0,96,b31⟩,⟨8,0,0,b32⟩,⟨26,0,0,b33⟩,⟨44,0,0,b34⟩,⟨62,0,94,b35⟩]
private def b36 := f8 (-4327) (-3210) (-2092) 0 1118 (-2285) (-3427) (-4570)
private def b37 := f8 3452 2310 (-3920) (-2235) (-1118) (-3712) 2092 3210
private def b38 := f8 1118 1118 1118 1093 1093 1118 1118 1093
private def b39 := f8 (-12) (-37) (-50) (-50) (-50) (-50) (-50) (-50)
private def b40 := f8 46906 46906 46882 46869 46869 46869 46869 46869
private def b41 := f8 (-46857) (-46882) (-46894) (-46894) (-46894) (-46894) (-46894) (-46894)
private def b42 := f8 37 37 12 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b36⟩,⟨53,0,285,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,1,b42⟩]
private def b43 := f8 (-8432) (-1280) (-512) (-768) (-760) (-504) (-760) (-9417)
private def b44 := f8 (-17) (-8) (-264) (-8) 0 (-256) (-395) 768
private def b45 := f8 768 512 520 529 273 529 (-1830) 1553
private def sy6 : List ChainStep := [⟨19,0,0,b43⟩,⟨9,7,0,b44⟩,⟨49,0,64,b45⟩]
private def b46 := f8 (-640) (-701) (-648) (-8) 0 (-640) (-579) (-640)
private def b47 := f8 63813 63752 63813 63173 63181 63821 63874 63813
private def b48 := f8 (-63173) (-63173) (-63173) (-63173) (-63173) (-63173) (-63173) (-67973)
private def b49 := f8 0 0 0 0 0 0 0 0
private def b50 := f8 160 160 160 160 160 (-19) 160 160
private def sy7 : List ChainStep := [⟨21,0,0,b46⟩,⟨43,0,160,b47⟩,⟨10,0,0,b48⟩,⟨32,0,0,b49⟩,⟨54,0,160,b50⟩]
private def b51 := f8 (-1536) (-768) (-776) (-8) 0 (-768) (-768) (-1536)
private def b52 := f8 768 0 0 (-768) (-760) 8 0 768
private def b53 := f8 768 768 768 768 768 768 768 768
private def b54 := f8 (-1229) 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b51⟩,⟨51,0,192,b52⟩,⟨12,0,0,b53⟩,⟨38,0,192,b54⟩]
private def b55 := f8 (-64517) (-64517) (-63749) (-63749) (-63749) (-63749) (-64517) (-65285)
private def b56 := f8 63749 64517 64517 64517 64517 64517 64517 63749
private def b57 := f8 (-48119) (-46891) (-46891) (-46891) (-46891) (-46891) (-46891) (-48119)
private def sy9 : List ChainStep := [⟨16,0,0,b55⟩,⟨33,0,0,b56⟩,⟨50,0,256,b57⟩]
private def b58 := f8 (-13670) 0 0 0 0 0 0 (-13670)
private def b59 := f8 (-2253) 0 0 0 (-870) 0 0 0
private def b60 := f8 288 288 288 288 288 288 (-19) 288
private def sy10 : List ChainStep := [⟨18,0,0,b58⟩,⟨37,0,0,b59⟩,⟨56,0,288,b60⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a32 (xIdx s) + a38 (xIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 9 => a44 (xIdx s) + b44 (yIdx s)
  | 10 => a48 (xIdx s) + b48 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a53 (xIdx s) + b53 (yIdx s)
  | 13 => a13 (xIdx s) + a24 (xIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a55 (xIdx s) + b55 (yIdx s)
  | 17 => a8 (xIdx s) + a29 (xIdx s) + a39 (xIdx s) + b8 (yIdx s) + b29 (yIdx s) + b39 (yIdx s)
  | 18 => a58 (xIdx s) + b58 (yIdx s)
  | 19 => m4 s + a43 (xIdx s) + b43 (yIdx s)
  | 20 => a16 (xIdx s) + a20 (xIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 21 => a46 (xIdx s) + b46 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a51 (xIdx s) + b51 (yIdx s)
  | 26 => m9 s + a33 (xIdx s) + a36 (xIdx s) + b33 (yIdx s) + b36 (yIdx s)
  | 27 => m11 s + a11 (xIdx s) + a25 (xIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 28 => m13 s
  | 30 => m15 s
  | 31 => m17 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a49 (xIdx s) + b49 (yIdx s)
  | 33 => a56 (xIdx s) + b56 (yIdx s)
  | 34 => a17 (xIdx s) + a26 (xIdx s) + b17 (yIdx s) + b26 (yIdx s)
  | 35 => m1 s + a6 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b6 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 37 => a59 (xIdx s) + b59 (yIdx s)
  | 38 => a54 (xIdx s) + b54 (yIdx s)
  | 41 => a9 (xIdx s) + a14 (xIdx s) + a21 (xIdx s) + b9 (yIdx s) + b14 (yIdx s) + b21 (yIdx s)
  | 43 => a47 (xIdx s) + b47 (yIdx s)
  | 44 => m3 s + a34 (xIdx s) + a41 (xIdx s) + b34 (yIdx s) + b41 (yIdx s)
  | 45 => m6 s
  | 48 => a18 (xIdx s) + a27 (xIdx s) + b18 (yIdx s) + b27 (yIdx s)
  | 49 => m8 s + a45 (xIdx s) + b45 (yIdx s)
  | 50 => a57 (xIdx s) + b57 (yIdx s)
  | 51 => a52 (xIdx s) + b52 (yIdx s)
  | 53 => m10 s + a10 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b10 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 54 => a50 (xIdx s) + b50 (yIdx s)
  | 55 => m12 s + a4 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 56 => a60 (xIdx s) + b60 (yIdx s)
  | 57 => m14 s
  | 61 => m16 s
  | 62 => a19 (xIdx s) + a22 (xIdx s) + a35 (xIdx s) + a42 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 63 => m18 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 8824554 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 62 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -1041 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 128 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s : Fin 64, okS s = true → okP 19 s = true → m4 s - 128 * ((X s + (-12)) ^ 2 + (Y s + 0) ^ 2) ≤ 9204 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 352 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 320 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_27_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 26 s1 = true → okP 53 s2 = true → m9 s1 + m10 s2 - 2 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 15 := by decide +kernel
private lemma b2_28_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 27 s1 = true → okP 55 s2 = true → m11 s1 + m12 s2 - 23 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 5 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m13 s1 + m14 s2 - 448 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m15 s1 + m16 s2 - 480 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m17 s1 + m18 s2 - 13 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 20 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 3511 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 12 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -863 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -239 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ -2304 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 5 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 11 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 21123 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ -137 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 13 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -46379 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq39 : q 39 = 15) (hq47 : q 47 = 7) (hq59 : q 59 = 0) (hne_55_1 : q 55 ≠ 1) (hne_55_57 : q 55 ≠ 57) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 55 then Or.inr (fun e => hne_55_1 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 55 then Or.inr (fun e => hne_55_57 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 64, W i * R (q i)) ≤ 8824554 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 16 * W i * R (q i)) = 16 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 62 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -1041 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_56, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_56, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) - 128 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 9204 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide)) (hokP 19)
    have hsx : Sx q 20 = X (q 19) + (-12) := by rw [Sx_20, hq39, hq59, Xf_15, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + 0 := by rw [Sy_20, hq39, hq59, Yf_15, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m5 (q 22) + m6 (q 45) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m7 (q 24) + m8 (q 49) - 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m9 (q 26) + m10 (q 53) - 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ 15 := by
    have hb := b2_27_ok (q 26) (q 53) (fun e => (by decide : (26 : Fin 64) ≠ 53) (q.injective e)) (hokS 26 (by decide)) (hokS 53 (by decide)) (hokP 26) (hokP 53)
    have hsx : Sx q 27 = X (q 26) + X (q 53) + 0 := by rw [Sx_27]; try ring
    have hsy : Sy q 27 = Y (q 26) + Y (q 53) + 0 := by rw [Sy_27]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m11 (q 27) + m12 (q 55) - 23 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 5 := by
    have hb := b2_28_ok (q 27) (q 55) (fun e => (by decide : (27 : Fin 64) ≠ 55) (q.injective e)) (hokS 27 (by decide)) (hokS 55 (by decide)) (hokP 27) (hokP 55)
    have hsx : Sx q 28 = X (q 27) + X (q 55) + 0 := by rw [Sx_28]; try ring
    have hsy : Sy q 28 = Y (q 27) + Y (q 55) + 0 := by rw [Sy_28]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m13 (q 28) + m14 (q 57) - 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m15 (q 30) + m16 (q 61) - 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m17 (q 31) + m18 (q 63) - 13 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 20 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) - (238 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 3511 := by
    convert chainVal_zero_le_dpList xq sx0 3511 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, Xf_56, Xf_15, Xf_7]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) - (1 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx1 12 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) - (168 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14]; ring
  have hcx_3 : (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) - (192 * Sx q 21 ^ 2 + 96 * Sx q 7 ^ 2) ≤ -863 := by
    convert chainVal_zero_le_dpList xq sx3 (-863) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7]; ring
  have hcx_4 : (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) - (96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (285 * Sx q 27 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx5 4 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) - (64 * Sx q 10 ^ 2) ≤ -239 := by
    convert chainVal_zero_le_dpList xq sx6 (-239) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq39, hq59, Xf_63, Xf_15, Xf_0]; ring
  have hcx_7 : (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) - (192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) - (256 * Sx q 17 ^ 2) ≤ -2304 := by
    convert chainVal_zero_le_dpList xq sx9 (-2304) dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) - (288 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) - (229 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, Yf_56, Yf_15, Yf_7]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) - (1 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList yq sy1 11 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) - (168 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2) ≤ 21123 := by
    convert chainVal_zero_le_dpList yq sy2 21123 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7]; ring
  have hcy_3 : (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) - (192 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_4 : (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) - (96 * Sy q 18 ^ 2 + 94 * Sy q 9 ^ 2) ≤ -137 := by
    convert chainVal_zero_le_dpList yq sy4 (-137) dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (285 * Sy q 27 ^ 2 + 1 * Sy q 9 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy5 13 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) - (64 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq39, hq59, Yf_63, Yf_15, Yf_0]; ring
  have hcy_7 : (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) - (160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) - (192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) - (256 * Sy q 17 ^ 2) ≤ -46379 := by
    convert chainVal_zero_le_dpList yq sy9 (-46379) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) - (288 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 19)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 26) + m10 (q 53)) + (m11 (q 27) + m12 (q 55)) + (m13 (q 28) + m14 (q 57)) + (m15 (q 30) + m16 (q 61)) + (m17 (q 31) + m18 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) + (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) + (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) + (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) + (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) + (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) + (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) + (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) + (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) + (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) + (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) + (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) + (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) + (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) + (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) + (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) + (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a15 (xq 6) + a23 (xq 6) + b15 (yq 6) + b23 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a32 (xq 8) + a38 (xq 8) + b32 (yq 8) + b38 (yq 8)) + (a44 (xq 9) + b44 (yq 9)) + (a48 (xq 10) + b48 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a53 (xq 12) + b53 (yq 12)) + (a13 (xq 13) + a24 (xq 13) + b13 (yq 13) + b24 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a55 (xq 16) + b55 (yq 16)) + (a8 (xq 17) + a29 (xq 17) + a39 (xq 17) + b8 (yq 17) + b29 (yq 17) + b39 (yq 17)) + (a58 (xq 18) + b58 (yq 18)) + (m4 (q 19) + a43 (xq 19) + b43 (yq 19)) + (a16 (xq 20) + a20 (xq 20) + b16 (yq 20) + b20 (yq 20)) + (a46 (xq 21) + b46 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a51 (xq 25) + b51 (yq 25)) + (m9 (q 26) + a33 (xq 26) + a36 (xq 26) + b33 (yq 26) + b36 (yq 26)) + (m11 (q 27) + a11 (xq 27) + a25 (xq 27) + b11 (yq 27) + b25 (yq 27)) + (m13 (q 28)) + 0 + (m15 (q 30)) + (m17 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a49 (xq 32) + b49 (yq 32)) + (a56 (xq 33) + b56 (yq 33)) + (a17 (xq 34) + a26 (xq 34) + b17 (yq 34) + b26 (yq 34)) + (m1 (q 35) + a6 (xq 35) + a30 (xq 35) + a40 (xq 35) + b6 (yq 35) + b30 (yq 35) + b40 (yq 35)) + 0 + (a59 (xq 37) + b59 (yq 37)) + (a54 (xq 38) + b54 (yq 38)) + 0 + 0 + (a9 (xq 41) + a14 (xq 41) + a21 (xq 41) + b9 (yq 41) + b14 (yq 41) + b21 (yq 41)) + 0 + (a47 (xq 43) + b47 (yq 43)) + (m3 (q 44) + a34 (xq 44) + a41 (xq 44) + b34 (yq 44) + b41 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a18 (xq 48) + a27 (xq 48) + b18 (yq 48) + b27 (yq 48)) + (m8 (q 49) + a45 (xq 49) + b45 (yq 49)) + (a57 (xq 50) + b57 (yq 50)) + (a52 (xq 51) + b52 (yq 51)) + 0 + (m10 (q 53) + a10 (xq 53) + a31 (xq 53) + a37 (xq 53) + b10 (yq 53) + b31 (yq 53) + b37 (yq 53)) + (a50 (xq 54) + b50 (yq 54)) + (m12 (q 55) + a4 (xq 55) + a12 (xq 55) + a28 (xq 55) + b4 (yq 55) + b12 (yq 55) + b28 (yq 55)) + (a60 (xq 56) + b60 (yq 56)) + (m14 (q 57)) + 0 + 0 + 0 + (m16 (q 61)) + (a19 (xq 62) + a22 (xq 62) + a35 (xq 62) + a42 (xq 62) + b19 (yq 62) + b22 (yq 62) + b35 (yq 62) + b42 (yq 62)) + (m18 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (62 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 128 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 23 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 13 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 238 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 1 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2 + 168 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 192 * Sx q 21 ^ 2 + 96 * Sx q 7 ^ 2 + 96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2 + 285 * Sx q 27 ^ 2 + 64 * Sx q 10 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2 + 256 * Sx q 17 ^ 2 + 288 * Sx q 19 ^ 2 + 229 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 1 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2 + 168 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2 + 192 * Sy q 21 ^ 2 + 96 * Sy q 18 ^ 2 + 94 * Sy q 9 ^ 2 + 285 * Sy q 27 ^ 2 + 1 * Sy q 9 ^ 2 + 64 * Sy q 10 ^ 2 + 160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2 + 256 * Sy q 17 ^ 2 + 288 * Sy q 19 ^ 2) + 64 ≤ 16 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sy q 9), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_27, h2d_28, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L2

namespace L3
private def U := f64 (f8 2048 7168 8768 15616 9728 0 0 173516) (f8 0 190239 0 256026 0 222004 74117 0) (f8 13425 1 13760 0 67094 0 6272 404544) (f8 26624 1 32813 94538 12288 435904 11648 0) (f8 0 18575 47631 0 2048 25536 27712 303104) (f8 2048 0 2048 63055 69036 22016 2048 454720) (f8 0 0 27456 107422 2048 (-32811) 1 1) (f8 0 25600 2048 555072 2048 29568 1 85995)
private def V := f64 (f8 0 178645 121329 96625 96625 121323 178896 0) (f8 178650 96631 56064 37632 37632 56064 96922 179400) (f8 121329 56064 22528 8192 8192 22528 56064 121329) (f8 96625 37632 8192 0 0 8192 37632 96625) (f8 96625 37632 8192 0 0 8192 37632 96625) (f8 121329 56064 22528 8192 8192 22528 56064 121329) (f8 179114 97373 56064 37632 37632 56064 97569 0) (f8 0 179665 121471 96631 96625 121465 179670 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 39 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 55 && s.val != 56 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 326 204 122 82 82 122 0) (f8 (-4305) (-2487) (-14779) 0 (-41) (-14785) 0 82) (f8 285 122 0 (-82) (-122) (-34102) (-82) 0) (f8 245 82 (-41) (-64237) (-163) (-163) (-122) (-41)) (f8 204 82 (-41) (-64273) (-163) (-46139) (-122) (-41)) (f8 163 41 (-41) (-82) (-122) (-122) (-82) 0) (f8 163 41 (-14379) (-22279) (-22320) (-82) (-41) 0) (f8 0 82 0 (-41) (-41) 0 0 0)
private def m1 := f64 (f8 0 408 285 (-18038) 163 163 163 0) (f8 449 (-19298) 163 (-60766) (-43462) 41 41 82) (f8 367 (-45842) 82 0 (-81132) (-79530) (-41) 0) (f8 285 163 41 (-41) (-105038) (-82) (-82) (-41)) (f8 204 82 (-98479) (-41) (-106112) (-82) (-82) (-41)) (f8 163 41 (-79254) (-98048) (-80744) (-41) (-41) 0) (f8 163 41 (-41) (-59990) (-82) (-41) 41 0) (f8 0 82 0 (-41) (-41) 0 82 0)
private def m2 := f64 (f8 0 (-22426) (-22264) (-21752) (-21746) (-22258) (-22751) 0) (f8 (-21942) (-21914) (-28997) (-34373) (-34373) (-21746) (-22239) (-22751)) (f8 (-22454) (-23282) (-24818) (-25330) (-52549) (-23990) (-28997) (-22454)) (f8 (-21942) (-23794) (-25330) (-68165) (-26038) (-52549) (-23990) (-21942)) (f8 (-21942) (-23713) (-25249) (-68165) (-68165) (-52549) (-34373) (-21942)) (f8 (-22454) (-23201) (-43077) (-52549) (-26038) (-43077) (-23990) (-22838)) (f8 (-22966) (-22689) (-23201) (-34373) (-34373) (-23990) (-22886) 0) (f8 0 (-23201) (-22689) (-21948) (-21942) (-22974) (-23398) 0)
private def m3 := f64 (f8 0 23398 22454 21942 21948 22460 23201 0) (f8 23350 22886 113 22454 22460 113 22689 22966) (f8 22454 22966 (-24719) 23990 (-39567) 23713 22966 22454) (f8 21942 (-10580) 23990 26550 25761 23990 22454 21942) (f8 21942 22454 (-39454) (-60446) 25842 (-39454) 22454 21942) (f8 22454 22751 22258 22770 23800 (-24719) 113 22454) (f8 22751 22239 21746 (-10752) 22264 0 21914 0) (f8 0 22751 22258 21746 21752 22264 22426 0)
private def m4 := f64 (f8 0 (-3712) (-2304) (-16497) (-16497) 1024 1920 0) (f8 (-57050) (-2304) (-896) 1408 1024 1920 (-16794) 1920) (f8 (-27377) 0 3328 2816 2816 3328 1920 512) (f8 (-16497) 1408 2816 5632 (-2816) 2816 1408 1024) (f8 2816 1024 2816 4224 (-2816) 2816 1024 (-16497)) (f8 2304 1920 2304 2816 2816 3328 (-3584) (-27377)) (f8 (-57514) 2304 896 1024 1408 (-3584) (-17441) 0) (f8 0 (-58065) (-27519) (-16503) 1024 (-27513) (-58070) 0)
private def m5 := f64 (f8 0 3712 (-13425) (-1024) 384 512 (-896) 0) (f8 3712 (-512) (-1920) (-1408) (-1408) (-896) (-2304) (-896)) (f8 (-13425) (-1920) (-3328) (-7808) (-2816) (-4224) (-1920) (-2304)) (f8 384 (-1408) (-7808) (-17536) (-4224) (-2816) (-1408) (-6641)) (f8 (-6641) (-1408) (-7808) (-17536) (-17536) (-7808) (-1408) (-6641)) (f8 (-512) (-1920) (-3328) (-2816) (-7808) (-4224) (-1920) 1408) (f8 (-1920) (-512) (-1920) (-1408) (-1408) (-1920) (-7585) 0) (f8 0 (-35921) (-1024) 384 0 1408 3712 0)
private def m6 := f64 (f8 0 1280 (-6897) (-1649) 2560 (-6891) (-1792) 0) (f8 1280 0 0 2560 3840 768 (-512) 768) (f8 0 1280 2560 (-10496) (-10496) (-5376) 768 (-512)) (f8 (-1280) (-1024) (-10496) (-21760) 3840 1280 0 (-1280)) (f8 0 1280 (-10496) (-21760) 1280 2560 1280 (-1649)) (f8 (-1280) 0 3840 (-10496) (-10496) (-5376) 0 (-6897)) (f8 (-25770) (-1280) 0 (-1024) (-1024) 0 (-1280) 0) (f8 0 (-26321) (-1280) (-1655) (-1649) (-1280) (-26326) 0)
private def m7 := f64 (f8 0 2560 1280 1649 1655 1280 0 0) (f8 2560 1280 0 1024 (-1280) (-2560) (-1280) 2560) (f8 1280 0 (-1280) 0 (-2560) (-33045) (-2560) 1280) (f8 0 (-22031) (-2560) (-64402) (-1280) (-2560) (-1280) 0) (f8 1280 0 (-2560) (-3840) (-61589) (-1280) 0 1280) (f8 512 (-768) (-33807) (-45970) (-1280) (-33813) (-1280) 0) (f8 (-768) 512 (-2560) (-3840) (-2560) (-1280) 0 0) (f8 0 1792 (-1280) (-3337) (-1280) 0 (-1280) 0)
private def m8 := f64 (f8 0 1792 0 625 0 768 2560 0) (f8 0 0 (-1792) 0 0 (-1024) 768 0) (f8 768 (-1024) 0 1792 1792 768 (-3072) 768) (f8 (-12913) 0 (-1280) (-8448) (-8448) 1792 0 (-12913)) (f8 625 0 1792 (-8448) 7168 (-1280) 0 (-1792)) (f8 (-2816) (-1024) 768 1792 (-1280) (-256) (-3072) (-22257)) (f8 (-4608) (-13661) (-3072) 0 0 (-1792) (-13857) 0) (f8 0 (-49873) (-22399) (-12919) (-12913) (-22393) (-49878) 0)
private def m9 := f64 (f8 0 5376 3584 1792 1792 3584 (-24528) 0) (f8 (-24282) 3584 1792 0 0 1024 2816 4608) (f8 3584 1792 (-3584) (-9472) (-9472) (-768) 1024 1167) (f8 1792 0 (-9472) (-20736) (-20736) (-9472) 0 (-625)) (f8 1024 0 (-3584) (-20736) (-20736) (-9472) 0 (-625)) (f8 (-5873) 1024 (-768) (-9472) (-9472) 0 1024 (-768)) (f8 0 (-1373) 1024 0 0 1792 (-1569) 0) (f8 0 (-25297) (-768) (-631) (-625) (-6009) (-25302) 0)
private def m10 := f64 (f8 0 4257 2688 1393 1399 (-17899) 384 0) (f8 0 (-9079) 768 2304 2304 384 (-1536) 384) (f8 2304 768 1536 0 1920 2304 384 (-17905)) (f8 0 2304 0 (-1920) (-7680) 4224 2304 1393) (f8 1393 2304 0 0 6144 0 2304 384) (f8 (-17905) 384 2304 4224 4224 2304 384 (-17905)) (f8 0 0 (-256) 2304 2304 (-256) (-1536) 0) (f8 0 (-44497) 0 (-9079) (-9073) (-1536) (-44502) 0)
private def m11 := f64 (f8 0 3456 1536 (-384) (-1393) (-6123) 1920 0) (f8 3456 1536 (-384) (-2304) (-2304) (-384) 0 (-24264)) (f8 1536 (-768) (-2304) (-4224) (-4224) (-7168) (-384) (-6129)) (f8 (-1393) (-2304) (-12800) (-6144) (-24576) (-384) (-2304) (-1393)) (f8 (-1393) (-2304) (-4224) (-4224) 1920 (-384) (-2304) (-384)) (f8 527 (-384) (-7168) (-12800) (-12800) (-1536) (-768) (-6129)) (f8 (-23978) 1536 (-384) (-2304) (-2304) (-768) (-2337) 0) (f8 0 (-24529) (-6271) (-1399) (-1393) (-6265) (-24534) 0)
private def m12 := f64 (f8 0 (-455) (-520) (-455) (-520) (-584) (-520) 0) (f8 (-195) (-390) (-455) (-390) (-455) (-520) (-455) (-260)) (f8 (-260) (-195) (-260) (-325) (-390) (-455) (-390) (-195)) (f8 (-325) (-30503) (-195) (-260) (-325) (-390) (-30506) (-260)) (f8 (-260) (-195) (-260) (-80966) (-79244) (-325) (-30792) (-195)) (f8 (-325) (-260) (-195) (-260) (-59049) (-260) (-325) (-260)) (f8 (-260) (-195) (-130) (-195) (-130) (-195) (-260) 0) (f8 0 (-130) 65 0 65 0 (-195) 0)
private def m13 := f64 (f8 0 65 0 (-65) 0 (-65) 0 0) (f8 325 130 65 0 65 0 65 260) (f8 260 325 260 (-54800) 260 195 260 325) (f8 195 260 325 390 325 (-58132) (-29987) 260) (f8 260 (-30269) 390 325 260 195 260 325) (f8 195 260 455 390 325 260 195 260) (f8 260 325 520 455 390 325 260 0) (f8 0 390 584 520 455 520 325 0)
private def a0 := f8 87270 86764 86806 86300 86585 86871 86365 86407
private def a1 := f8 684 178 221 (-285) 0 285 (-221) (-178)
private def a2 := f8 (-83120) (-83775) (-85811) (-87848) (-89885) (-91165) (-92445) (-93100)
private def a3 := f8 5865 5722 5621 5877 6133 5990 6246 6502
private def a4 := f8 (-791) (-892) (-1035) (-17957) (-768) 0 356 499
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,193,a1⟩,⟨15,(-7),128,a2⟩,⟨7,12,0,a3⟩,⟨55,0,64,a4⟩]
private def a5 := f8 588 (-418) (-1325) (-1868) (-1832) (-1325) (-818) 36
private def a6 := f8 2767 1414 507 (-36) 0 507 1361 1868
private def a7 := f8 (-18) 17 59 (-12) 23 59 95 130
private def a8 := f8 (-184) (-256) (-220) (-184) (-149) (-107) (-71) (-36)
private def a9 := f8 (-107) (-71) (-143) (-107) (-71) (-36) 0 42
private def a10 := f8 159344 159380 159309 159181 159309 159323 159451 159493
private def sx1 : List ChainStep := [⟨11,(-7),0,a5⟩,⟨35,0,58,a6⟩,⟨5,7,0,a7⟩,⟨17,0,0,a8⟩,⟨41,0,0,a9⟩,⟨53,0,32,a10⟩]
private def a11 := f8 176 0 (-384) (-768) (-944) (-1328) (-1712) (-1888)
private def a12 := f8 1888 1712 1328 944 768 384 0 (-176)
private def a13 := f8 (-241168) (-240784) (-240487) (-240103) (-240103) (-241047) (-241431) (-241561)
private def a14 := f8 241561 241431 240487 240103 240103 240487 240784 241168
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a11⟩,⟨55,0,192,a12⟩,⟨13,0,0,a13⟩,⟨41,0,96,a14⟩,⟨6,0,0,a15⟩,⟨20,0,0,a16⟩,⟨34,0,0,a17⟩,⟨48,0,0,a18⟩,⟨62,0,96,a19⟩]
private def a20 := f8 761 0 (-1536) (-2318) (-2318) (-1934) (-398) 761
private def a21 := f8 (-2082) (-3618) (-5154) (-5937) (-5937) (-4778) (-3242) (-2857)
private def a22 := f8 (-63945) (-64727) (-66263) (-69895) (-73344) (-67584) (-65104) (-64719)
private def a23 := f8 7554 7554 7554 7554 7554 7554 7554 7554
private def a24 := f8 61758 61758 61758 61758 61758 61758 61758 61758
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def a27 := f8 0 0 0 0 0 0 0 0
private def a28 := f8 130476 130476 130476 130476 130476 130476 130476 130476
private def sx3 : List ChainStep := [⟨20,0,0,a20⟩,⟨41,0,0,a21⟩,⟨62,0,192,a22⟩,⟨6,0,0,a23⟩,⟨13,0,0,a24⟩,⟨27,0,0,a25⟩,⟨34,0,0,a26⟩,⟨48,0,0,a27⟩,⟨55,0,0,a28⟩]
private def a29 := f8 1984 881 0 (-2141) (-3271) (-113) 655 1693
private def a30 := f8 (-33954) (-34560) (-35663) (-37582) (-36544) (-36051) (-35283) (-33748)
private def a31 := f8 69 (-812) (-1915) (-2796) (-2796) (-2028) (-493) 0
private def a32 := f8 34656 34656 34656 34543 34543 34656 34656 34656
private def a33 := f8 (-113) (-113) (-113) (-113) (-113) (-113) 0 (-113)
private def a34 := f8 (-226) (-226) (-226) (-339) (-339) (-226) (-113) (-226)
private def a35 := f8 209 96 96 96 96 96 209 209
private def sx4 : List ChainStep := [⟨17,0,0,a29⟩,⟨35,0,0,a30⟩,⟨53,0,96,a31⟩,⟨8,0,0,a32⟩,⟨26,0,0,a33⟩,⟨44,0,0,a34⟩,⟨62,0,96,a35⟩]
private def a36 := f8 19141 20293 21445 22746 24047 20591 19439 18287
private def a37 := f8 1152 0 (-3456) (-4608) (-13275) (-2155) (-855) 297
private def a38 := f8 (-19439) (-19439) (-19439) (-19439) (-19439) (-19439) (-19439) (-19439)
private def a39 := f8 0 0 0 0 0 0 (-2781) 0
private def a40 := f8 0 0 0 0 0 0 0 0
private def a41 := f8 0 0 0 0 0 0 0 0
private def a42 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a36⟩,⟨53,0,288,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,0,a42⟩]
private def a43 := f8 4231 3456 (-640) (-640) (-384) (-640) 128 3456
private def a44 := f8 (-512) (-768) (-3209) 256 0 (-256) 1024 768
private def a45 := f8 256 0 256 1024 (-1664) 1024 (-1388) 3072
private def sx6 : List ChainStep := [⟨19,(-2),128,a43⟩,⟨9,7,0,a44⟩,⟨49,0,64,a45⟩]
private def a46 := f8 634 640 0 640 640 (-1289) (-114) 628
private def a47 := f8 (-1268) (-628) (-640) (-1280) (-1280) (-640) (-2034) (-1274)
private def a48 := f8 640 640 640 640 640 640 640 640
private def a49 := f8 0 0 0 0 (-625) 0 0 (-625)
private def a50 := f8 32975 32975 32267 32975 32975 32975 32233 32975
private def sx7 : List ChainStep := [⟨21,0,0,a46⟩,⟨43,0,160,a47⟩,⟨10,0,0,a48⟩,⟨32,0,0,a49⟩,⟨54,0,160,a50⟩]
private def a51 := f8 (-3840) (-3072) (-3840) (-3072) (-3072) (-3840) (-3814) (-3846)
private def a52 := f8 774 742 768 0 0 768 0 768
private def a53 := f8 6656 6656 6656 6656 6656 6656 6656 6656
private def a54 := f8 0 0 0 (-1137) (-1137) 0 0 (-1137)
private def sx8 : List ChainStep := [⟨25,0,0,a51⟩,⟨51,0,192,a52⟩,⟨12,0,0,a53⟩,⟨38,0,192,a54⟩]
private def a55 := f8 0 (-768) 0 0 0 0 0 (-16753)
private def a56 := f8 0 0 0 0 0 0 0 (-3697)
private def a57 := f8 0 0 0 (-1137) (-1137) 0 0 0
private def sx9 : List ChainStep := [⟨16,0,0,a55⟩,⟨33,0,0,a56⟩,⟨50,0,256,a57⟩]
private def a58 := f8 (-2304) (-2304) (-2304) (-2304) (-2304) (-2304) (-2304) (-2304)
private def a59 := f8 0 0 0 (-768) (-768) 0 0 0
private def a60 := f8 2592 2592 2592 2592 2592 2193 2193 2592
private def sx10 : List ChainStep := [⟨18,0,0,a58⟩,⟨37,0,0,a59⟩,⟨56,0,288,a60⟩]
private def b0 := f8 (-3) (-244) (-71) 1549 (-173) 0 (-241) (-68)
private def b1 := f8 68 (-173) 0 (-3767) (-1549) 71 (-171) 3
private def b2 := f8 148012 148672 149805 150937 151597 152730 153390 154523
private def b3 := f8 (-148017) (-147869) (-148262) (-147750) (-148006) (-148262) (-148160) (-148012)
private def b4 := f8 262 364 108 (-148) 0 (-29) 119 267
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,239,b1⟩,⟨15,7,128,b2⟩,⟨7,0,0,b3⟩,⟨55,0,64,b4⟩]
private def b5 := f8 (-181313) (-181752) (-182652) (-183201) (-183159) (-182646) (-182133) (-181149)
private def b6 := f8 154076 152704 151803 151254 151296 151809 152793 153306
private def b7 := f8 29787 29829 29871 29793 29835 29877 29918 29960
private def b8 := f8 99131 99054 99096 99137 99179 99221 99262 99304
private def b9 := f8 (-99512) (-99470) (-99548) (-99506) (-99465) (-99423) (-99381) (-99340)
private def b10 := f8 208 250 172 214 256 211 339 381
private def sy1 : List ChainStep := [⟨11,(-7),0,b5⟩,⟨35,0,58,b6⟩,⟨5,7,0,b7⟩,⟨17,0,0,b8⟩,⟨41,0,0,b9⟩,⟨53,0,32,b10⟩]
private def b11 := f8 380 6 83 30 (-24) 53 0 (-1099)
private def b12 := f8 0 (-375) (-428) (-351) (-404) (-458) (-380) (-755)
private def b13 := f8 (-802) (-409) (-25) 369 375 (-316) (-700) (-1084)
private def b14 := f8 1459 1075 384 0 6 390 783 1167
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 96 96 96 (-672) (-672) 96 96 96
private def sy2 : List ChainStep := [⟨27,0,0,b11⟩,⟨55,0,192,b12⟩,⟨13,0,0,b13⟩,⟨41,0,96,b14⟩,⟨6,0,0,b15⟩,⟨20,0,0,b16⟩,⟨34,0,0,b17⟩,⟨48,0,0,b18⟩,⟨62,0,96,b19⟩]
private def b20 := f8 (-4601) (-5254) (-6790) (-7680) (-7680) (-7224) (-5688) (-4601)
private def b21 := f8 3710 2427 891 0 0 1087 2623 3080
private def b22 := f8 891 0 (-2854) (-4390) (-4390) (-2854) (-197) 260
private def b23 := f8 (-4899) 3902 3902 3902 3902 3902 3902 (-9779)
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 (-11456) (-11456) (-11456) (-11456) (-11456) (-11456) (-11456) (-11456)
private def b27 := f8 11456 11456 11456 11456 11456 11456 11456 11456
private def b28 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b20⟩,⟨41,0,0,b21⟩,⟨62,0,192,b22⟩,⟨6,0,0,b23⟩,⟨13,0,0,b24⟩,⟨27,0,0,b25⟩,⟨34,0,0,b26⟩,⟨48,0,0,b27⟩,⟨55,0,0,b28⟩]
private def b29 := f8 (-17936) (-19830) (-19920) (-23026) (-21063) (-20039) (-20234) (-18109)
private def b30 := f8 20250 19110 18228 17346 0 18109 19015 20039
private def b31 := f8 (-6182) (-7064) (-8203) (-9085) (-9090) (-8322) (-7260) (-6392)
private def b32 := f8 6980 6980 6927 6862 6862 6927 6927 6862
private def b33 := f8 889 889 835 770 770 770 835 770
private def b34 := f8 (-835) (-901) (-954) (-954) (-954) (-954) (-954) (-1008)
private def b35 := f8 166786 166786 166732 166667 166667 166667 166732 166667
private def sy4 : List ChainStep := [⟨17,0,0,b29⟩,⟨35,0,0,b30⟩,⟨53,0,96,b31⟩,⟨8,0,0,b32⟩,⟨26,0,0,b33⟩,⟨44,0,0,b34⟩,⟨62,0,8,b35⟩]
private def b36 := f8 (-4757) (-3313) (-2161) 0 (-1152) (-2304) (-3456) (-4608)
private def b37 := f8 2304 1152 0 (-1152) (-2304) (-1152) 1009 2161
private def b38 := f8 2304 2304 2304 1857 2304 2304 2304 2304
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 0 0 0 0 0 0 0 0
private def b42 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b36⟩,⟨53,0,288,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,87,b42⟩]
private def b43 := f8 87183 84240 82945 81796 81671 82951 82090 87183
private def b44 := f8 (-152455) (-151702) (-154143) (-151952) (-151827) (-151952) (-151696) (-151821)
private def b45 := f8 70159 69903 70159 70034 69909 70165 70791 70671
private def sy6 : List ChainStep := [⟨19,0,128,b43⟩,⟨9,7,0,b44⟩,⟨49,0,64,b45⟩]
private def b46 := f8 35535 35541 34901 35541 35547 34354 35529 35535
private def b47 := f8 0 6 628 (-12) (-6) 634 (-6) 0
private def b48 := f8 (-6065) 9664 9664 9664 9664 9664 9664 (-6065)
private def b49 := f8 28800 28800 28800 28800 28800 28800 28800 28800
private def b50 := f8 0 (-6) (-169) 0 0 (-169) (-203) 0
private def sy7 : List ChainStep := [⟨21,0,0,b46⟩,⟨43,0,160,b47⟩,⟨10,0,0,b48⟩,⟨32,0,0,b49⟩,⟨54,0,160,b50⟩]
private def b51 := f8 40847 40841 40847 41615 41621 40853 40644 40847
private def b52 := f8 (-43919) (-43716) (-43925) (-44693) (-44687) (-43919) (-43913) (-43919)
private def b53 := f8 3072 3072 3072 3072 3072 3072 3072 3072
private def b54 := f8 0 0 0 (-6) 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b51⟩,⟨51,0,192,b52⟩,⟨12,0,0,b53⟩,⟨38,0,192,b54⟩]
private def b55 := f8 (-3697) (-3697) (-3697) (-3697) (-3697) (-3697) (-4465) (-20450)
private def b56 := f8 0 3697 3697 3697 3697 3697 3697 3697
private def b57 := f8 256 256 256 256 256 256 256 256
private def sy9 : List ChainStep := [⟨16,0,0,b55⟩,⟨33,0,0,b56⟩,⟨50,0,256,b57⟩]
private def b58 := f8 0 0 0 0 0 0 0 (-13681)
private def b59 := f8 0 0 0 (-768) 0 0 0 0
private def b60 := f8 28783 28783 28783 28783 28783 28783 28783 28783
private def sy10 : List ChainStep := [⟨18,0,0,b58⟩,⟨37,0,0,b59⟩,⟨56,0,288,b60⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a32 (xIdx s) + a38 (xIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 9 => a44 (xIdx s) + b44 (yIdx s)
  | 10 => a48 (xIdx s) + b48 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a53 (xIdx s) + b53 (yIdx s)
  | 13 => a13 (xIdx s) + a24 (xIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a55 (xIdx s) + b55 (yIdx s)
  | 17 => a8 (xIdx s) + a29 (xIdx s) + a39 (xIdx s) + b8 (yIdx s) + b29 (yIdx s) + b39 (yIdx s)
  | 18 => a58 (xIdx s) + b58 (yIdx s)
  | 19 => a43 (xIdx s) + b43 (yIdx s)
  | 20 => a16 (xIdx s) + a20 (xIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 21 => a46 (xIdx s) + b46 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a51 (xIdx s) + b51 (yIdx s)
  | 26 => a33 (xIdx s) + a36 (xIdx s) + b33 (yIdx s) + b36 (yIdx s)
  | 27 => a11 (xIdx s) + a25 (xIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => m12 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a49 (xIdx s) + b49 (yIdx s)
  | 33 => a56 (xIdx s) + b56 (yIdx s)
  | 34 => a17 (xIdx s) + a26 (xIdx s) + b17 (yIdx s) + b26 (yIdx s)
  | 35 => m1 s + a6 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b6 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 37 => a59 (xIdx s) + b59 (yIdx s)
  | 38 => a54 (xIdx s) + b54 (yIdx s)
  | 41 => a9 (xIdx s) + a14 (xIdx s) + a21 (xIdx s) + b9 (yIdx s) + b14 (yIdx s) + b21 (yIdx s)
  | 43 => a47 (xIdx s) + b47 (yIdx s)
  | 44 => m3 s + a34 (xIdx s) + a41 (xIdx s) + b34 (yIdx s) + b41 (yIdx s)
  | 45 => m5 s
  | 48 => a18 (xIdx s) + a27 (xIdx s) + b18 (yIdx s) + b27 (yIdx s)
  | 49 => m7 s + a45 (xIdx s) + b45 (yIdx s)
  | 50 => a57 (xIdx s) + b57 (yIdx s)
  | 51 => a52 (xIdx s) + b52 (yIdx s)
  | 53 => a10 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b10 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 54 => a50 (xIdx s) + b50 (yIdx s)
  | 55 => a4 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 56 => a60 (xIdx s) + b60 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a19 (xIdx s) + a22 (xIdx s) + a35 (xIdx s) + a42 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 63 => m13 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 8213829 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 5 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -81 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 128 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 352 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 320 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 448 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 480 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m12 s1 + m13 s2 - 16 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 5 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -1027 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 159299 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -96 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 130477 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -256 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 32815 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 3584 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ -256 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 266 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 46 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 166661 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -87 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 73839 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 28495 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq39 : q 39 = 55) (hq47 : q 47 = 7) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 64, W i * R (q i)) ≤ 8213829 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 16 * W i * R (q i)) = 16 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 5 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -81 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_56, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_56, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m4 (q 22) + m5 (q 45) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m6 (q 24) + m7 (q 49) - 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m8 (q 28) + m9 (q 57) - 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m12 (q 31) + m13 (q 63) - 16 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 5 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) - (193 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ -1027 := by
    convert chainVal_zero_le_dpList xq sx0 (-1027) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, Xf_56, Xf_55, Xf_7]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) - (58 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2) ≤ 159299 := by
    convert chainVal_zero_le_dpList xq sx1 159299 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) - (192 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList xq sx2 (-96) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7]; ring
  have hcx_3 : (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) - (192 * Sx q 21 ^ 2) ≤ 130477 := by
    convert chainVal_zero_le_dpList xq sx3 130477 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_4 : (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) - (96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (288 * Sx q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) - (128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList xq sx6 (-256) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq39, hq59, Xf_63, Xf_55, Xf_0]; ring
  have hcx_7 : (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 32815 := by
    convert chainVal_zero_le_dpList xq sx7 32815 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) - (192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2) ≤ 3584 := by
    convert chainVal_zero_le_dpList xq sx8 3584 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) - (256 * Sx q 17 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList xq sx9 (-256) dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) - (288 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) - (239 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 266 := by
    convert chainVal_zero_le_dpList yq sy0 266 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, Yf_56, Yf_55, Yf_7]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) - (58 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2) ≤ 46 := by
    convert chainVal_zero_le_dpList yq sy1 46 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) - (192 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7]; ring
  have hcy_3 : (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) - (192 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_4 : (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) - (96 * Sy q 18 ^ 2 + 8 * Sy q 9 ^ 2) ≤ 166661 := by
    convert chainVal_zero_le_dpList yq sy4 166661 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (288 * Sy q 27 ^ 2 + 87 * Sy q 9 ^ 2) ≤ -87 := by
    convert chainVal_zero_le_dpList yq sy5 (-87) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) - (128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq39, hq59, Yf_63, Yf_55, Yf_0]; ring
  have hcy_7 : (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) - (160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 73839 := by
    convert chainVal_zero_le_dpList yq sy7 73839 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) - (192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) - (256 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) - (288 * Sy q 19 ^ 2) ≤ 28495 := by
    convert chainVal_zero_le_dpList yq sy10 28495 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (m12 (q 31) + m13 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) + (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) + (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) + (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) + (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) + (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) + (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) + (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) + (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) + (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) + (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) + (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) + (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) + (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) + (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) + (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) + (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a15 (xq 6) + a23 (xq 6) + b15 (yq 6) + b23 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a32 (xq 8) + a38 (xq 8) + b32 (yq 8) + b38 (yq 8)) + (a44 (xq 9) + b44 (yq 9)) + (a48 (xq 10) + b48 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a53 (xq 12) + b53 (yq 12)) + (a13 (xq 13) + a24 (xq 13) + b13 (yq 13) + b24 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a55 (xq 16) + b55 (yq 16)) + (a8 (xq 17) + a29 (xq 17) + a39 (xq 17) + b8 (yq 17) + b29 (yq 17) + b39 (yq 17)) + (a58 (xq 18) + b58 (yq 18)) + (a43 (xq 19) + b43 (yq 19)) + (a16 (xq 20) + a20 (xq 20) + b16 (yq 20) + b20 (yq 20)) + (a46 (xq 21) + b46 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a51 (xq 25) + b51 (yq 25)) + (a33 (xq 26) + a36 (xq 26) + b33 (yq 26) + b36 (yq 26)) + (a11 (xq 27) + a25 (xq 27) + b11 (yq 27) + b25 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (m12 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a49 (xq 32) + b49 (yq 32)) + (a56 (xq 33) + b56 (yq 33)) + (a17 (xq 34) + a26 (xq 34) + b17 (yq 34) + b26 (yq 34)) + (m1 (q 35) + a6 (xq 35) + a30 (xq 35) + a40 (xq 35) + b6 (yq 35) + b30 (yq 35) + b40 (yq 35)) + 0 + (a59 (xq 37) + b59 (yq 37)) + (a54 (xq 38) + b54 (yq 38)) + 0 + 0 + (a9 (xq 41) + a14 (xq 41) + a21 (xq 41) + b9 (yq 41) + b14 (yq 41) + b21 (yq 41)) + 0 + (a47 (xq 43) + b47 (yq 43)) + (m3 (q 44) + a34 (xq 44) + a41 (xq 44) + b34 (yq 44) + b41 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a18 (xq 48) + a27 (xq 48) + b18 (yq 48) + b27 (yq 48)) + (m7 (q 49) + a45 (xq 49) + b45 (yq 49)) + (a57 (xq 50) + b57 (yq 50)) + (a52 (xq 51) + b52 (yq 51)) + 0 + (a10 (xq 53) + a31 (xq 53) + a37 (xq 53) + b10 (yq 53) + b31 (yq 53) + b37 (yq 53)) + (a50 (xq 54) + b50 (yq 54)) + (a4 (xq 55) + a12 (xq 55) + a28 (xq 55) + b4 (yq 55) + b12 (yq 55) + b28 (yq 55)) + (a60 (xq 56) + b60 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a19 (xq 62) + a22 (xq 62) + a35 (xq 62) + a42 (xq 62) + b19 (yq 62) + b22 (yq 62) + b35 (yq 62) + b42 (yq 62)) + (m13 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (5 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 16 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 193 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 58 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2 + 192 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2 + 192 * Sx q 21 ^ 2 + 96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2 + 288 * Sx q 27 ^ 2 + 128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2 + 256 * Sx q 17 ^ 2 + 288 * Sx q 19 ^ 2 + 239 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 58 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2 + 192 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2 + 192 * Sy q 21 ^ 2 + 96 * Sy q 18 ^ 2 + 8 * Sy q 9 ^ 2 + 288 * Sy q 27 ^ 2 + 87 * Sy q 9 ^ 2 + 128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2 + 256 * Sy q 17 ^ 2 + 288 * Sy q 19 ^ 2) + 64 ≤ 16 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sy q 9), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L3

namespace L4
private def U := f64 (f8 (-34106) (-31546) (-30746) (-27322) (-30266) (-20221) 1 0) (f8 0 0 0 1 1 0 (-9918) (-2736)) (f8 0 41530 (-51908) (-10561) 0 0 (-32186) 202272) (f8 (-22164) 1 0 18342 (-27706) 217952 (-30394) 15438) (f8 0 (-54260) (-17204) 2 (-34106) 0 1 151552) (f8 (-34106) 1 (-34106) (-21608) 177 (-23930) (-34106) 227360) (f8 (-29402) 0 (-22004) (-50211) (-34106) 2 0 19695) (f8 (-19604) (-23610) (-34106) 277536 (-34106) (-19258) 1 1)
private def V := f64 (f8 0 124588 95956 83604 83604 95956 124599 0) (f8 124836 83682 63162 53946 53946 63162 83693 124870) (f8 95995 63162 46394 39226 39226 46394 63162 95995) (f8 83604 53946 39226 35130 35130 39226 53946 83604) (f8 83604 53946 39226 35130 35130 39226 53946 83604) (f8 95956 63162 46394 39226 39226 46394 63162 95956) (f8 125051 84051 63162 53946 53946 63162 84062 125062) (f8 0 125451 95995 83604 83604 95995 0 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 39 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 62 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-1774) 424 (-485) 363 363 363 0) (f8 484 303 182 (-11159) (-11170) 182 182 242) (f8 303 121 (-16896) (-61) (-22939) 0 (-6785) 121) (f8 182 0 (-121) (-32037) (-182) (-121) (-10775) 61) (f8 121 (-61) (-22972) (-32076) (-32087) (-182) (-61) 61) (f8 121 (-61) (-16935) (-22967) (-242) (-182) (-6824) 121) (f8 182 0 (-5979) (-182) (-182) (-121) 0 0) (f8 0 121 0 (-61) (-61) 0 0 0)
private def m1 := f64 (f8 0 286 (-4770) (-759) 363 303 303 0) (f8 666 484 363 303 182 121 121 182) (f8 484 303 (-39331) (-40503) 61 (-35220) 0 61) (f8 363 182 61 (-53030) 0 (-61) (-29790) 0) (f8 242 (-29857) (-48824) (-121) (-61146) (-61) (-29829) 0) (f8 182 0 (-39331) (-182) (-182) (-121) (-22383) 61) (f8 182 0 (-121) (-182) (-182) (-121) 0 182) (f8 0 61 (-4172) (-121) (-121) (-61) 0 0)
private def m2 := f64 (f8 0 714 458 714 714 458 369 0) (f8 380 636 (-2652) (-5340) 458 (-2652) 625 (-4840)) (f8 458 458 (-310) (-14428) (-310) (-54) 369 458) (f8 714 (-310) (-1078) (-1334) (-1078) (-14428) (-54) 714) (f8 714 (-5340) (-1334) (-22236) (-1334) (-14428) (-5340) 714) (f8 458 (-310) (-9692) (-14428) (-14428) (-9692) (-2652) 266) (f8 202 267 (-310) (-5340) (-310) (-2652) 256 10) (f8 0 11 267 714 808 256 0 0)
private def m3 := f64 (f8 0 0 (-552) (-808) (-714) (-458) (-11) 0) (f8 (-10) (-256) (-296) (-552) (-458) (-202) (-267) (-202)) (f8 (-458) (-202) (-23856) 216 310 245 (-202) (-458)) (f8 (-714) (-16816) (-31280) 1334 1590 310 (-458) (-714)) (f8 (-714) (-458) (-31280) 566 822 54 (-458) (-714)) (f8 (-458) (-369) (-113) (-202) 54 (-202) (-458) (-458)) (f8 (-369) (-3145) (-11440) (-458) (-458) (-380) (-636) (-380)) (f8 0 (-369) (-458) (-2659) (-714) (-458) 0 0)
private def m4 := f64 (f8 0 1408 (-13658) 1408 (-8218) (-13658) 0 0) (f8 (-28714) 704 (-1600) 896 704 (-1600) (-8307) (-28747)) (f8 (-13697) 0 1856 1600 1600 1856 1152 1856) (f8 0 704 1600 2304 (-1216) 1600 704 (-8218)) (f8 (-8218) 704 1600 (-1216) (-1216) 1600 896 (-8218)) (f8 (-13658) (-1600) 1344 1600 1600 1344 192 (-512)) (f8 (-28929) (-8665) 640 896 704 (-1600) (-8676) (-28940)) (f8 0 2048 (-13697) 1600 0 (-13697) 0 0)
private def m5 := f64 (f8 0 (-17778) 704 (-3674) (-3674) (-7066) (-2048) 0) (f8 (-18026) 64 (-640) (-896) (-896) (-640) (-3763) (-18059)) (f8 512 (-640) (-2304) (-4096) (-4096) (-2304) (-640) 704) (f8 (-192) (-896) (-4096) (-8960) (-1600) (-4096) (-896) (-3674)) (f8 (-1152) (-896) (-4096) (-8960) (-2304) (-4096) (-896) (-3674)) (f8 (-7066) (-1152) (-1856) (-1600) (-1600) (-2304) (-1152) 704) (f8 (-18241) (-4121) (-1152) (-896) (-896) (-1152) (-704) 0) (f8 0 (-18641) 704 (-704) (-3674) (-704) 0 0)
private def m6 := f64 (f8 0 1280 640 0 (-640) (-3264) (-12451) 0) (f8 1280 1920 1280 640 0 640 (-729) (-12721)) (f8 640 1280 1920 (-4902) (-4902) (-2342) 346 (-294)) (f8 0 (-166) 2560 3200 (-10534) (-4902) (-166) (-640)) (f8 640 1280 (-4902) (-10534) 3034 (-4902) 474 (-166)) (f8 0 640 (-2342) (-4902) (-4902) 986 346 (-294)) (f8 640 0 640 (-166) 640 346 488 346) (f8 0 (-13303) 0 (-640) (-640) (-294) 0 0)
private def m7 := f64 (f8 0 0 294 0 640 (-90) 640 0) (f8 (-346) (-488) (-346) (-640) 0 (-7104) 0 (-640)) (f8 294 (-346) (-1754) (-2394) (-1754) 0 (-7388) 0) (f8 166 (-10816) (-2394) (-3034) (-2560) (-23232) (-11523) (-640)) (f8 640 166 (-1754) (-2560) (-31014) (-2560) (-10217) 0) (f8 294 (-346) 0 (-22976) (-2560) (-17088) (-1280) (-640)) (f8 934 0 (-7065) (-11289) (-640) (-7449) (-1920) (-1280)) (f8 0 640 0 640 0 (-640) 0 0)
private def m8 := f64 (f8 0 (-25842) (-896) (-1702) (-806) (-12570) (-25853) 0) (f8 (-2176) (-2688) (-2816) (-1280) (-1280) (-2176) (-7987) (-26123)) (f8 (-3072) (-2176) (-1280) (-384) (-1920) (-1280) (-1792) (-12609)) (f8 (-2176) (-1280) (-1920) (-5504) 512 (-384) (-1280) (-1280)) (f8 (-2176) (-1280) (-384) 2304 (-384) (-1280) (-1280) (-2176)) (f8 (-12570) (-1792) (-896) (-1920) (-1920) (-1408) (-2816) (-12570)) (f8 0 (-896) (-1792) (-1280) (-1280) (-2816) (-8356) (-26316)) (f8 0 (-26705) (-896) (-7898) (-7898) (-1280) 0 0)
private def m9 := f64 (f8 0 (-10994) (-1818) 2176 806 (-1818) (-11005) 0) (f8 4608 3072 1792 1280 1280 1792 896 (-11275)) (f8 3072 2176 (-896) (-512) (-3456) (-896) 1792 896) (f8 2176 1280 1280 (-9088) (-9088) (-3456) 1280 2176) (f8 1280 1280 384 (-9088) (-9088) (-3456) 1280 2176) (f8 2176 1792 (-896) (-3456) (-3456) 1280 1792 3072) (f8 (-11457) 359 2176 1280 1280 1792 2688 (-11468)) (f8 0 (-11857) (-1857) 806 1702 896 0 0)
private def m10 := f64 (f8 0 (-20786) 1920 1946 (-3610) (-8026) 1280 0) (f8 (-21034) 0 960 2240 2240 1280 (-3699) 3200) (f8 0 960 1856 3200 1088 2240 1280 2240) (f8 1946 2240 2240 (-2752) (-2752) 2240 2240 (-3610)) (f8 (-3610) 2240 3200 4160 4160 3200 2240 (-3610)) (f8 (-8026) 1472 2432 3200 1088 1856 1280 320) (f8 (-21249) (-4057) 960 2240 2240 960 0 (-21260)) (f8 0 (-21649) (-8065) (-3610) (-3610) (-8065) 0 0)
private def m11 := f64 (f8 0 960 (-320) (-1280) (-1946) (-4314) (-12989) 0) (f8 (-13226) (-320) (-1280) (-2240) (-2240) (-1472) (-512) (-13259)) (f8 (-320) (-1280) (-4672) (-7488) (-7488) (-2432) (-1472) (-4353)) (f8 (-1280) (-2240) (-7488) (-4160) (-13376) (-7488) (-2240) (-1280)) (f8 (-1280) (-2240) (-2240) (-13376) (-3200) (-2240) (-2240) (-1946)) (f8 (-2240) (-1280) (-2240) (-7488) (-7488) (-2240) (-1472) (-4314)) (f8 (-3200) (-2240) (-1280) (-2240) (-2240) (-1472) 0 960) (f8 0 (-13841) (-320) (-1946) (-1946) (-4353) 0 0)
private def m12 := f64 (f8 0 (-95) (-295) (-95) (-295) (-496) (-402) 0) (f8 307 106 (-95) 106 (-95) (-295) (-201) (-402)) (f8 508 307 106 (-95) 106 190 0 (-201)) (f8 709 508 307 106 (-38103) 391 201 0) (f8 909 709 (-28426) 709 391 190 391 201) (f8 709 909 709 (-28164) 591 391 190 0) (f8 909 727 928 1129 (-13749) 591 391 190) (f8 0 928 1129 928 727 928 0 0)
private def m13 := f64 (f8 0 (-727) (-928) (-727) (-2952) (-1129) (-928) 0) (f8 (-190) (-526) (-727) (-928) (-1129) (-928) (-727) (-909)) (f8 0 (-190) (-391) (-727) (-928) (-22601) (-909) (-709)) (f8 (-201) (-391) (-190) (-39824) (-709) (-508) (-709) (-909)) (f8 0 (-14956) (-391) (-190) (-508) (-307) (-508) (-709)) (f8 201 0 (-190) (-30046) 95 (-106) (-307) (-508)) (f8 402 201 11 (-15471) (-106) 95 (-106) (-307)) (f8 0 402 496 295 95 295 0 0)
private def a0 := f8 1442 818 786 162 286 624 0 (-21)
private def a1 := f8 1305 681 660 36 160 498 (-126) (-158)
private def a2 := f8 0 (-155) (-283) (-1000) (-1128) (-1284) (-2001) (-2129)
private def a3 := f8 (-358) (-230) (-179) (-51) 0 128 179 (-358)
private def a4 := f8 (-307) (-256) (-4638) 0 384 1024 1774 1646
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,23,a1⟩,⟨15,(-7),64,a2⟩,⟨7,14,0,a3⟩,⟨55,0,32,a4⟩]
private def a5 := f8 614 625 234 0 39 273 (-571) 938
private def a6 := f8 103 (-444) (-835) (-1070) (-1031) (-796) (-366) (-132)
private def a7 := f8 (-174) 0 39 0 0 39 78 117
private def a8 := f8 156 195 156 156 195 234 (-1341) 312
private def a9 := f8 0 39 0 0 39 78 117 156
private def a10 := f8 203 242 64 0 64 128 320 359
private def sx1 : List ChainStep := [⟨11,(-7),0,a5⟩,⟨35,0,24,a6⟩,⟨5,7,0,a7⟩,⟨17,0,0,a8⟩,⟨41,0,0,a9⟩,⟨53,0,16,a10⟩]
private def a11 := f8 (-4507) (-4786) (-5065) (-5344) (-5623) (-5902) (-6182) (-6461)
private def a12 := f8 6182 5902 5623 5344 5065 0 4507 4228
private def a13 := f8 (-14794) (-14689) (-14584) (-14392) (-14400) (-15063) (-15058) (-15066)
private def a14 := f8 9337 9328 4288 39 0 8767 8959 9064
private def a15 := f8 6008 6008 6008 6008 6008 6008 6008 6008
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 48 48 48 (-336) (-336) 48 48 48
private def sx2 : List ChainStep := [⟨27,0,0,a11⟩,⟨55,0,96,a12⟩,⟨13,0,0,a13⟩,⟨41,0,48,a14⟩,⟨6,0,0,a15⟩,⟨20,0,0,a16⟩,⟨34,0,0,a17⟩,⟨48,0,0,a18⟩,⟨62,0,48,a19⟩]
private def a20 := f8 (-5204) (-6588) (-6972) (-7125) (-7125) (-6933) (-6957) (-5204)
private def a21 := f8 5589 4530 3668 2900 2900 3668 4629 4821
private def a22 := f8 769 (-94) (-1153) (-1921) (-3690) (-1194) (-192) 0
private def a23 := f8 1631 1631 1631 1631 1631 1631 1631 (-5371)
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def a27 := f8 0 0 0 0 0 0 0 0
private def a28 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a20⟩,⟨41,0,0,a21⟩,⟨62,0,96,a22⟩,⟨6,0,0,a23⟩,⟨13,0,0,a24⟩,⟨27,0,0,a25⟩,⟨34,0,0,a26⟩,⟨48,0,0,a27⟩,⟨55,0,0,a28⟩]
private def a29 := f8 (-30306) (-30822) (-31382) (-32916) (-31778) (-31394) (-31010) (-30418)
private def a30 := f8 30822 30306 29538 29142 29142 29526 30118 30502
private def a31 := f8 (-16027) (-16795) (-17488) (-17883) (-17883) (-17499) (-16731) (-16391)
private def a32 := f8 11 0 0 (-201) 0 0 0 (-11)
private def a33 := f8 7222 7222 7210 7210 7210 7210 7210 7210
private def a34 := f8 10129 10118 10118 10118 10118 10118 10118 10106
private def a35 := f8 56 56 45 45 (-312) (-312) 45 45
private def sx4 : List ChainStep := [⟨17,0,0,a29⟩,⟨35,0,0,a30⟩,⟨53,0,48,a31⟩,⟨8,0,0,a32⟩,⟨26,0,0,a33⟩,⟨44,0,0,a34⟩,⟨62,0,44,a35⟩]
private def a36 := f8 (-9990) (-8927) (-8406) (-8250) (-8132) (-8708) (-9284) (-9860)
private def a37 := f8 35071 34495 33919 33343 33461 33616 34137 34658
private def a38 := f8 (-25210) (-25210) (-25210) (-25265) (-25466) (-25210) (-25210) (-25265)
private def a39 := f8 138 110 83 55 55 55 55 55
private def a40 := f8 (-83) (-83) (-138) (-165) (-165) (-165) (-165) (-165)
private def a41 := f8 83 28 0 0 0 0 0 (-28)
private def a42 := f8 83 83 28 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a36⟩,⟨53,0,144,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,3,a42⟩]
private def a43 := f8 2266 233 435 (-216) (-127) 474 40 2227
private def a44 := f8 191 369 230 319 408 269 0 191
private def a45 := f8 (-122) (-250) (-161) (-122) (-1428) (-122) 95 389
private def sx6 : List ChainStep := [⟨19,0,64,a43⟩,⟨9,7,0,a44⟩,⟨49,0,32,a45⟩]
private def a46 := f8 0 0 (-320) 0 0 (-320) 0 0
private def a47 := f8 0 0 320 0 0 320 (-369) 0
private def a48 := f8 (-38004) (-29978) (-29978) (-29978) (-29978) (-29978) (-29978) (-29978)
private def a49 := f8 (-20730) (-20730) (-20730) (-20730) (-20730) (-20730) (-20730) (-21204)
private def a50 := f8 0 0 0 0 0 0 (-294) 0
private def sx7 : List ChainStep := [⟨21,0,0,a46⟩,⟨43,0,80,a47⟩,⟨10,0,0,a48⟩,⟨32,0,0,a49⟩,⟨54,0,80,a50⟩]
private def a51 := f8 30368 30368 30329 30611 30611 29384 30572 30329
private def a52 := f8 39 (-204) 0 (-244) (-244) 39 0 0
private def a53 := f8 (-30649) (-30508) (-30368) (-30227) (-30368) (-30368) (-30752) (-30853)
private def a54 := f8 (-21263) (-21173) (-21274) (-21415) (-21415) (-21274) (-21173) (-20993)
private def sx8 : List ChainStep := [⟨25,0,0,a51⟩,⟨51,0,96,a52⟩,⟨12,0,0,a53⟩,⟨38,0,96,a54⟩]
private def a55 := f8 (-30266) (-30266) (-30266) (-30266) (-30266) (-30266) (-30266) (-30266)
private def a56 := f8 28256 30266 30266 30266 30266 30266 30266 30266
private def a57 := f8 0 0 0 0 0 0 0 (-90)
private def sx9 : List ChainStep := [⟨16,0,0,a55⟩,⟨33,0,0,a56⟩,⟨50,0,128,a57⟩]
private def a58 := f8 22506 22506 22506 22506 22506 22506 22506 22506
private def a59 := f8 (-22362) (-22362) (-22362) (-22362) (-22746) (-22362) (-22362) (-22362)
private def a60 := f8 0 (-38) (-38) 0 0 0 (-38) 0
private def sx10 : List ChainStep := [⟨18,0,0,a58⟩,⟨37,0,0,a59⟩,⟨56,0,144,a60⟩]
private def b0 := f8 (-8790) (-8764) (-8603) (-9203) (-9042) (-8403) (-8242) (-8081)
private def b1 := f8 7281 7441 7602 8242 7642 7803 7828 7989
private def b2 := f8 (-2848) (-2514) (-2042) (-1708) (-1236) (-902) 800 1272
private def b3 := f8 (-19530) (-19452) (-19412) (-19246) (-19246) (-19335) (-19463) (-19553)
private def b4 := f8 4928 4838 4710 4621 4621 0 4827 4905
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,77,b1⟩,⟨15,7,64,b2⟩,⟨7,(-2),0,b3⟩,⟨55,0,32,b4⟩]
private def b5 := f8 1089 892 507 267 278 507 508 1089
private def b6 := f8 73 (-475) (-860) (-9416) (-1089) (-860) (-508) (-278)
private def b7 := f8 (-9) (-4) 35 (-9) (-4) 35 (-4) 2
private def b8 := f8 (-626) (-620) (-581) (-626) (-1459) (-581) (-620) (-615)
private def b9 := f8 (-5) 0 (-39) (-34) 0 (-39) (-34) 5
private def b10 := f8 44 0 5 11 5 11 16 5
private def sy1 : List ChainStep := [⟨11,(-7),0,b5⟩,⟨35,0,24,b6⟩,⟨5,7,0,b7⟩,⟨17,0,0,b8⟩,⟨41,0,0,b9⟩,⟨53,0,16,b10⟩]
private def b11 := f8 (-1051) (-1172) (-1106) (-996) (-931) (-1051) (-1172) (-1062)
private def b12 := f8 0 109 (-11) (-8994) (-8994) 44 109 (-11)
private def b13 := f8 396 607 799 1062 1062 788 596 396
private def b14 := f8 22262 22070 21795 21603 21603 21795 22059 22251
private def b15 := f8 (-21603) (-21603) (-21603) (-21603) (-21603) (-21603) (-21603) (-28605)
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 48 48 48 48 48 48 48 48
private def sy2 : List ChainStep := [⟨27,0,0,b11⟩,⟨55,0,96,b12⟩,⟨13,0,0,b13⟩,⟨41,0,48,b14⟩,⟨6,0,0,b15⟩,⟨20,0,0,b16⟩,⟨34,0,0,b17⟩,⟨48,0,0,b18⟩,⟨62,0,48,b19⟩]
private def b20 := f8 1921 1340 572 0 0 192 1295 1921
private def b21 := f8 34 (-538) (-1306) (-1921) (-1921) (-1295) (-527) 0
private def b22 := f8 15535 14921 14153 13581 13581 13912 14910 15501
private def b23 := f8 (-15439) (-15439) (-15439) (-15439) (-15439) (-15439) (-15439) (-15439)
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 0 0 0 0 0 0 0 0
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b20⟩,⟨41,0,0,b21⟩,⟨62,0,96,b22⟩,⟨6,0,0,b23⟩,⟨13,0,0,b24⟩,⟨27,0,0,b25⟩,⟨34,0,0,b26⟩,⟨48,0,0,b27⟩,⟨55,0,0,b28⟩]
private def b29 := f8 (-4603) (-5303) (-5740) (-6124) (-6424) (-5740) (-5248) (-4614)
private def b30 := f8 5248 4598 4111 3727 3477 0 4603 5287
private def b31 := f8 885 448 (-252) (-636) (-636) (-252) 432 924
private def b32 := f8 0 0 0 (-256) 0 0 0 (-90)
private def b33 := f8 0 0 0 0 0 0 0 0
private def b34 := f8 0 0 0 0 0 0 0 0
private def b35 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,0,0,b29⟩,⟨35,0,0,b30⟩,⟨53,0,48,b31⟩,⟨8,0,0,b32⟩,⟨26,0,0,b33⟩,⟨44,0,0,b34⟩,⟨62,0,0,b35⟩]
private def b36 := f8 (-8964) (-8377) (-7801) (-7225) (-7236) (-7812) (-8388) (-8964)
private def b37 := f8 6660 6084 5508 4932 0 5497 6073 6649
private def b38 := f8 2304 2304 2304 2304 2304 2304 2304 1152
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def b41 := f8 0 0 0 0 0 0 0 0
private def b42 := f8 384 384 384 0 0 384 384 384
private def sy5 : List ChainStep := [⟨26,0,0,b36⟩,⟨53,0,144,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,48,b42⟩]
private def b43 := f8 18101 18541 16275 16464 16147 16275 16659 18067
private def b44 := f8 (-16723) (-16851) (-16723) (-16595) (-16467) (-16339) (-16211) (-16723)
private def b45 := f8 384 256 384 512 640 768 963 1318
private def sy6 : List ChainStep := [⟨19,(-2),64,b43⟩,⟨9,7,0,b44⟩,⟨49,0,32,b45⟩]
private def b46 := f8 (-17204) (-17204) (-17524) (-17204) (-17204) (-18010) (-17293) (-17204)
private def b47 := f8 17204 17293 17524 17204 17204 17524 17115 17204
private def b48 := f8 0 (-256) 0 0 0 0 (-256) (-8026)
private def b49 := f8 0 0 0 0 0 0 0 (-474)
private def b50 := f8 (-18804) (-18804) (-18804) (-18804) (-18804) (-18804) (-18893) (-18804)
private def sy7 : List ChainStep := [⟨21,0,0,b46⟩,⟨43,0,80,b47⟩,⟨10,0,0,b48⟩,⟨32,0,0,b49⟩,⟨54,0,80,b50⟩]
private def b51 := f8 (-47016) (-46850) (-47834) (-46733) (-46733) (-47016) (-46733) (-47016)
private def b52 := f8 47016 46733 47016 46733 46733 47016 46850 47016
private def b53 := f8 (-384) (-283) 101 101 101 101 0 (-8437)
private def b54 := f8 (-590) 0 (-101) (-485) (-741) (-101) 0 (-590)
private def sy8 : List ChainStep := [⟨25,0,0,b51⟩,⟨51,0,96,b52⟩,⟨12,0,0,b53⟩,⟨38,0,96,b54⟩]
private def b55 := f8 0 (-384) 0 0 0 0 0 0
private def b56 := f8 0 0 0 0 0 0 0 0
private def b57 := f8 0 730 730 730 90 730 730 0
private def sy9 : List ChainStep := [⟨16,0,0,b55⟩,⟨33,0,0,b56⟩,⟨50,0,128,b57⟩]
private def b58 := f8 0 0 0 0 0 0 0 0
private def b59 := f8 0 0 0 0 (-384) 0 0 0
private def b60 := f8 0 0 0 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b58⟩,⟨37,0,0,b59⟩,⟨56,0,144,b60⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a32 (xIdx s) + a38 (xIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 9 => a44 (xIdx s) + b44 (yIdx s)
  | 10 => a48 (xIdx s) + b48 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a53 (xIdx s) + b53 (yIdx s)
  | 13 => a13 (xIdx s) + a24 (xIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a55 (xIdx s) + b55 (yIdx s)
  | 17 => a8 (xIdx s) + a29 (xIdx s) + a39 (xIdx s) + b8 (yIdx s) + b29 (yIdx s) + b39 (yIdx s)
  | 18 => a58 (xIdx s) + b58 (yIdx s)
  | 19 => a43 (xIdx s) + b43 (yIdx s)
  | 20 => a16 (xIdx s) + a20 (xIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 21 => a46 (xIdx s) + b46 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a51 (xIdx s) + b51 (yIdx s)
  | 26 => a33 (xIdx s) + a36 (xIdx s) + b33 (yIdx s) + b36 (yIdx s)
  | 27 => a11 (xIdx s) + a25 (xIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => m12 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a49 (xIdx s) + b49 (yIdx s)
  | 33 => a56 (xIdx s) + b56 (yIdx s)
  | 34 => a17 (xIdx s) + a26 (xIdx s) + b17 (yIdx s) + b26 (yIdx s)
  | 35 => m1 s + a6 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b6 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 37 => a59 (xIdx s) + b59 (yIdx s)
  | 38 => a54 (xIdx s) + b54 (yIdx s)
  | 41 => a9 (xIdx s) + a14 (xIdx s) + a21 (xIdx s) + b9 (yIdx s) + b14 (yIdx s) + b21 (yIdx s)
  | 43 => a47 (xIdx s) + b47 (yIdx s)
  | 44 => m3 s + a34 (xIdx s) + a41 (xIdx s) + b34 (yIdx s) + b41 (yIdx s)
  | 45 => m5 s
  | 48 => a18 (xIdx s) + a27 (xIdx s) + b18 (yIdx s) + b27 (yIdx s)
  | 49 => m7 s + a45 (xIdx s) + b45 (yIdx s)
  | 50 => a57 (xIdx s) + b57 (yIdx s)
  | 51 => a52 (xIdx s) + b52 (yIdx s)
  | 53 => a10 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b10 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 54 => a50 (xIdx s) + b50 (yIdx s)
  | 55 => a4 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 56 => a60 (xIdx s) + b60 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a19 (xIdx s) + a22 (xIdx s) + a35 (xIdx s) + a42 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 63 => m13 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 4513602 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 7 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -20 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 64 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 176 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 160 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 224 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 240 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m12 s1 + m13 s2 - 50 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 4 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -1499 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 497 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 64 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 17 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -50788 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -21274 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ -128 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -18182 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -511 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 336 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -18884 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 602 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -144 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq39 : q 39 = 62) (hq47 : q 47 = 7) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 64, W i * R (q i)) ≤ 4513602 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 8 * W i * R (q i)) = 8 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 7 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -20 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_56, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-7) := by rw [Sy_12, hq23, hq47, hq59, Yf_56, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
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
  have h2d_29 : m8 (q 28) + m9 (q 57) - 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m12 (q 31) + m13 (q 63) - 50 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 4 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) - (23 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -1499 := by
    convert chainVal_zero_le_dpList xq sx0 (-1499) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq39, hq47, Xf_56, Xf_62, Xf_7]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) - (24 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2) ≤ 497 := by
    convert chainVal_zero_le_dpList xq sx1 497 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) - (96 * Sx q 28 ^ 2 + 48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7]; ring
  have hcx_3 : (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) - (96 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_4 : (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) - (48 * Sx q 18 ^ 2 + 44 * Sx q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (144 * Sx q 27 ^ 2 + 3 * Sx q 9 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList xq sx5 64 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) - (64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx6 17 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq39, hq59, Xf_63, Xf_62, Xf_0]; ring
  have hcx_7 : (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) - (80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -50788 := by
    convert chainVal_zero_le_dpList xq sx7 (-50788) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) - (96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2) ≤ -21274 := by
    convert chainVal_zero_le_dpList xq sx8 (-21274) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) - (128 * Sx q 17 ^ 2) ≤ -128 := by
    convert chainVal_zero_le_dpList xq sx9 (-128) dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) - (144 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) - (77 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ -18182 := by
    convert chainVal_zero_le_dpList yq sy0 (-18182) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq39, hq47, Yf_56, Yf_62, Yf_7]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) - (24 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2) ≤ -511 := by
    convert chainVal_zero_le_dpList yq sy1 (-511) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) - (96 * Sy q 28 ^ 2 + 48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7]; ring
  have hcy_3 : (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) - (96 * Sy q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_4 : (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) - (48 * Sy q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18]; ring
  have hcy_5 : (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (144 * Sy q 27 ^ 2 + 48 * Sy q 9 ^ 2) ≤ 336 := by
    convert chainVal_zero_le_dpList yq sy5 336 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) - (64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq39, hq59, Yf_63, Yf_62, Yf_0]; ring
  have hcy_7 : (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) - (80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ -18884 := by
    convert chainVal_zero_le_dpList yq sy7 (-18884) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) - (96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) - (128 * Sy q 17 ^ 2) ≤ 602 := by
    convert chainVal_zero_le_dpList yq sy9 602 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) - (144 * Sy q 19 ^ 2) ≤ -144 := by
    convert chainVal_zero_le_dpList yq sy10 (-144) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (m12 (q 31) + m13 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 55)) + (a5 (xq 11) + a6 (xq 35) + a7 (xq 5) + a8 (xq 17) + a9 (xq 41) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 41) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48) + a19 (xq 62)) + (a20 (xq 20) + a21 (xq 41) + a22 (xq 62) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48) + a28 (xq 55)) + (a29 (xq 17) + a30 (xq 35) + a31 (xq 53) + a32 (xq 8) + a33 (xq 26) + a34 (xq 44) + a35 (xq 62)) + (a36 (xq 26) + a37 (xq 53) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 9) + a45 (xq 49)) + (a46 (xq 21) + a47 (xq 43) + a48 (xq 10) + a49 (xq 32) + a50 (xq 54)) + (a51 (xq 25) + a52 (xq 51) + a53 (xq 12) + a54 (xq 38)) + (a55 (xq 16) + a56 (xq 33) + a57 (xq 50)) + (a58 (xq 18) + a59 (xq 37) + a60 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 55)) + (b5 (yq 11) + b6 (yq 35) + b7 (yq 5) + b8 (yq 17) + b9 (yq 41) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 41) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48) + b19 (yq 62)) + (b20 (yq 20) + b21 (yq 41) + b22 (yq 62) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48) + b28 (yq 55)) + (b29 (yq 17) + b30 (yq 35) + b31 (yq 53) + b32 (yq 8) + b33 (yq 26) + b34 (yq 44) + b35 (yq 62)) + (b36 (yq 26) + b37 (yq 53) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 9) + b45 (yq 49)) + (b46 (yq 21) + b47 (yq 43) + b48 (yq 10) + b49 (yq 32) + b50 (yq 54)) + (b51 (yq 25) + b52 (yq 51) + b53 (yq 12) + b54 (yq 38)) + (b55 (yq 16) + b56 (yq 33) + b57 (yq 50)) + (b58 (yq 18) + b59 (yq 37) + b60 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a15 (xq 6) + a23 (xq 6) + b15 (yq 6) + b23 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a32 (xq 8) + a38 (xq 8) + b32 (yq 8) + b38 (yq 8)) + (a44 (xq 9) + b44 (yq 9)) + (a48 (xq 10) + b48 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a53 (xq 12) + b53 (yq 12)) + (a13 (xq 13) + a24 (xq 13) + b13 (yq 13) + b24 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a55 (xq 16) + b55 (yq 16)) + (a8 (xq 17) + a29 (xq 17) + a39 (xq 17) + b8 (yq 17) + b29 (yq 17) + b39 (yq 17)) + (a58 (xq 18) + b58 (yq 18)) + (a43 (xq 19) + b43 (yq 19)) + (a16 (xq 20) + a20 (xq 20) + b16 (yq 20) + b20 (yq 20)) + (a46 (xq 21) + b46 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a51 (xq 25) + b51 (yq 25)) + (a33 (xq 26) + a36 (xq 26) + b33 (yq 26) + b36 (yq 26)) + (a11 (xq 27) + a25 (xq 27) + b11 (yq 27) + b25 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (m12 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a49 (xq 32) + b49 (yq 32)) + (a56 (xq 33) + b56 (yq 33)) + (a17 (xq 34) + a26 (xq 34) + b17 (yq 34) + b26 (yq 34)) + (m1 (q 35) + a6 (xq 35) + a30 (xq 35) + a40 (xq 35) + b6 (yq 35) + b30 (yq 35) + b40 (yq 35)) + 0 + (a59 (xq 37) + b59 (yq 37)) + (a54 (xq 38) + b54 (yq 38)) + 0 + 0 + (a9 (xq 41) + a14 (xq 41) + a21 (xq 41) + b9 (yq 41) + b14 (yq 41) + b21 (yq 41)) + 0 + (a47 (xq 43) + b47 (yq 43)) + (m3 (q 44) + a34 (xq 44) + a41 (xq 44) + b34 (yq 44) + b41 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a18 (xq 48) + a27 (xq 48) + b18 (yq 48) + b27 (yq 48)) + (m7 (q 49) + a45 (xq 49) + b45 (yq 49)) + (a57 (xq 50) + b57 (yq 50)) + (a52 (xq 51) + b52 (yq 51)) + 0 + (a10 (xq 53) + a31 (xq 53) + a37 (xq 53) + b10 (yq 53) + b31 (yq 53) + b37 (yq 53)) + (a50 (xq 54) + b50 (yq 54)) + (a4 (xq 55) + a12 (xq 55) + a28 (xq 55) + b4 (yq 55) + b12 (yq 55) + b28 (yq 55)) + (a60 (xq 56) + b60 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a19 (xq 62) + a22 (xq 62) + a35 (xq 62) + a42 (xq 62) + b19 (yq 62) + b22 (yq 62) + b35 (yq 62) + b42 (yq 62)) + (m13 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (7 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 160 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 224 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 240 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 50 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 23 * Sx q 32 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 24 * Sx q 12 ^ 2 + 16 * Sx q 6 ^ 2 + 96 * Sx q 28 ^ 2 + 48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2 + 96 * Sx q 21 ^ 2 + 48 * Sx q 18 ^ 2 + 44 * Sx q 9 ^ 2 + 144 * Sx q 27 ^ 2 + 3 * Sx q 9 ^ 2 + 64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 96 * Sx q 26 ^ 2 + 96 * Sx q 13 ^ 2 + 128 * Sx q 17 ^ 2 + 144 * Sx q 19 ^ 2 + 77 * Sy q 32 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 24 * Sy q 12 ^ 2 + 16 * Sy q 6 ^ 2 + 96 * Sy q 28 ^ 2 + 48 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2 + 96 * Sy q 21 ^ 2 + 48 * Sy q 18 ^ 2 + 144 * Sy q 27 ^ 2 + 48 * Sy q 9 ^ 2 + 64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 96 * Sy q 26 ^ 2 + 96 * Sy q 13 ^ 2 + 128 * Sy q 17 ^ 2 + 144 * Sy q 19 ^ 2) + 32 ≤ 8 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L4

namespace L5
private def U := f64 (f8 (-58489) (-53369) (-51769) (-44921) (-50809) (-30263) 0 (-27148)) (f8 0 (-22935) (-109584) 10502 0 0 0 0) (f8 (-50809) 0 0 75905 0 0 (-53368) 404544) (f8 (-34454) (-22167) 0 1 (-50041) 435904 (-50041) 1) (f8 0 (-71602) (-24535) 63 (-58489) (-85648) 0 (-1)) (f8 (-58489) 1 (-58489) 4144 0 (-39416) (-58489) 454720) (f8 (-49081) 1 0 5097 (-58489) 99498 1 1) (f8 (-28345) (-33145) (-58489) 555072 (-58489) (-29817) 116966 26821)
private def V := f64 (f8 0 239475 182039 157335 157335 182039 239550 0) (f8 239671 157348 116601 98169 98169 116601 157591 240094) (f8 182039 116601 83065 68729 68729 83065 116601 182039) (f8 157335 98169 68729 60537 60537 68729 98169 157335) (f8 157335 98169 68729 60537 60537 68729 98169 157335) (f8 182039 116601 83065 68729 68729 83065 116601 182039) (f8 240056 158097 116601 98169 98169 116601 158171 240295) (f8 0 240600 182039 157335 157335 182039 240431 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 39 && s.val == 15) && !(i.val == 39 && s.val == 55) && !(i.val == 39 && s.val == 62)
private def m0 := f64 (f8 0 (-9060) (-9047) (-8535) (-8535) (-9047) (-9303) 0) (f8 (-9060) (-8548) (-9060) (-20793) (-8535) (-8535) (-8791) (-9303)) (f8 (-9043) (-8531) (-29497) (-38969) (-8023) (-29497) (-15417) (-9431)) (f8 (-8535) (-20793) (-38969) (-54585) (-54585) (-8023) (-8023) (-8535)) (f8 (-8535) (-20793) (-38969) (-10071) (-10071) (-9559) (-20793) (-8535)) (f8 (-9047) (-9809) (-29497) (-38969) (-10583) (-10071) (-9559) (-9371)) (f8 (-19832) (-9297) (-9809) (-10071) (-20793) (-15417) (-9371) (-9883)) (f8 0 (-9809) (-9297) (-8535) (-8535) (-9371) (-9883) 0)
private def m1 := f64 (f8 0 9883 8952 8535 8535 9047 9809 0) (f8 9883 9371 9559 9047 9047 9559 9297 9559) (f8 9047 9559 10071 10583 10583 10321 (-13115) 9047) (f8 8535 8535 8535 9047 (-73740) 10583 (-23820) 8535) (f8 8535 (-23820) 8023 8535 (-73740) (-52748) (-23820) 8535) (f8 9047 8535 (-37900) (-52748) (-52748) 9043 8531 9043) (f8 9303 8791 8535 8535 9047 9060 8548 9060) (f8 0 9303 9047 8535 8535 9047 9060 0)
private def m2 := f64 (f8 0 3840 512 (-17566) 512 (-28446) (-58309) 0) (f8 (-58430) (-17579) (-4480) 512 512 (-1792) (-17822) (-4608)) (f8 1408 (-4480) 1408 1920 1920 2432 (-1792) (-28446)) (f8 (-17566) 128 1920 3328 (-3712) 1920 512 128) (f8 (-17566) 128 1920 (-3712) (-3712) 1920 128 (-17566)) (f8 (-28446) 1024 2432 1920 1920 2432 (-4480) (-28446)) (f8 (-58815) (-384) (-896) 512 512 1024 (-18402) (-59054)) (f8 0 (-896) (-28446) (-17566) 1920 (-28446) (-59191) 0)
private def m3 := f64 (f8 0 (-34298) (-12702) (-1920) (-512) 2304 (-34373) 0) (f8 (-34494) (-5931) (-1024) (-512) (-512) (-1024) 384 (-34917)) (f8 2688 (-1024) (-2432) (-6912) (-6912) (-2432) (-1024) (-12702)) (f8 1280 (-512) (-6912) (-16640) (-16640) (-1920) (-512) 1280) (f8 (-5918) (-512) (-6912) (-16640) (-16640) (-6912) (-512) (-5918)) (f8 1280 (-1024) (-2432) (-1920) (-1920) (-3328) 0 (-12702)) (f8 4608 384 (-1024) (-512) (-512) (-1024) (-2432) (-35118)) (f8 0 4608 (-12702) (-5918) 896 (-12702) (-35255) 0)
private def m4 := f64 (f8 0 542 (-6528) (-1280) 0 (-738) (-25127) 0) (f8 (-25248) (-1293) 542 (-482) 1280 542 (-738) (-25671)) (f8 (-738) 542 1822 (-9954) 5120 (-4834) 542 (-6528)) (f8 (-1280) (-482) 542 1822 (-21218) 0 (-482) (-1280)) (f8 (-1280) 0 (-9954) (-21218) (-21218) (-9954) 0 0) (f8 (-738) 542 1822 (-9954) (-9954) (-4834) 542 (-738)) (f8 (-25633) (-738) 542 (-482) (-482) 542 (-2117) (-25873)) (f8 0 (-2018) (-6528) 0 (-1280) (-738) 542 0)
private def m5 := f64 (f8 0 7785 9065 9607 7145 9065 10345 0) (f8 10345 9065 7785 8809 8809 (-3193) 9065 10345) (f8 9065 (-5356) (-24825) 10089 (-37113) 6505 7785 9065) (f8 6889 (-13804) 9607 (-55545) (-55801) (-37369) (-13561) 9607) (f8 9607 (-13548) (-37113) (-55289) (-55545) 7785 (-13305) 9607) (f8 9065 7785 4487 (-36857) 4487 6505 (-5113) 9065) (f8 10345 9065 (-2612) 4487 5767 7785 9065 6558) (f8 0 10345 9065 8327 9607 9065 3921 0)
private def m6 := f64 (f8 0 39 19 0 (-19) (-26) (-32) 0) (f8 39 45 26 6 (-13) (-19) (-39) (-45)) (f8 32 26 6 0 (-6) (-13) (-32) (-39)) (f8 13 19 0 (-6) 0 (-6) (-13) (-19)) (f8 6 0 (-6) (-13) (-6) 0 (-12636) 0) (f8 (-26) (-32) (-26) (-33895) 0 (-21084) 13 6) (f8 (-45) (-52) (-45) (-26) (-6) 13 32 26) (f8 0 (-58) (-52) (-32) (-13) 6 26 0)
private def m7 := f64 (f8 0 (-26) (-19) 0 19 39 58 0) (f8 (-26) (-32) (-26) (-45591) 13 32 26 19) (f8 (-19) (-26) (-19) 0 6 13 6 0) (f8 0 (-6) 0 6 13 (-66879) (-13) (-6)) (f8 (-11440) 13 6 (-101710) 6 (-13) (-19) (-26)) (f8 26 19 13 6 (-13) (-32) (-39) (-32)) (f8 45 26 19 0 (-19) (-39) (-45) (-39)) (f8 0 32 26 6 (-13) (-32) (-39) 0)
private def m8 := f64 (f8 0 (-47354) (-20638) (-11294) (-11294) 2560 768 0) (f8 4352 (-11307) (-1280) 1792 1792 768 (-11550) 768) (f8 2560 (-1280) 1536 3584 512 1536 (-1280) (-20638)) (f8 768 1792 512 4096 5120 3328 1792 (-11294)) (f8 0 1792 512 2304 (-6656) 3584 1792 (-11294)) (f8 (-1792) 0 1536 512 3584 1792 0 (-20638)) (f8 (-47935) (-1792) 0 1792 1792 0 (-1792) (-48174)) (f8 0 0 (-20638) (-11294) (-11294) (-20638) 0 0)
private def m9 := f64 (f8 0 (-26362) 1792 0 0 1792 (-26437) 0) (f8 (-26558) 1792 0 (-1792) (-1792) (-768) 1792 3584) (f8 1792 0 (-6144) (-11264) (-11264) (-1536) 0 1792) (f8 (-2590) (-1792) (-3584) (-22528) (-22528) (-512) (-1792) 0) (f8 0 (-1792) (-11264) (-22528) (-22528) (-2304) (-1792) (-768)) (f8 (-7838) 0 (-1536) (-3328) (-11264) (-6144) (-768) (-2560)) (f8 (-26943) 1024 (-768) (-1792) (-1792) 0 (-3426) (-4352)) (f8 0 (-27487) (-2560) (-2590) (-2590) 1792 (-768) 0)
private def m10 := f64 (f8 0 (-42618) (-1024) (-8094) (-8094) (-384) (-42693) 0) (f8 (-42814) (-8107) 896 3456 3456 1536 (-8350) 2718) (f8 (-16926) 896 2816 1152 1152 2688 1920 (-16926)) (f8 1536 3456 5376 11136 (-6528) 4608 3456 2718) (f8 (-8094) 3456 1152 6656 (-6528) 5376 3456 1536) (f8 (-16926) 896 2816 4736 5376 3840 1920 (-16926)) (f8 896 (-1024) 896 3456 3456 1920 (-8930) 1920) (f8 0 0 (-16926) 1536 1536 (-16926) (-1920) 0)
private def m11 := f64 (f8 0 1920 0 (-1536) (-1536) 384 0 0) (f8 (-1920) 0 (-1920) (-3456) (-3456) (-1920) 1024 (-25573)) (f8 (-7454) (-1920) (-3840) (-13952) (-4736) (-2816) (-1920) (-7454)) (f8 (-1536) (-3456) (-13952) (-4736) (-25728) (-7296) (-3456) (-1536)) (f8 (-2718) (-3456) (-13952) (-25728) (-25728) (-13952) (-3456) (-1536)) (f8 (-798) (-1920) (-2688) (-13952) (-13952) (-8320) (-1920) 0) (f8 (-2718) (-3480) (-1920) (-3456) (-3456) (-1536) 1024 0) (f8 0 1122 384 (-2718) (-1536) 384 2944 0)
private def m12 := f64 (f8 0 25461 25384 25461 25390 25312 25390 0) (f8 25772 25539 25461 25539 (-4586) 25390 25467 25694) (f8 25694 25617 25539 25617 25539 25617 25694 25772) (f8 25617 25694 25617 25539 (-52584) 25539 25617 25694) (f8 25539 25617 25694 (-53444) 25539 (-32889) 25694 25617) (f8 25461 5128 25617 25849 25772 25694 25617 25539) (f8 25539 25617 25694 25772 25849 25772 25539 25461) (f8 0 25694 25921 25849 25772 25849 25617 0)
private def m13 := f64 (f8 0 (-78) (-155) (-78) (-155) (-227) (-149) 0) (f8 233 0 (-78) (-155) (-78) (-149) (-72) 155) (f8 155 78 0 (-78) (-155) (-44228) 155 233) (f8 78 (-29668) 78 0 (-78) 0 78 155) (f8 0 78 155 233 155 78 0 78) (f8 (-78) 0 78 (-58481) 78 155 78 0) (f8 0 78 155 233 (-26252) 233 0 (-78)) (f8 0 155 382 305 233 311 78 0)
private def a0 := f8 521 (-229) 136 (-615) 0 369 (-382) (-16)
private def a1 := f8 (-832) (-1583) (-1217) (-1968) (-5030) (-984) (-1735) (-1369)
private def a2 := f8 1964 848 366 (-1588) (-1233) (-1716) (-2832) (-3314)
private def a3 := f8 (-3877) (-3848) (-3818) (-3562) (-3419) (-3818) (-3848) (-3634)
private def a4 := f8 7339 7160 6981 7124 0 7296 7439 7582
private def a5 := f8 0 30 (-8919) (-17661) (-17592) (-43) 213 243
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,91,a1⟩,⟨15,(-7),128,a2⟩,⟨7,7,0,a3⟩,⟨39,0,0,a4⟩,⟨55,0,64,a5⟩]
private def a6 := f8 2347 957 0 (-626) (-562) 0 382 1711
private def a7 := f8 1263 (-128) (-10118) (-1711) (-1647) (-1076) 64 626
private def a8 := f8 (-385) (-257) (-193) (-385) (-321) (-193) (-129) (-248)
private def a9 := f8 32113 32154 32210 30073 32241 32305 32433 32561
private def a10 := f8 (-32497) (-32369) (-32400) (-32424) (-32369) (-32305) (-32177) (-32049)
private def a11 := f8 0 (-25) (-56) (-11234) 64 (-4480) 320 295
private def sx1 : List ChainStep := [⟨11,(-7),0,a6⟩,⟨35,0,63,a7⟩,⟨5,7,0,a8⟩,⟨17,0,0,a9⟩,⟨41,0,0,a10⟩,⟨53,0,32,a11⟩]
private def a12 := f8 356 0 (-69) (-158) (-227) (-316) (-385) (-769)
private def a13 := f8 0 (-384) (-453) (-542) (-611) (-700) (-769) (-1125)
private def a14 := f8 1 385 769 1153 1011 174 (-210) (-594)
private def a15 := f8 979 595 (-242) (-18498) (-1010) (-626) 0 384
private def a16 := f8 384 384 384 384 384 384 384 384
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a12⟩,⟨55,0,192,a13⟩,⟨13,0,0,a14⟩,⟨41,0,96,a15⟩,⟨6,0,0,a16⟩,⟨20,0,0,a17⟩,⟨34,0,0,a18⟩,⟨48,0,0,a19⟩,⟨62,0,96,a20⟩]
private def a21 := f8 (-535) (-1903) (-3276) (-3660) (-3660) (-3276) (-1740) (-535)
private def a22 := f8 4447 3074 1538 535 (-17010) 1740 3276 3660
private def a23 := f8 5413 4409 1536 0 0 1536 4207 4626
private def a24 := f8 (-134137) (-134137) (-134137) (-134137) (-134137) (-134137) (-134137) (-134137)
private def a25 := f8 96587 96587 96587 96587 96587 96587 96587 96587
private def a26 := f8 32329 32329 32329 32329 32329 32329 32329 32329
private def a27 := f8 0 0 0 0 0 0 (-762) 0
private def a28 := f8 0 0 0 0 0 0 0 0
private def a29 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a21⟩,⟨41,0,0,a22⟩,⟨62,0,192,a23⟩,⟨6,0,0,a24⟩,⟨13,0,0,a25⟩,⟨27,0,0,a26⟩,⟨34,0,0,a27⟩,⟨48,0,0,a28⟩,⟨55,0,0,a29⟩]
private def a30 := f8 (-76321) (-77384) (-78247) (-79310) (-80170) (-78342) (-77574) (-76769)
private def a31 := f8 78672 77812 76749 75886 74823 76651 77419 78247
private def a32 := f8 (-33792) (-34835) (-35718) (-36581) (-36581) (-35813) (-34984) (-34220)
private def a33 := f8 34656 34656 34656 34561 34561 34656 34656 34609
private def a34 := f8 0 0 (-47) (-95) (-95) (-95) 0 (-95)
private def a35 := f8 0 0 (-47) (-95) (-95) (-95) 0 (-95)
private def a36 := f8 191 96 96 (-672) (-672) 96 96 96
private def sx4 : List ChainStep := [⟨17,0,0,a30⟩,⟨35,0,0,a31⟩,⟨53,0,96,a32⟩,⟨8,0,0,a33⟩,⟨26,0,0,a34⟩,⟨44,0,0,a35⟩,⟨62,0,96,a36⟩]
private def a37 := f8 (-2603) (-1458) (-312) 19 0 (-1146) (-2109) (-3255)
private def a38 := f8 1146 0 (-964) (-2109) (-2129) (-1797) (-652) 494
private def a39 := f8 0 0 0 0 0 0 0 0
private def a40 := f8 (-9590) (-12026) (-9590) (-9590) (-9590) (-9590) (-12695) (-9590)
private def a41 := f8 0 0 0 0 0 0 0 0
private def a42 := f8 11700 11700 11700 11700 11700 11700 11700 11700
private def a43 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a37⟩,⟨53,0,286,a38⟩,⟨8,0,0,a39⟩,⟨17,0,0,a40⟩,⟨35,0,0,a41⟩,⟨44,0,0,a42⟩,⟨62,0,0,a43⟩]
private def a44 := f8 (-48152) (-48408) (-50200) (-51480) (-51480) (-50200) (-48920) (-48152)
private def a45 := f8 54168 51096 49107 48024 48024 48792 50072 51352
private def a46 := f8 0 0 (-256) 0 0 (-256) 0 0
private def a47 := f8 2176 0 1920 2176 1920 1920 (-581) 2176
private def sx6 : List ChainStep := [⟨19,(-7),0,a44⟩,⟨39,0,128,a45⟩,⟨9,7,0,a46⟩,⟨49,0,64,a47⟩]
private def a48 := f8 762 749 (-1000) 749 749 109 0 762
private def a49 := f8 (-3322) (-3335) (-2669) (-3309) (-3309) (-2669) (-3309) (-3322)
private def a50 := f8 34297 34297 34297 34041 34297 34297 34297 34297
private def a51 := f8 (-31737) (-31737) (-31737) (-32535) (-31737) (-31737) (-31737) (-31737)
private def a52 := f8 160 160 (-322) 160 160 160 (-421) 160
private def sx7 : List ChainStep := [⟨21,0,0,a48⟩,⟨43,0,160,a49⟩,⟨10,0,0,a50⟩,⟨32,0,0,a51⟩,⟨54,0,160,a52⟩]
private def a53 := f8 (-1536) (-781) (-3042) 0 0 (-3042) (-768) (-1536)
private def a54 := f8 (-1536) (-2445) (-2304) (-3200) (-3072) (-2304) (-3194) (-1536)
private def a55 := f8 (-50809) (-50809) (-50809) (-50809) (-50809) (-50809) (-50809) (-50809)
private def a56 := f8 (-32855) (-32825) (-32825) (-32825) (-32825) (-32825) (-32825) (-32855)
private def sx8 : List ChainStep := [⟨25,0,0,a53⟩,⟨51,0,192,a54⟩,⟨12,0,0,a55⟩,⟨38,0,192,a56⟩]
private def a57 := f8 (-768) (-768) 0 0 0 0 (-768) 0
private def a58 := f8 256 256 256 256 256 256 256 256
private def a59 := f8 (-30) 0 0 (-1280) (-1280) 0 0 (-30)
private def sx9 : List ChainStep := [⟨16,0,0,a57⟩,⟨33,0,0,a58⟩,⟨50,0,256,a59⟩]
private def a60 := f8 (-49081) (-49081) (-49081) (-49081) (-49081) (-49081) (-49081) (-49081)
private def a61 := f8 49081 49081 49081 48313 49081 49081 49081 49081
private def a62 := f8 288 288 62 288 288 62 288 288
private def sx10 : List ChainStep := [⟨18,0,0,a60⟩,⟨37,0,0,a61⟩,⟨56,0,288,a62⟩]
private def b0 := f8 3 (-242) (-72) 75 (-170) 0 (-245) (-75)
private def b1 := f8 75 (-170) 0 (-245) (-3819) 72 (-173) (-3)
private def b2 := f8 (-2147) (-1665) (-548) (-231) 251 (-548) (-1348) (-2147)
private def b3 := f8 1678 1648 1618 1691 1691 1435 1405 1375
private def b4 := f8 222 243 (-4428) (-43) (-72) (-72) 0 (-328)
private def b5 := f8 70771 70741 62148 52991 53151 62143 70498 70469
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,236,b1⟩,⟨15,7,128,b2⟩,⟨7,(-7),0,b3⟩,⟨39,0,0,b4⟩,⟨55,0,64,b5⟩]
private def b6 := f8 2653 1583 634 0 64 634 (-1050) 2339
private def b7 := f8 314 (-756) (-1705) (-2339) (-2275) (-1705) (-628) 0
private def b8 := f8 (-286) (-193) (-129) (-257) (-193) (-129) (-193) (-193)
private def b9 := f8 (-401) (-337) (-273) (-1688) (-337) (-273) (-1164) (-145)
private def b10 := f8 273 337 209 273 337 401 465 505
private def b11 := f8 (-64) (-168) (-296) (-256) (-384) (-256) 128 0
private def sy1 : List ChainStep := [⟨11,(-7),0,b6⟩,⟨35,0,63,b7⟩,⟨5,7,0,b8⟩,⟨17,0,0,b9⟩,⟨41,0,0,b10⟩,⟨53,0,32,b11⟩]
private def b12 := f8 320 160 0 324 164 4 328 81
private def b13 := f8 152 (-8) (-168) 156 (-4) (-164) 160 0
private def b14 := f8 (-115727) (-115119) (-114735) (-114127) (-114127) (-115055) (-115348) (-115732)
private def b15 := f8 115412 115028 105950 113492 113807 114191 114799 115183
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 0 0 0 0
private def b20 := f8 96 96 96 96 96 96 96 96
private def sy2 : List ChainStep := [⟨27,0,0,b12⟩,⟨55,0,192,b13⟩,⟨13,0,0,b14⟩,⟨41,0,96,b15⟩,⟨6,0,0,b16⟩,⟨20,0,0,b17⟩,⟨34,0,0,b18⟩,⟨48,0,0,b19⟩,⟨62,0,96,b20⟩]
private def b21 := f8 3125 2439 384 0 0 555 2091 3125
private def b22 := f8 (-4608) (-5721) (-7776) (-8160) (-25874) (-7179) (-5643) (-5035)
private def b23 := f8 (-79445) (-80348) (-81963) (-83499) (-83499) (-81963) (-80427) (-79872)
private def b24 := f8 84672 84672 84672 84672 84672 84672 84672 84672
private def b25 := f8 0 0 0 0 0 0 0 0
private def b26 := f8 0 0 0 0 0 0 0 0
private def b27 := f8 0 0 0 0 0 (-1000) 0 0
private def b28 := f8 0 0 0 0 0 0 0 0
private def b29 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b21⟩,⟨41,0,0,b22⟩,⟨62,0,192,b23⟩,⟨6,0,0,b24⟩,⟨13,0,0,b25⟩,⟨27,0,0,b26⟩,⟨34,0,0,b27⟩,⟨48,0,0,b28⟩,⟨55,0,0,b29⟩]
private def b30 := f8 1957 308 0 (-1785) (-892) 0 892 1697
private def b31 := f8 1957 967 (-8632) (-1586) (-17912) 0 1004 1896
private def b32 := f8 (-1032) (-1800) (-3336) (-4104) (-4104) (-3336) (-2097) (-1093)
private def b33 := f8 (-2747) 0 0 0 0 0 0 0
private def b34 := f8 (-8894) (-8894) (-8894) (-8894) (-10367) (-8894) (-8894) (-8894)
private def b35 := f8 8894 8894 8894 8894 8894 8894 8894 8894
private def b36 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,0,0,b30⟩,⟨35,0,0,b31⟩,⟨53,0,96,b32⟩,⟨8,0,0,b33⟩,⟨26,0,0,b34⟩,⟨44,0,0,b35⟩,⟨62,0,0,b36⟩]
private def b37 := f8 (-1126) 159 1304 4741 3595 1146 0 (-1146)
private def b38 := f8 (-2450) (-3595) (-6045) (-7191) (-8336) (-7191) (-3754) (-2609)
private def b39 := f8 (-70748) (-70745) (-70745) (-70745) (-70745) (-70745) (-70745) (-70745)
private def b40 := f8 74337 74337 74337 74337 74337 74337 74337 74340
private def b41 := f8 (-4) (-4) (-4) (-4) (-4) (-4) 0 0
private def b42 := f8 0 0 0 0 0 0 0 4
private def b43 := f8 0 0 0 0 0 0 4 4
private def sy5 : List ChainStep := [⟨26,0,0,b37⟩,⟨53,0,286,b38⟩,⟨8,0,0,b39⟩,⟨17,0,0,b40⟩,⟨35,0,0,b41⟩,⟨44,0,0,b42⟩,⟨62,0,96,b43⟩]
private def b44 := f8 2662 3686 1382 (-896) (-1920) (-1920) (-896) 128
private def b45 := f8 5606 3328 1024 0 0 1024 2048 (-230)
private def b46 := f8 0 0 (-2274) 0 0 (-256) (-256) 0
private def b47 := f8 0 (-13) (-256) (-512) (-256) (-256) (-256) 0
private def sy6 : List ChainStep := [⟨19,(-7),0,b44⟩,⟨39,0,128,b45⟩,⟨9,7,0,b46⟩,⟨49,0,64,b47⟩]
private def b48 := f8 (-25284) (-25297) (-26297) (-25297) (-25297) (-25937) (-25297) (-25284)
private def b49 := f8 230 243 883 243 243 883 0 230
private def b50 := f8 25054 25054 25054 25054 25054 25054 25054 25054
private def b51 := f8 0 0 0 (-798) 0 0 0 0
private def b52 := f8 (-27895) (-27895) (-28052) (-27895) (-27895) (-28052) (-28151) (-27895)
private def sy7 : List ChainStep := [⟨21,0,0,b48⟩,⟨43,0,160,b49⟩,⟨10,0,0,b50⟩,⟨32,0,0,b51⟩,⟨54,0,160,b52⟩]
private def b53 := f8 (-768) 0 0 768 768 0 0 (-768)
private def b54 := f8 768 0 0 (-768) (-896) 0 0 768
private def b55 := f8 0 0 0 0 0 0 0 (-2304)
private def b56 := f8 (-1310) 0 0 (-1280) (-1280) 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b53⟩,⟨51,0,192,b54⟩,⟨12,0,0,b55⟩,⟨38,0,192,b56⟩]
private def b57 := f8 0 0 0 0 0 0 0 0
private def b58 := f8 33081 33081 33081 33081 33081 33081 33081 29211
private def b59 := f8 (-32855) (-32825) (-32825) (-34105) (-34105) (-32825) (-32825) (-32825)
private def sy9 : List ChainStep := [⟨16,0,0,b57⟩,⟨33,0,0,b58⟩,⟨50,0,256,b59⟩]
private def b60 := f8 (-13854) 0 0 0 0 0 0 0
private def b61 := f8 0 1566 1566 1566 1566 1566 1566 0
private def b62 := f8 (-1278) (-1278) (-1504) (-1278) (-1278) (-1278) (-1278) (-1278)
private def sy10 : List ChainStep := [⟨18,0,0,b60⟩,⟨37,0,0,b61⟩,⟨56,0,288,b62⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a8 (xIdx s) + b8 (yIdx s)
  | 6 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a33 (xIdx s) + a39 (xIdx s) + b33 (yIdx s) + b39 (yIdx s)
  | 9 => a46 (xIdx s) + b46 (yIdx s)
  | 10 => a50 (xIdx s) + b50 (yIdx s)
  | 11 => a6 (xIdx s) + b6 (yIdx s)
  | 12 => a55 (xIdx s) + b55 (yIdx s)
  | 13 => a14 (xIdx s) + a25 (xIdx s) + b14 (yIdx s) + b25 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a57 (xIdx s) + b57 (yIdx s)
  | 17 => a9 (xIdx s) + a30 (xIdx s) + a40 (xIdx s) + b9 (yIdx s) + b30 (yIdx s) + b40 (yIdx s)
  | 18 => a60 (xIdx s) + b60 (yIdx s)
  | 19 => a44 (xIdx s) + b44 (yIdx s)
  | 20 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 21 => a48 (xIdx s) + b48 (yIdx s)
  | 22 => m2 s
  | 24 => m4 s
  | 25 => a53 (xIdx s) + b53 (yIdx s)
  | 26 => m6 s + a34 (xIdx s) + a37 (xIdx s) + b34 (yIdx s) + b37 (yIdx s)
  | 27 => a12 (xIdx s) + a26 (xIdx s) + b12 (yIdx s) + b26 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => m12 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a51 (xIdx s) + b51 (yIdx s)
  | 33 => a58 (xIdx s) + b58 (yIdx s)
  | 34 => a18 (xIdx s) + a27 (xIdx s) + b18 (yIdx s) + b27 (yIdx s)
  | 35 => a7 (xIdx s) + a31 (xIdx s) + a41 (xIdx s) + b7 (yIdx s) + b31 (yIdx s) + b41 (yIdx s)
  | 37 => a61 (xIdx s) + b61 (yIdx s)
  | 38 => a56 (xIdx s) + b56 (yIdx s)
  | 39 => a4 (xIdx s) + a45 (xIdx s) + b4 (yIdx s) + b45 (yIdx s)
  | 41 => a10 (xIdx s) + a15 (xIdx s) + a22 (xIdx s) + b10 (yIdx s) + b15 (yIdx s) + b22 (yIdx s)
  | 43 => a49 (xIdx s) + b49 (yIdx s)
  | 44 => m1 s + a35 (xIdx s) + a42 (xIdx s) + b35 (yIdx s) + b42 (yIdx s)
  | 45 => m3 s
  | 48 => a19 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b28 (yIdx s)
  | 49 => m5 s + a47 (xIdx s) + b47 (yIdx s)
  | 50 => a59 (xIdx s) + b59 (yIdx s)
  | 51 => a54 (xIdx s) + b54 (yIdx s)
  | 53 => m7 s + a11 (xIdx s) + a32 (xIdx s) + a38 (xIdx s) + b11 (yIdx s) + b32 (yIdx s) + b38 (yIdx s)
  | 54 => a52 (xIdx s) + b52 (yIdx s)
  | 55 => a5 (xIdx s) + a13 (xIdx s) + a29 (xIdx s) + b5 (yIdx s) + b13 (yIdx s) + b29 (yIdx s)
  | 56 => a62 (xIdx s) + b62 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a20 (xIdx s) + a23 (xIdx s) + a36 (xIdx s) + a43 (xIdx s) + b20 (yIdx s) + b23 (yIdx s) + b36 (yIdx s) + b43 (yIdx s)
  | 63 => m13 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 8816833 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 128 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 352 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m4 s1 + m5 s2 - 320 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 8327 := by decide +kernel
private lemma b2_27_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 26 s1 = true → okP 53 s2 = true → m6 s1 + m7 s2 - 1 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 24 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 448 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 480 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m12 s1 + m13 s2 - 19 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 25703 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -450 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 14 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -96 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 1920 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -86706 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 69973 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 7 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -89 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -28055 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 56) (hq29 : q 29 = 63) (hq47 : q 47 = 7) (hq59 : q 59 = 0) (hne_39_15 : q 39 ≠ 15) (hne_39_55 : q 39 ≠ 55) (hne_39_62 : q 39 ≠ 62) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, and_assoc]
    exact ⟨(if h : i = 39 then Or.inr (fun e => hne_39_15 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 39 then Or.inr (fun e => hne_39_55 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 39 then Or.inr (fun e => hne_39_62 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 64, W i * R (q i)) ≤ 8816833 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 16 * W i * R (q i)) = 16 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m2 (q 22) + m3 (q 45) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m4 (q 24) + m5 (q 49) - 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 8327 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m6 (q 26) + m7 (q 53) - 1 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ 24 := by
    have hb := b2_27_ok (q 26) (q 53) (fun e => (by decide : (26 : Fin 64) ≠ 53) (q.injective e)) (hokS 26 (by decide)) (hokS 53 (by decide)) (hokP 26) (hokP 53)
    have hsx : Sx q 27 = X (q 26) + X (q 53) + 0 := by rw [Sx_27]; try ring
    have hsy : Sy q 27 = Y (q 26) + Y (q 53) + 0 := by rw [Sy_27]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m8 (q 28) + m9 (q 57) - 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m12 (q 31) + m13 (q 63) - 19 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 25703 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) - (91 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ -450 := by
    convert chainVal_zero_le_dpList xq sx0 (-450) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, Xf_56, Xf_7]; ring
  have hcx_1 : (a6 (xq 11) + a7 (xq 35) + a8 (xq 5) + a9 (xq 17) + a10 (xq 41) + a11 (xq 53)) - (63 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx1 14 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq47, hq59, Xf_56, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 27) + a13 (xq 55) + a14 (xq 13) + a15 (xq 41) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) - (192 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList xq sx2 (-96) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7]; ring
  have hcx_3 : (a21 (xq 20) + a22 (xq 41) + a23 (xq 62) + a24 (xq 6) + a25 (xq 13) + a26 (xq 27) + a27 (xq 34) + a28 (xq 48) + a29 (xq 55)) - (192 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_4 : (a30 (xq 17) + a31 (xq 35) + a32 (xq 53) + a33 (xq 8) + a34 (xq 26) + a35 (xq 44) + a36 (xq 62)) - (96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a37 (xq 26) + a38 (xq 53) + a39 (xq 8) + a40 (xq 17) + a41 (xq 35) + a42 (xq 44) + a43 (xq 62)) - (286 * Sx q 27 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx5 3 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27]; ring
  have hcx_6 : (a44 (xq 19) + a45 (xq 39) + a46 (xq 9) + a47 (xq 49)) - (128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ 1920 := by
    convert chainVal_zero_le_dpList xq sx6 1920 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a48 (xq 21) + a49 (xq 43) + a50 (xq 10) + a51 (xq 32) + a52 (xq 54)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a53 (xq 25) + a54 (xq 51) + a55 (xq 12) + a56 (xq 38)) - (192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2) ≤ -86706 := by
    convert chainVal_zero_le_dpList xq sx8 (-86706) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a57 (xq 16) + a58 (xq 33) + a59 (xq 50)) - (256 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a60 (xq 18) + a61 (xq 37) + a62 (xq 56)) - (288 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) - (236 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 69973 := by
    convert chainVal_zero_le_dpList yq sy0 69973 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, Yf_56, Yf_7]; ring
  have hcy_1 : (b6 (yq 11) + b7 (yq 35) + b8 (yq 5) + b9 (yq 17) + b10 (yq 41) + b11 (yq 53)) - (63 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy1 7 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq47, hq59, Yf_56, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 27) + b13 (yq 55) + b14 (yq 13) + b15 (yq 41) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) - (192 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7]; ring
  have hcy_3 : (b21 (yq 20) + b22 (yq 41) + b23 (yq 62) + b24 (yq 6) + b25 (yq 13) + b26 (yq 27) + b27 (yq 34) + b28 (yq 48) + b29 (yq 55)) - (192 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_4 : (b30 (yq 17) + b31 (yq 35) + b32 (yq 53) + b33 (yq 8) + b34 (yq 26) + b35 (yq 44) + b36 (yq 62)) - (96 * Sy q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18]; ring
  have hcy_5 : (b37 (yq 26) + b38 (yq 53) + b39 (yq 8) + b40 (yq 17) + b41 (yq 35) + b42 (yq 44) + b43 (yq 62)) - (286 * Sy q 27 ^ 2 + 96 * Sy q 9 ^ 2) ≤ -89 := by
    convert chainVal_zero_le_dpList yq sy5 (-89) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b44 (yq 19) + b45 (yq 39) + b46 (yq 9) + b47 (yq 49)) - (128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b48 (yq 21) + b49 (yq 43) + b50 (yq 10) + b51 (yq 32) + b52 (yq 54)) - (160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ -28055 := by
    convert chainVal_zero_le_dpList yq sy7 (-28055) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b53 (yq 25) + b54 (yq 51) + b55 (yq 12) + b56 (yq 38)) - (192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b57 (yq 16) + b58 (yq 33) + b59 (yq 50)) - (256 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b60 (yq 18) + b61 (yq 37) + b62 (yq 56)) - (288 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_56, Xf_7, Yf_56, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 24) + m5 (q 49)) + (m6 (q 26) + m7 (q 53)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (m12 (q 31) + m13 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) + (a6 (xq 11) + a7 (xq 35) + a8 (xq 5) + a9 (xq 17) + a10 (xq 41) + a11 (xq 53)) + (a12 (xq 27) + a13 (xq 55) + a14 (xq 13) + a15 (xq 41) + a16 (xq 6) + a17 (xq 20) + a18 (xq 34) + a19 (xq 48) + a20 (xq 62)) + (a21 (xq 20) + a22 (xq 41) + a23 (xq 62) + a24 (xq 6) + a25 (xq 13) + a26 (xq 27) + a27 (xq 34) + a28 (xq 48) + a29 (xq 55)) + (a30 (xq 17) + a31 (xq 35) + a32 (xq 53) + a33 (xq 8) + a34 (xq 26) + a35 (xq 44) + a36 (xq 62)) + (a37 (xq 26) + a38 (xq 53) + a39 (xq 8) + a40 (xq 17) + a41 (xq 35) + a42 (xq 44) + a43 (xq 62)) + (a44 (xq 19) + a45 (xq 39) + a46 (xq 9) + a47 (xq 49)) + (a48 (xq 21) + a49 (xq 43) + a50 (xq 10) + a51 (xq 32) + a52 (xq 54)) + (a53 (xq 25) + a54 (xq 51) + a55 (xq 12) + a56 (xq 38)) + (a57 (xq 16) + a58 (xq 33) + a59 (xq 50)) + (a60 (xq 18) + a61 (xq 37) + a62 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) + (b6 (yq 11) + b7 (yq 35) + b8 (yq 5) + b9 (yq 17) + b10 (yq 41) + b11 (yq 53)) + (b12 (yq 27) + b13 (yq 55) + b14 (yq 13) + b15 (yq 41) + b16 (yq 6) + b17 (yq 20) + b18 (yq 34) + b19 (yq 48) + b20 (yq 62)) + (b21 (yq 20) + b22 (yq 41) + b23 (yq 62) + b24 (yq 6) + b25 (yq 13) + b26 (yq 27) + b27 (yq 34) + b28 (yq 48) + b29 (yq 55)) + (b30 (yq 17) + b31 (yq 35) + b32 (yq 53) + b33 (yq 8) + b34 (yq 26) + b35 (yq 44) + b36 (yq 62)) + (b37 (yq 26) + b38 (yq 53) + b39 (yq 8) + b40 (yq 17) + b41 (yq 35) + b42 (yq 44) + b43 (yq 62)) + (b44 (yq 19) + b45 (yq 39) + b46 (yq 9) + b47 (yq 49)) + (b48 (yq 21) + b49 (yq 43) + b50 (yq 10) + b51 (yq 32) + b52 (yq 54)) + (b53 (yq 25) + b54 (yq 51) + b55 (yq 12) + b56 (yq 38)) + (b57 (yq 16) + b58 (yq 33) + b59 (yq 50)) + (b60 (yq 18) + b61 (yq 37) + b62 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a8 (xq 5) + b8 (yq 5)) + (a16 (xq 6) + a24 (xq 6) + b16 (yq 6) + b24 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a33 (xq 8) + a39 (xq 8) + b33 (yq 8) + b39 (yq 8)) + (a46 (xq 9) + b46 (yq 9)) + (a50 (xq 10) + b50 (yq 10)) + (a6 (xq 11) + b6 (yq 11)) + (a55 (xq 12) + b55 (yq 12)) + (a14 (xq 13) + a25 (xq 13) + b14 (yq 13) + b25 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a57 (xq 16) + b57 (yq 16)) + (a9 (xq 17) + a30 (xq 17) + a40 (xq 17) + b9 (yq 17) + b30 (yq 17) + b40 (yq 17)) + (a60 (xq 18) + b60 (yq 18)) + (a44 (xq 19) + b44 (yq 19)) + (a17 (xq 20) + a21 (xq 20) + b17 (yq 20) + b21 (yq 20)) + (a48 (xq 21) + b48 (yq 21)) + (m2 (q 22)) + 0 + (m4 (q 24)) + (a53 (xq 25) + b53 (yq 25)) + (m6 (q 26) + a34 (xq 26) + a37 (xq 26) + b34 (yq 26) + b37 (yq 26)) + (a12 (xq 27) + a26 (xq 27) + b12 (yq 27) + b26 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (m12 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a51 (xq 32) + b51 (yq 32)) + (a58 (xq 33) + b58 (yq 33)) + (a18 (xq 34) + a27 (xq 34) + b18 (yq 34) + b27 (yq 34)) + (a7 (xq 35) + a31 (xq 35) + a41 (xq 35) + b7 (yq 35) + b31 (yq 35) + b41 (yq 35)) + 0 + (a61 (xq 37) + b61 (yq 37)) + (a56 (xq 38) + b56 (yq 38)) + (a4 (xq 39) + a45 (xq 39) + b4 (yq 39) + b45 (yq 39)) + 0 + (a10 (xq 41) + a15 (xq 41) + a22 (xq 41) + b10 (yq 41) + b15 (yq 41) + b22 (yq 41)) + 0 + (a49 (xq 43) + b49 (yq 43)) + (m1 (q 44) + a35 (xq 44) + a42 (xq 44) + b35 (yq 44) + b42 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a19 (xq 48) + a28 (xq 48) + b19 (yq 48) + b28 (yq 48)) + (m5 (q 49) + a47 (xq 49) + b47 (yq 49)) + (a59 (xq 50) + b59 (yq 50)) + (a54 (xq 51) + b54 (yq 51)) + 0 + (m7 (q 53) + a11 (xq 53) + a32 (xq 53) + a38 (xq 53) + b11 (yq 53) + b32 (yq 53) + b38 (yq 53)) + (a52 (xq 54) + b52 (yq 54)) + (a5 (xq 55) + a13 (xq 55) + a29 (xq 55) + b5 (yq 55) + b13 (yq 55) + b29 (yq 55)) + (a62 (xq 56) + b62 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a20 (xq 62) + a23 (xq 62) + a36 (xq 62) + a43 (xq 62) + b20 (yq 62) + b23 (yq 62) + b36 (yq 62) + b43 (yq 62)) + (m13 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 1 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 19 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 91 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 63 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2 + 192 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2 + 192 * Sx q 21 ^ 2 + 96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2 + 286 * Sx q 27 ^ 2 + 128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2 + 256 * Sx q 17 ^ 2 + 288 * Sx q 19 ^ 2 + 236 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 63 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2 + 192 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2 + 192 * Sy q 21 ^ 2 + 96 * Sy q 18 ^ 2 + 286 * Sy q 27 ^ 2 + 96 * Sy q 9 ^ 2 + 128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2 + 256 * Sy q 17 ^ 2 + 288 * Sy q 19 ^ 2) + 64 ≤ 16 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_25, h2d_27, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L5

theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro q h59 h29 h47 h23
  dsimp only
  rw [obj_eq_target q]
  by_cases hb_39_15 : q 39 = 15
  ·
    by_cases hb_55_57 : q 55 = 57
    ·
      exact L0.bound q h23 h29 hb_39_15 h47 hb_55_57 h59
    by_cases hb_55_1 : q 55 = 1
    ·
      exact L1.bound q h23 h29 hb_39_15 h47 hb_55_1 h59
    exact L2.bound q h23 h29 hb_39_15 h47 h59 hb_55_1 hb_55_57
  by_cases hb_39_55 : q 39 = 55
  ·
    exact L3.bound q h23 h29 hb_39_55 h47 h59
  by_cases hb_39_62 : q 39 = 62
  ·
    exact L4.bound q h23 h29 hb_39_62 h47 h59
  exact L5.bound q h23 h29 h47 h59 hb_39_15 hb_39_55 hb_39_62

end OMA.P_h2_r1_h1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.P_h2_r1_h1.solve
