import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of subcase q 23 = 57 of oeis-a261177 H1.R1 via 8-leaf coupled divisor-chain LP dual certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_h1_r1_h1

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
private def U := f64 (f8 (-9923) (-9283) (-9083) (-8227) (-8963) (-6675) 0 0) (f8 (-7033) 0 (-8939) (-755) (-9059) (-4659) (-3587) 0) (f8 (-8963) 0 0 0 (-3195) (-5651) (-9459) 38184) (f8 (-6939) (-5435) (-4037) 4660 (-8643) 54488 (-8435) (-1369)) (f8 (-6559) (-14078) (-18323) 39960 (-9923) (-14534) 0 1) (f8 (-9923) 53312 (-9923) (-2323) 1405 (-7363) (-9923) 56840) (f8 (-8771) (-1251) 0 (-2155) (-9923) 37592 0 38776) (f8 (-6575) (-6979) (-9923) 69384 (-9923) (-6771) 2529 0)
private def V := f64 (f8 0 0 25307 22251 22251 25339 32195 0) (f8 32179 22251 17139 14883 14883 17139 22251 32443) (f8 25339 17139 12995 11203 11203 12995 17139 25355) (f8 22251 14883 11203 10179 10179 11203 14883 22251) (f8 22251 14883 11203 10179 10179 11203 14883 22251) (f8 25339 17139 12995 11203 11203 12995 17139 25419) (f8 0 22267 17139 14883 14883 17139 22251 0) (f8 0 0 25387 22251 22283 25371 32826 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 53 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 1 && s.val != 7 && s.val != 48 && s.val != 55 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 0 (-464) 384 144 (-96) (-240) 0) (f8 1536 (-192) 576 240 0 (-144) (-192) (-286)) (f8 1488 960 (-1752) 192 (-48) (-192) (-328) (-192)) (f8 1536 1008 (-3064) 240 0 (-3064) (-192) (-144)) (f8 1680 (-984) 720 384 (-4632) 0 (-48) 0) (f8 1920 (-648) 960 624 384 240 192 144) (f8 0 1344 (-312) (-840) 336 (-312) 144 0) (f8 0 0 960 624 384 240 96 0)
private def m1 := f64 (f8 0 0 960 624 384 240 96 0) (f8 1776 1248 816 480 240 96 48 0) (f8 1728 1200 768 432 192 48 0 (-48)) (f8 1776 1248 (-6616) 480 (-9763) 96 48 0) (f8 1920 1392 960 624 384 240 192 144) (f8 2064 1536 (-4856) (-6989) 528 (-5592) 336 384) (f8 0 1584 1152 816 576 432 384 0) (f8 0 0 1246 910 670 526 432 0)
private def m2 := f64 (f8 0 0 (-128) (-64) (-48) (-112) (-48) 0) (f8 (-16) 0 (-64) (-128) (-112) (-64) 0 (-64)) (f8 (-80) (-64) 0 (-64) (-3896) 0 (-64) (-128)) (f8 (-16) (-64) (-3896) 64 (-5848) (-64) (-128) (-64)) (f8 48 0 64 128 192 0 (-64) 0) (f8 0 64 (-2712) (-3896) 0 (-64) (-128) (-64)) (f8 0 (-80) (-904) (-128) (-64) (-128) (-64) 0) (f8 0 0 (-80) (-64) 0 (-64) 0 0)
private def m3 := f64 (f8 0 0 (-264) (-856) 64 (-296) 144 0) (f8 128 64 128 64 128 64 (-856) 64) (f8 64 128 (-6000) (-128) (-64) 0 (-64) (-120)) (f8 0 64 (-128) (-192) (-10384) (-64) 0 (-48)) (f8 64 128 (-7664) (-128) (-10288) 0 64 16) (f8 128 64 (-5736) 64 (-7592) (-5736) 64 80) (f8 0 0 64 112 128 64 0 0) (f8 0 0 112 48 64 128 64 0)
private def m4 := f64 (f8 0 0 216 120 120 216 408 0) (f8 888 600 408 312 312 408 600 888) (f8 1176 888 696 600 600 696 888 1176) (f8 1560 1272 1080 984 984 1080 1272 1560) (f8 2040 1752 1560 1464 1464 1560 1752 2040) (f8 2616 2328 2136 2040 2040 2136 2328 2616) (f8 0 3000 2808 2712 2712 2808 3000 0) (f8 0 0 3576 3480 3480 3576 3768 0)
private def m5 := f64 (f8 0 0 80 416 240 416 (-6752) 0) (f8 (-6736) (-1992) 256 240 192 (-336) 416 (-7000)) (f8 240 256 432 416 416 416 (-336) (-3368)) (f8 (-1992) 240 416 240 (-288) 416 240 (-1992)) (f8 (-1992) 192 416 (-288) (-288) 416 240 64) (f8 (-3352) (-336) 352 416 416 352 (-336) (-3432)) (f8 0 (-2008) 176 240 240 (-336) 240 0) (f8 0 0 (-3400) 416 (-2024) 352 528 0)
private def m6 := f64 (f8 0 0 (-1704) (-240) (-888) (-240) 176 0) (f8 (-4096) (-888) (-176) (-240) (-240) (-176) 0 528) (f8 112 (-176) (-352) (-416) (-416) (-352) (-176) (-1752)) (f8 (-888) (-240) (-1040) (-240) (-240) (-416) (-240) (-16)) (f8 (-64) (-240) (-416) (-2256) (-240) (-1040) (-240) (-64)) (f8 (-64) (-240) (-416) (-416) (-416) (-432) (-256) (-1816)) (f8 0 (-416) (-240) (-240) (-240) (-256) (-888) 0) (f8 0 0 (-1784) (-240) (-416) (-240) 96 0)
private def m7 := f64 (f8 0 0 (-24) 136 (-24) 0 160 0) (f8 (-2744) (-24) 136 296 136 160 0 (-3008)) (f8 64 136 160 0 160 0 136 (-24)) (f8 (-96) (-40) 0 (-160) (-2632) 456 296 136) (f8 (-112) 0 (-1224) 0 (-2632) (-1224) 136 (-24)) (f8 0 160 0 (-1224) 136 (-24) 136 (-24)) (f8 0 0 160 320 296 136 216 0) (f8 0 0 (-816) 160 136 (-24) 136 0)
private def m8 := f64 (f8 0 0 24 (-136) (-160) 0 160 0) (f8 (-56) (-216) (-136) (-296) (-320) (-160) (-24) 160) (f8 24 (-1728) 24 (-5768) (-160) 0 (-160) 0) (f8 24 (-136) (-296) (-136) 0 160 0 112) (f8 (-136) (-296) (-5768) (-8040) 160 (-5760) (-2576) 96) (f8 24 (-136) (-4264) (-5768) (-5712) (-4256) (-136) (-64)) (f8 0 0 (-160) (-136) (-296) (-136) 24 0) (f8 0 0 0 24 (-136) 24 184 0)
private def m9 := f64 (f8 0 0 (-2744) (-1608) (-224) (-448) (-5792) 0) (f8 (-5776) (-1608) (-176) 0 0 (-224) 0 224) (f8 (-2776) (-224) 0 224 224 0 (-336) 0) (f8 (-224) 0 (-160) 896 (-1056) 224 0 72) (f8 (-1608) 0 (-160) 896 896 224 0 (-152)) (f8 (-2776) (-224) 0 224 (-160) 0 (-224) (-2856)) (f8 0 (-1624) (-224) 0 0 (-336) 0 0) (f8 0 0 0 (-1608) (-1640) 0 (-6422) 0)
private def m10 := f64 (f8 0 0 0 0 (-72) 0 224 0) (f8 (-2704) 0 224 0 0 224 (-72) (-2968)) (f8 (-728) 224 (-448) (-672) (-672) (-448) 224 448) (f8 152 0 (-1184) (-896) (-896) (-672) 0 224) (f8 (-72) 0 (-448) (-672) (-2592) (-672) 0 224) (f8 0 224 (-544) (-448) (-672) (-544) 224 448) (f8 0 0 224 0 0 176 400 0) (f8 0 0 448 224 224 (-760) 624 0)
private def m11 := f64 (f8 0 0 0 (-88) (-1416) 0 (-5408) 0) (f8 (-5392) (-1416) (-240) 0 0 (-240) (-104) (-5656)) (f8 (-480) (-240) 0 (-240) (-240) 0 (-240) (-2536)) (f8 (-1416) 0 (-288) 0 (-240) 0 0 (-240)) (f8 (-240) 0 0 240 0 240 0 (-1416)) (f8 (-480) (-240) 0 240 0 0 (-240) 0) (f8 0 (-1432) (-240) 0 0 (-240) (-120) 0) (f8 0 0 (-2568) (-240) (-120) (-2552) (-6038) 0)
private def m12 := f64 (f8 0 0 360 120 240 480 (-2336) 0) (f8 (-2320) 120 240 0 0 240 480 720) (f8 0 240 (-608) 0 (-240) (-608) 240 480) (f8 240 0 (-1312) (-2784) (-240) (-1312) 0 240) (f8 240 0 (-1312) 240 0 240 0 240) (f8 480 240 0 240 240 0 240 480) (f8 0 104 240 0 0 240 480 0) (f8 0 0 (-520) 240 88 0 (-2966) 0)
private def m13 := f64 (f8 0 0 (-680) (-808) (-752) (-880) (-752) 0) (f8 (-40) (-424) (-552) (-752) (-880) (-1008) (-880) (-752)) (f8 (-168) (-296) (-424) (-7896) (-752) (-6248) (-752) (-880)) (f8 (-40) (-168) (-112) (-496) (-10392) (-496) (-624) (-752)) (f8 88 (-40) (-168) (-112) (-496) (-368) (-496) (-624)) (f8 0 (-128) (-256) (-7648) (-328) (-456) (-584) (-712)) (f8 0 0 (-128) (-328) (-456) (-328) (-712) 0) (f8 0 0 0 (-200) (-328) (-200) (-584) 0)
private def m14 := f64 (f8 0 0 200 328 128 0 128 0) (f8 840 456 328 456 256 128 0 128) (f8 712 584 456 328 240 256 128 0) (f8 624 496 368 240 112 168 40 (-88)) (f8 752 624 (-6712) 624 240 112 168 40) (f8 880 752 624 752 (-6840) 240 296 168) (f8 0 880 1008 880 680 552 168 0) (f8 0 0 880 752 808 680 296 0)
private def a0 := f8 640 504 384 248 152 136 0 (-120)
private def a1 := f8 693 557 437 301 205 189 53 (-67)
private def a2 := f8 (-341) (-477) (-597) (-733) (-829) (-845) (-981) (-1101)
private def a3 := f8 (-6315) (-6315) (-6315) (-6315) (-6315) (-6315) (-6315) (-6347)
private def a4 := f8 110 78 (-82) (-1594) (-1594) (-754) (-1626) 0
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,0,a1⟩,⟨15,(-7),16,a2⟩,⟨7,0,0,a3⟩,⟨39,0,8,a4⟩]
private def a5 := f8 (-360) 88 (-64) (-152) (-168) (-128) (-24) (-360)
private def a6 := f8 (-160) (-120) (-80) (-40) 0 40 80 120
private def a7 := f8 (-40) 0 40 88 168 280 424 600
private def sx1 : List ChainStep := [⟨11,(-2),8,a5⟩,⟨5,19,0,a6⟩,⟨17,0,4,a7⟩]
private def a8 := f8 9953 9610 9386 8762 8618 8890 8378 8795
private def a9 := f8 0 0 (-320) 0 (-192) 0 (-336) (-608)
private def a10 := f8 (-8795) (-8795) (-8795) (-8795) (-8795) (-8795) (-8795) (-8795)
private def a11 := f8 0 0 0 0 0 0 0 0
private def a12 := f8 0 0 0 0 0 0 0 0
private def a13 := f8 0 0 0 0 0 0 0 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,(-7),5,a8⟩,⟨13,7,0,a9⟩,⟨6,0,0,a10⟩,⟨20,0,0,a11⟩,⟨34,0,0,a12⟩,⟨48,0,0,a13⟩,⟨62,0,0,a14⟩]
private def a15 := f8 680 352 0 (-32) (-32) 160 544 680
private def a16 := f8 32 (-160) (-520) (-680) (-680) (-488) (-104) 168
private def a17 := f8 24 24 24 24 24 24 24 24
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 0 0 0 0 0 0 0 0
private def a21 := f8 (-1692) 12 12 12 12 12 12 (-1692)
private def sx3 : List ChainStep := [⟨20,7,0,a15⟩,⟨62,0,24,a16⟩,⟨6,(-7),0,a17⟩,⟨13,0,0,a18⟩,⟨27,0,0,a19⟩,⟨34,0,0,a20⟩,⟨48,0,12,a21⟩]
private def a22 := f8 0 (-192) (-288) (-1224) (-1784) (-2152) (-3032) (-4000)
private def a23 := f8 (-640) (-96) (-264) (-264) (-264) (-264) (-264) (-456)
private def a24 := f8 264 264 192 96 (-96) (-984) (-264) (-264)
private def a25 := f8 0 0 (-192) (-288) (-384) (-456) (-456) (-456)
private def a26 := f8 468 276 108 12 12 12 12 12
private def sx4 : List ChainStep := [⟨17,10,0,a22⟩,⟨8,0,0,a23⟩,⟨26,0,0,a24⟩,⟨44,0,0,a25⟩,⟨62,0,12,a26⟩]
private def a27 := f8 0 (-78) 0 234 624 1170 1872 496
private def a28 := f8 78 78 78 78 78 78 78 78
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def a31 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,5,19,a27⟩,⟨8,5,0,a28⟩,⟨17,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,0,a31⟩]
private def a32 := f8 (-4430) (-4790) (-5110) (-5214) (-5214) (-5126) (-5038) (-4950)
private def a33 := f8 5734 5374 5054 4950 4950 5038 5126 5214
private def a34 := f8 32 16 (-272) 16 16 (-24) (-24) 0
private def a35 := f8 0 (-8) (-40) (-40) (-72) (-40) (-56) (-56)
private def sx6 : List ChainStep := [⟨19,(-7),0,a32⟩,⟨39,0,16,a33⟩,⟨9,7,0,a34⟩,⟨49,0,8,a35⟩]
private def a36 := f8 0 0 (-80) 0 0 (-80) 0 (-32)
private def a37 := f8 (-48) (-80) 0 (-80) (-80) 0 (-80) (-80)
private def a38 := f8 0 0 0 0 0 0 0 (-240)
private def a39 := f8 28 28 28 28 28 28 28 28
private def a40 := f8 72 72 0 72 72 0 72 72
private def sx7 : List ChainStep := [⟨21,0,0,a36⟩,⟨43,0,20,a37⟩,⟨10,0,0,a38⟩,⟨32,0,0,a39⟩,⟨54,0,20,a40⟩]
private def a41 := f8 (-80) 0 (-96) 0 0 (-96) (-16) (-112)
private def a42 := f8 16 (-80) 0 (-96) (-96) 0 (-96) (-16)
private def a43 := f8 96 96 96 96 96 96 96 96
private def a44 := f8 (-6667) (-6667) (-6667) (-6667) (-6763) (-6667) (-6667) (-6755)
private def sx8 : List ChainStep := [⟨25,0,0,a41⟩,⟨51,0,24,a42⟩,⟨12,0,0,a43⟩,⟨38,0,24,a44⟩]
private def a45 := f8 (-2088) 0 0 0 0 0 (-96) 0
private def a46 := f8 0 0 0 0 0 0 0 0
private def a47 := f8 32 32 32 (-152) (-152) 32 32 (-152)
private def sx9 : List ChainStep := [⟨16,0,0,a45⟩,⟨33,0,0,a46⟩,⟨50,0,32,a47⟩]
private def a48 := f8 (-8747) (-8747) (-8747) (-8747) (-8747) (-8747) (-8747) (-10451)
private def a49 := f8 8459 8459 8459 8315 8315 8459 8459 8259
private def a50 := f8 324 324 316 324 324 324 324 324
private def sx10 : List ChainStep := [⟨18,0,0,a48⟩,⟨37,0,0,a49⟩,⟨56,0,36,a50⟩]
private def b0 := f8 1878 1950 2086 2158 2230 2302 2438 2510
private def b1 := f8 (-424) (-352) (-216) (-144) (-72) 0 136 208
private def b2 := f8 (-2222) (-2086) (-2014) (-1942) (-1870) (-1734) (-1662) (-1590)
private def b3 := f8 408 232 152 96 64 56 64 64
private def b4 := f8 272 176 80 (-1442) (-1442) (-8) 0 (-8)
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,0,b1⟩,⟨15,7,16,b2⟩,⟨7,(-10),0,b3⟩,⟨39,0,8,b4⟩]
private def b5 := f8 96 (-488) 168 (-136) (-136) 264 0 (-176)
private def b6 := f8 392 384 400 392 384 400 360 376
private def b7 := f8 (-195) (-859) (-195) (-499) (-499) (-195) (-203) (-219)
private def sy1 : List ChainStep := [⟨11,(-12),8,b5⟩,⟨5,7,0,b6⟩,⟨17,0,4,b7⟩]
private def b8 := f8 1016 440 (-56) (-136) (-136) 0 192 576
private def b9 := f8 576 0 (-384) (-576) (-576) (-384) 0 136
private def b10 := f8 24 24 24 24 24 24 24 24
private def b11 := f8 0 0 0 0 0 0 0 0
private def b12 := f8 (-12672) (-12672) (-12672) (-12672) (-12672) (-12672) (-12672) (-12672)
private def b13 := f8 12672 12672 12672 12672 12672 12672 12672 12672
private def b14 := f8 (-84) 12 12 12 12 12 12 (-1692)
private def sy3 : List ChainStep := [⟨20,(-7),0,b8⟩,⟨62,0,24,b9⟩,⟨6,(-5),0,b10⟩,⟨13,0,0,b11⟩,⟨27,0,0,b12⟩,⟨34,0,0,b13⟩,⟨48,0,12,b14⟩]
private def b15 := f8 (-144) 0 400 1120 (-78) 3392 0 6816
private def b16 := f8 144 144 144 144 144 144 144 112
private def b17 := f8 0 0 0 (-32) (-32) (-32) (-32) (-32)
private def b18 := f8 32 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,7,36,b15⟩,⟨8,(-7),0,b16⟩,⟨17,0,0,b17⟩,⟨44,0,0,b18⟩,⟨62,0,12,b19⟩]
private def b20 := f8 5771 5771 5547 5443 5411 5563 5715 5867
private def b21 := f8 8 (-96) (-320) (-424) (-456) (-304) (-152) 0
private def b22 := f8 (-5467) (-5443) (-5475) (-5451) (-5483) (-5459) (-5427) (-5459)
private def b23 := f8 56 24 48 16 (-40) 40 (-168) 64
private def sy6 : List ChainStep := [⟨19,(-7),0,b20⟩,⟨39,0,16,b21⟩,⟨9,7,0,b22⟩,⟨49,0,8,b23⟩]
private def b24 := f8 0 0 (-48) 32 0 (-80) 0 0
private def b25 := f8 (-48) (-48) 32 (-48) (-80) 0 (-48) (-48)
private def b26 := f8 48 48 48 48 48 48 48 48
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 (-6123) (-6123) (-6123) (-6123) (-6123) (-6123) (-6123) (-6123)
private def sy7 : List ChainStep := [⟨21,0,0,b24⟩,⟨43,0,20,b25⟩,⟨10,0,0,b26⟩,⟨32,0,0,b27⟩,⟨54,0,20,b28⟩]
private def b29 := f8 (-16) 0 0 96 64 (-32) 0 (-16)
private def b30 := f8 16 0 32 (-64) (-96) 0 0 0
private def b31 := f8 0 0 0 0 0 0 0 0
private def b32 := f8 0 0 0 (-96) 0 0 0 (-88)
private def sy8 : List ChainStep := [⟨25,0,0,b29⟩,⟨51,0,24,b30⟩,⟨12,0,0,b31⟩,⟨38,0,24,b32⟩]
private def b33 := f8 (-2088) 0 0 0 0 0 0 0
private def b34 := f8 6731 6731 6731 6683 6731 6731 6731 6227
private def b35 := f8 (-6699) (-6699) (-6699) (-6699) (-6699) (-6699) (-6699) (-6699)
private def sy9 : List ChainStep := [⟨16,0,0,b33⟩,⟨33,0,0,b34⟩,⟨50,0,32,b35⟩]
private def b36 := f8 (-1704) 0 0 0 0 0 0 0
private def b37 := f8 (-864) (-864) (-864) (-864) (-1008) (-864) (-864) (-864)
private def b38 := f8 0 0 (-8) 0 0 0 0 0
private def sy10 : List ChainStep := [⟨18,0,0,b36⟩,⟨37,0,0,b37⟩,⟨56,0,36,b38⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a10 (xIdx s) + a17 (xIdx s) + b10 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a23 (xIdx s) + a28 (xIdx s) + b16 (yIdx s)
  | 9 => a34 (xIdx s) + b22 (yIdx s)
  | 10 => a38 (xIdx s) + b26 (yIdx s)
  | 11 => a5 (xIdx s) + b5 (yIdx s)
  | 12 => a43 (xIdx s) + b31 (yIdx s)
  | 13 => m0 s + a9 (xIdx s) + a18 (xIdx s) + b11 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a45 (xIdx s) + b33 (yIdx s)
  | 17 => m4 s + a7 (xIdx s) + a22 (xIdx s) + a29 (xIdx s) + b7 (yIdx s) + b17 (yIdx s)
  | 18 => a48 (xIdx s) + b36 (yIdx s)
  | 19 => a32 (xIdx s) + b20 (yIdx s)
  | 20 => a11 (xIdx s) + a15 (xIdx s) + b8 (yIdx s)
  | 21 => a36 (xIdx s) + b24 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a41 (xIdx s) + b29 (yIdx s)
  | 26 => a24 (xIdx s) + a27 (xIdx s) + b15 (yIdx s)
  | 27 => m1 s + a8 (xIdx s) + a19 (xIdx s) + b12 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => m13 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a39 (xIdx s) + b27 (yIdx s)
  | 33 => a46 (xIdx s) + b34 (yIdx s)
  | 34 => a12 (xIdx s) + a20 (xIdx s) + b13 (yIdx s)
  | 37 => a49 (xIdx s) + b37 (yIdx s)
  | 38 => a44 (xIdx s) + b32 (yIdx s)
  | 39 => a4 (xIdx s) + a33 (xIdx s) + b4 (yIdx s) + b21 (yIdx s)
  | 43 => a37 (xIdx s) + b25 (yIdx s)
  | 44 => m3 s + a25 (xIdx s) + a30 (xIdx s) + b18 (yIdx s)
  | 45 => m6 s
  | 48 => a13 (xIdx s) + a21 (xIdx s) + b14 (yIdx s)
  | 49 => m8 s + a35 (xIdx s) + b23 (yIdx s)
  | 50 => a47 (xIdx s) + b35 (yIdx s)
  | 51 => a42 (xIdx s) + b30 (yIdx s)
  | 54 => a40 (xIdx s) + b28 (yIdx s)
  | 56 => a50 (xIdx s) + b38 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a14 (xIdx s) + a16 (xIdx s) + a26 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b19 (yIdx s)
  | 63 => m14 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 1121731 := by decide +kernel
private lemma b2_14_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 13 s1 = true → okP 27 s2 = true → m0 s1 + m1 s2 - 12 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + (-12)) ^ 2) ≤ 144 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 16 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s : Fin 64, okS s = true → okP 17 s = true → m4 s - 12 * ((X s + 10) ^ 2 + (Y s + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 44 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 40 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 56 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 60 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m13 s1 + m14 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -6741 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -440 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 178 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 50 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -6667 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -8 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -187 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -12 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -6143 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -900 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq53 : q 53 = 55) (hq55 : q 55 = 1) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_53 : i ≠ 53 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_53 (q.injective (Fin.ext e |>.trans hq53.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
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
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk53 : i = 53
    · subst hk53; rw [hq53]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk53 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 64, W i * R (q i)) ≤ 1121731 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 2 * W i * R (q i)) = 2 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_14 : m0 (q 13) + m1 (q 27) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 144 := by
    have hb := b2_14_ok (q 13) (q 27) (fun e => (by decide : (13 : Fin 64) ≠ 27) (q.injective e)) (hokS 13 (by decide)) (hokS 27 (by decide)) (hokP 13) (hokP 27)
    have hsx : Sx q 14 = X (q 13) + X (q 27) + 0 := by rw [Sx_14, hq41, hq55, Xf_56, Xf_1]; try ring
    have hsy : Sy q 14 = Y (q 13) + Y (q 27) + (-12) := by rw [Sy_14, hq41, hq55, Yf_56, Yf_1]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_18 : m4 (q 17) - 12 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 0 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide)) (hokP 17)
    have hsx : Sx q 18 = X (q 17) + 10 := by rw [Sx_18, hq35, hq53, Xf_48, Xf_55]; try ring
    have hsy : Sy q 18 = Y (q 17) + 0 := by rw [Sy_18, hq35, hq53, Yf_48, Yf_55]; try ring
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
  have h2d_32 : m13 (q 31) + m14 (q 63) - 32 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 0 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ -6741 := by
    convert chainVal_zero_le_dpList xq sx0 (-6741) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_1]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17)) - (8 * Sx q 12 ^ 2 + 4 * Sx q 6 ^ 2) ≤ -440 := by
    convert chainVal_zero_le_dpList xq sx1 (-440) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq41, hq47, hq53, hq59, Xf_57, Xf_63, Xf_48, Xf_56, Xf_7, Xf_55, Xf_0]; ring
  have hcx_2 : (a8 (xq 27) + a9 (xq 13) + a10 (xq 6) + a11 (xq 20) + a12 (xq 34) + a13 (xq 48) + a14 (xq 62)) - (5 * Sx q 28 ^ 2) ≤ 178 := by
    convert chainVal_zero_le_dpList xq sx2 178 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_3 : (a15 (xq 20) + a16 (xq 62) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (24 * Sx q 21 ^ 2 + 12 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_4 : (a22 (xq 17) + a23 (xq 8) + a24 (xq 26) + a25 (xq 44) + a26 (xq 62)) - (12 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_9, hq35, hq53, Xf_48, Xf_55]; ring
  have hcx_5 : (a27 (xq 26) + a28 (xq 8) + a29 (xq 17) + a30 (xq 44) + a31 (xq 62)) - (19 * Sx q 27 ^ 2) ≤ 50 := by
    convert chainVal_zero_le_dpList xq sx5 50 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, hq53, Xf_48, Xf_55]; ring
  have hcx_6 : (a32 (xq 19) + a33 (xq 39) + a34 (xq 9) + a35 (xq 49)) - (16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a36 (xq 21) + a37 (xq 43) + a38 (xq 10) + a39 (xq 32) + a40 (xq 54)) - (20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a41 (xq 25) + a42 (xq 51) + a43 (xq 12) + a44 (xq 38)) - (24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2) ≤ -6667 := by
    convert chainVal_zero_le_dpList xq sx8 (-6667) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a45 (xq 16) + a46 (xq 33) + a47 (xq 50)) - (32 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a48 (xq 18) + a49 (xq 37) + a50 (xq 56)) - (36 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ -8 := by
    convert chainVal_zero_le_dpList yq sy0 (-8) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_1]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17)) - (8 * Sy q 12 ^ 2 + 4 * Sy q 6 ^ 2) ≤ -187 := by
    convert chainVal_zero_le_dpList yq sy1 (-187) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq41, hq47, hq53, hq59, Yf_57, Yf_63, Yf_48, Yf_56, Yf_7, Yf_55, Yf_0]; ring
  have hcy_3 : (b8 (yq 20) + b9 (yq 62) + b10 (yq 6) + b11 (yq 13) + b12 (yq 27) + b13 (yq 34) + b14 (yq 48)) - (24 * Sy q 21 ^ 2 + 12 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, hq55, Yf_56, Yf_1]; ring
  have hcy_5 : (b15 (yq 26) + b16 (yq 8) + b17 (yq 17) + b18 (yq 44) + b19 (yq 62)) - (36 * Sy q 27 ^ 2 + 12 * Sy q 9 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList yq sy5 (-12) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, hq53, Yf_48, Yf_55]; ring
  have hcy_6 : (b20 (yq 19) + b21 (yq 39) + b22 (yq 9) + b23 (yq 49)) - (16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b24 (yq 21) + b25 (yq 43) + b26 (yq 10) + b27 (yq 32) + b28 (yq 54)) - (20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ -6143 := by
    convert chainVal_zero_le_dpList yq sy7 (-6143) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b29 (yq 25) + b30 (yq 51) + b31 (yq 12) + b32 (yq 38)) - (24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b33 (yq 16) + b34 (yq 33) + b35 (yq 50)) - (32 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b36 (yq 18) + b37 (yq 37) + b38 (yq 56)) - (36 * Sy q 19 ^ 2) ≤ -900 := by
    convert chainVal_zero_le_dpList yq sy10 (-900) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 17)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (m13 (q 31) + m14 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17)) + (a8 (xq 27) + a9 (xq 13) + a10 (xq 6) + a11 (xq 20) + a12 (xq 34) + a13 (xq 48) + a14 (xq 62)) + (a15 (xq 20) + a16 (xq 62) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 17) + a23 (xq 8) + a24 (xq 26) + a25 (xq 44) + a26 (xq 62)) + (a27 (xq 26) + a28 (xq 8) + a29 (xq 17) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 19) + a33 (xq 39) + a34 (xq 9) + a35 (xq 49)) + (a36 (xq 21) + a37 (xq 43) + a38 (xq 10) + a39 (xq 32) + a40 (xq 54)) + (a41 (xq 25) + a42 (xq 51) + a43 (xq 12) + a44 (xq 38)) + (a45 (xq 16) + a46 (xq 33) + a47 (xq 50)) + (a48 (xq 18) + a49 (xq 37) + a50 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17)) + (b8 (yq 20) + b9 (yq 62) + b10 (yq 6) + b11 (yq 13) + b12 (yq 27) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 26) + b16 (yq 8) + b17 (yq 17) + b18 (yq 44) + b19 (yq 62)) + (b20 (yq 19) + b21 (yq 39) + b22 (yq 9) + b23 (yq 49)) + (b24 (yq 21) + b25 (yq 43) + b26 (yq 10) + b27 (yq 32) + b28 (yq 54)) + (b29 (yq 25) + b30 (yq 51) + b31 (yq 12) + b32 (yq 38)) + (b33 (yq 16) + b34 (yq 33) + b35 (yq 50)) + (b36 (yq 18) + b37 (yq 37) + b38 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a10 (xq 6) + a17 (xq 6) + b10 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a23 (xq 8) + a28 (xq 8) + b16 (yq 8)) + (a34 (xq 9) + b22 (yq 9)) + (a38 (xq 10) + b26 (yq 10)) + (a5 (xq 11) + b5 (yq 11)) + (a43 (xq 12) + b31 (yq 12)) + (m0 (q 13) + a9 (xq 13) + a18 (xq 13) + b11 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a45 (xq 16) + b33 (yq 16)) + (m4 (q 17) + a7 (xq 17) + a22 (xq 17) + a29 (xq 17) + b7 (yq 17) + b17 (yq 17)) + (a48 (xq 18) + b36 (yq 18)) + (a32 (xq 19) + b20 (yq 19)) + (a11 (xq 20) + a15 (xq 20) + b8 (yq 20)) + (a36 (xq 21) + b24 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a41 (xq 25) + b29 (yq 25)) + (a24 (xq 26) + a27 (xq 26) + b15 (yq 26)) + (m1 (q 27) + a8 (xq 27) + a19 (xq 27) + b12 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (m13 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a39 (xq 32) + b27 (yq 32)) + (a46 (xq 33) + b34 (yq 33)) + (a12 (xq 34) + a20 (xq 34) + b13 (yq 34)) + 0 + 0 + (a49 (xq 37) + b37 (yq 37)) + (a44 (xq 38) + b32 (yq 38)) + (a4 (xq 39) + a33 (xq 39) + b4 (yq 39) + b21 (yq 39)) + 0 + 0 + 0 + (a37 (xq 43) + b25 (yq 43)) + (m3 (q 44) + a25 (xq 44) + a30 (xq 44) + b18 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a13 (xq 48) + a21 (xq 48) + b14 (yq 48)) + (m8 (q 49) + a35 (xq 49) + b23 (yq 49)) + (a47 (xq 50) + b35 (yq 50)) + (a42 (xq 51) + b30 (yq 51)) + 0 + 0 + (a40 (xq 54) + b28 (yq 54)) + 0 + (a50 (xq 56) + b38 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a14 (xq 62) + a16 (xq 62) + a26 (xq 62) + a31 (xq 62) + b9 (yq 62) + b19 (yq 62)) + (m14 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 12 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 40 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 56 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 60 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 32 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 8 * Sx q 12 ^ 2 + 4 * Sx q 6 ^ 2 + 5 * Sx q 28 ^ 2 + 24 * Sx q 21 ^ 2 + 12 * Sx q 7 ^ 2 + 12 * Sx q 9 ^ 2 + 19 * Sx q 27 ^ 2 + 16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2 + 20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 24 * Sx q 26 ^ 2 + 24 * Sx q 13 ^ 2 + 32 * Sx q 17 ^ 2 + 36 * Sx q 19 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 8 * Sy q 12 ^ 2 + 4 * Sy q 6 ^ 2 + 24 * Sy q 21 ^ 2 + 12 * Sy q 7 ^ 2 + 36 * Sy q 27 ^ 2 + 12 * Sy q 9 ^ 2 + 16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2 + 20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 24 * Sy q 26 ^ 2 + 24 * Sy q 13 ^ 2 + 32 * Sy q 17 ^ 2 + 36 * Sy q 19 ^ 2) + 72 ≤ 2 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 27), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_15, h2d_18, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_3, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L0

namespace L1
private def U := f64 (f8 (-2862) (-2542) (-2442) (-2019) (-2382) 427 (-2320) (-1157)) (f8 1 1 0 0 (-2572) 0 3138 913) (f8 (-2382) 0 (-2284) 5753 754 (-746) (-2422) 19092) (f8 (-1315) (-493) 0 2698 (-2179) 27244 (-2243) 2294) (f8 (-1154) (-1382) (-1171) 19980 (-2862) (-1399) 0 0) (f8 (-2862) 26656 (-2862) (-1513) 0 (-1795) (-2862) 28420) (f8 (-2285) 1 (-1495) 950 (-2862) 18796 (-991) 19388) (f8 (-1076) (-1443) (-2862) 34692 (-2862) (-1171) 3070 2407)
private def V := f64 (f8 0 0 10630 9046 9046 10630 0 0) (f8 14230 9046 6494 5347 5347 6494 9118 14238) (f8 10635 6494 4398 3502 3502 4398 6494 10643) (f8 9051 5347 3502 2990 2990 3502 5347 9051) (f8 9051 5347 3502 2990 2990 3502 5347 9051) (f8 10638 6499 4403 3502 3502 4403 6499 10659) (f8 0 9166 6499 5347 5347 6499 9061 14250) (f8 0 0 10652 9057 9057 10652 14298 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 53 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 1 && s.val != 6 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 0 (-2884) (-2852) (-2848) (-2880) 0 0) (f8 (-2916) (-2884) (-2852) (-2820) (-2852) (-2848) (-2816) (-2848)) (f8 (-2884) (-2852) (-4188) (-2852) (-2884) (-2852) (-2848) (-2880)) (f8 (-2852) (-2820) (-4780) (-5756) (-2852) (-4780) (-2852) (-2848)) (f8 (-2843) (-3649) (-2831) (-2867) (-5756) (-4780) (-2884) (-2880)) (f8 (-2891) (-2895) (-2863) (-2899) (-4780) (-2899) (-2867) (-2899)) (f8 0 (-3004) (-2895) (-2927) (-2899) (-3313) (-2899) (-2931)) (f8 0 0 (-2927) (-2895) (-2867) (-3002) (-2867) 0)
private def m1 := f64 (f8 0 0 2899 2867 2895 2927 0 0) (f8 2931 2899 2931 2899 2927 2895 2927 2923) (f8 2899 2867 8 2931 2895 0 2895 2875) (f8 2880 2884 2916 2884 2863 2831 875 2843) (f8 2848 2852 2884 (-2232) 2884 2852 2820 2852) (f8 2880 2848 2852 2884 2852 2884 1547 2884) (f8 0 2816 1555 2852 875 2852 2884 2916) (f8 0 0 2880 2848 2852 2884 2916 0)
private def m2 := f64 (f8 0 0 636 540 492 492 0 0) (f8 780 588 444 348 300 300 348 444) (f8 636 444 300 204 156 156 204 300) (f8 540 348 204 108 60 60 108 204) (f8 492 300 156 60 12 12 60 156) (f8 492 300 156 60 12 12 60 156) (f8 0 348 204 108 60 60 108 204) (f8 0 0 300 204 156 156 204 0)
private def m3 := f64 (f8 0 0 (-88) 0 (-1224) (-144) 0 0) (f8 (-56) (-144) (-56) (-88) (-88) (-56) 32 (-3824)) (f8 (-88) (-56) 32 0 0 32 (-56) (-1957)) (f8 (-1229) (-88) 0 (-88) 0 0 (-117) (-205)) (f8 (-1229) (-88) 0 (-88) 0 0 (-117) (-205)) (f8 (-1952) (-125) (-37) 0 0 (-37) (-125) (-213)) (f8 0 (-1344) (-405) (-88) (-117) (-205) (-1239) (-3836)) (f8 0 0 (-37) (-117) (-1235) (-293) (-3884) 0)
private def m4 := f64 (f8 0 0 293 205 117 37 0 0) (f8 301 213 125 88 88 125 (-323) 301) (f8 213 125 37 0 (-307) 37 125 (-728)) (f8 205 88 0 (-915) 88 0 88 176) (f8 205 88 0 (-915) 88 0 88 176) (f8 (-723) 56 (-32) (-307) (-307) (-32) 56 (-744)) (f8 0 (-32) 56 88 88 56 144 (-2095)) (f8 0 0 144 (-261) 0 88 (-2143) 0)
private def m5 := f64 (f8 0 0 (-80) (-19) (-99) (-80) 0 0) (f8 (-160) (-80) 0 0 (-80) 0 (-80) (-11)) (f8 (-80) 0 (-347) (-80) (-667) (-80) (-11) (-91)) (f8 0 80 160 (-1371) (-1371) 0 (-80) (-96)) (f8 4 0 80 (-1371) (-1371) (-667) 0 (-16)) (f8 (-76) 4 (-352) 224 144 (-352) (-16) (-96)) (f8 0 (-251) (-16) 19 (-80) (-16) (-96) (-1687)) (f8 0 0 (-96) (-61) (-141) (-96) (-16) 0)
private def m6 := f64 (f8 0 0 96 141 61 96 0 0) (f8 176 96 16 (-64) (-144) (-752) 76 156) (f8 96 (-739) (-64) (-144) (-224) (-144) (-4) 76) (f8 16 (-1256) 16 (-3907) (-3891) (-80) 0 (-4)) (f8 96 80 0 80 (-80) (-2755) (-80) 0) (f8 91 11 (-1986) 160 0 (-1986) 0 80) (f8 0 80 0 80 0 0 80 160) (f8 0 0 80 99 19 80 160 0)
private def m7 := f64 (f8 0 0 3120 2784 2544 2400 0 0) (f8 3456 2928 2496 2160 1920 1776 1728 1776) (f8 2928 2400 1968 1632 1392 1248 1200 1248) (f8 2496 1968 1536 1200 960 816 768 816) (f8 2160 1632 1200 864 624 480 432 480) (f8 1920 1392 960 624 384 240 192 240) (f8 0 1248 816 480 240 96 48 96) (f8 0 0 768 432 192 48 0 0)
private def m8 := f64 (f8 0 0 (-336) 0 13 0 0 0) (f8 (-384) (-336) (-224) (-48) (-48) (-112) 0 (-3178)) (f8 (-272) (-160) (-48) 64 (-123) 0 (-112) 0) (f8 (-160) (-48) 64 (-571) 112 0 (-48) (-48)) (f8 (-872) (-48) 0 112 176 64 (-48) (-160)) (f8 (-1499) (-160) (-64) 0 (-123) (-48) (-160) (-272)) (f8 0 (-272) (-160) (-48) (-48) (-160) (-272) (-384)) (f8 0 0 (-272) (-160) (-48) (-160) (-160) 0)
private def m9 := f64 (f8 0 0 160 48 160 272 0 0) (f8 384 272 160 48 48 160 272 384) (f8 272 160 48 (-64) 0 64 160 272) (f8 160 48 (-539) (-176) (-1243) 0 48 160) (f8 48 48 0 (-112) 0 (-539) 48 160) (f8 0 112 0 0 (-539) (-224) 160 272) (f8 0 0 112 48 48 160 272 384) (f8 0 0 0 (-13) 0 0 448 0)
private def m10 := f64 (f8 0 0 (-96) 0 85 120 0 0) (f8 (-2810) (-96) 24 120 120 0 120 80) (f8 120 0 120 240 (-19) 120 0 (-40)) (f8 80 120 240 240 360 0 120 80) (f8 0 120 0 120 0 240 120 0) (f8 (-1203) 0 120 (-19) 240 72 0 120) (f8 0 (-120) 0 120 120 (-40) 75 0) (f8 0 0 (-1216) 0 0 (-120) (-2879) 0)
private def m11 := f64 (f8 0 0 120 0 0 120 0 0) (f8 0 (-75) 0 (-120) (-120) 0 120 240) (f8 (-120) 0 (-419) (-240) (-771) (-120) 0 120) (f8 0 (-120) (-771) (-240) (-120) (-771) (-120) 0) (f8 (-80) (-120) (-240) (-360) (-240) (-771) (-120) (-80)) (f8 40 0 (-120) (-240) (-771) (-120) 0 (-120)) (f8 0 (-195) 0 (-120) (-120) (-24) (-90) (-1535)) (f8 0 0 (-432) (-85) 0 (-432) 216 0)
private def a0 := f8 12 (-7) 3 (-16) (-10) 0 (-20) (-9)
private def a1 := f8 (-100) (-120) (-110) (-129) (-119) (-113) (-132) (-122)
private def a2 := f8 193 110 26 (-57) (-103) (-187) (-270) (-316)
private def a3 := f8 (-3) 1 (-13) 0 0 0 0 (-14)
private def a4 := f8 (-18) 15 (-1) 1 (-737) (-370) 14 0
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,16,a1⟩,⟨15,(-7),8,a2⟩,⟨7,0,0,a3⟩,⟨39,0,4,a4⟩]
private def a5 := f8 190 112 48 (-40) 0 32 80 168
private def a6 := f8 (-184) (-152) (-128) (-112) (-80) (-64) (-32) 0
private def a7 := f8 (-128) (-104) (-80) (-56) (-32) 0 (-65) 48
private def sx1 : List ChainStep := [⟨11,(-2),4,a5⟩,⟨5,7,0,a6⟩,⟨17,0,2,a7⟩]
private def a8 := f8 (-2326) (-1567) (-120) (-96) (-707) (-72) 0 24
private def a9 := f8 (-24) 0 24 96 96 120 144 168
private def a10 := f8 0 0 0 0 0 0 0 0
private def a11 := f8 0 0 (-24) 0 0 0 0 0
private def a12 := f8 0 0 0 0 0 0 0 0
private def a13 := f8 0 0 0 0 0 0 0 0
private def a14 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,(-7),0,a8⟩,⟨13,7,6,a9⟩,⟨6,0,0,a10⟩,⟨20,0,0,a11⟩,⟨34,0,0,a12⟩,⟨48,0,0,a13⟩,⟨62,0,0,a14⟩]
private def a15 := f8 0 (-196) (-293) (-293) (-293) (-199) (-67) (-11)
private def a16 := f8 293 293 98 0 0 94 286 343
private def a17 := f8 12 12 10 7 7 5 5 1
private def a18 := f8 (-418) (-418) (-422) (-423) (-423) (-425) (-427) (-429)
private def a19 := f8 9 7 5 5 2 2 0 0
private def a20 := f8 425 425 422 420 420 418 416 414
private def a21 := f8 11 11 11 8 6 6 6 2
private def sx3 : List ChainStep := [⟨20,7,0,a15⟩,⟨62,0,12,a16⟩,⟨6,(-7),0,a17⟩,⟨13,0,0,a18⟩,⟨27,0,0,a19⟩,⟨34,0,0,a20⟩,⟨48,0,6,a21⟩]
private def a22 := f8 3461 120 (-61) 51 576 216 0 (-77)
private def a23 := f8 361 361 361 355 323 355 355 355
private def a24 := f8 5 5 0 0 0 0 0 0
private def a25 := f8 (-289) (-289) (-294) (-294) (-294) (-294) (-294) (-294)
private def a26 := f8 5 5 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,(-7),18,a22⟩,⟨8,5,0,a23⟩,⟨17,0,0,a24⟩,⟨44,0,0,a25⟩,⟨62,0,6,a26⟩]
private def a27 := f8 (-3463) (-3528) (-3663) (-3733) (-3733) (-3679) (-3607) (-3485)
private def a28 := f8 4415 4333 4197 4127 4127 4199 4321 4375
private def a29 := f8 (-642) (-650) (-656) (-648) (-648) (-654) (-662) (-652)
private def a30 := f8 14 6 0 0 8 2 (-8) 8
private def sx6 : List ChainStep := [⟨19,(-7),0,a27⟩,⟨39,0,8,a28⟩,⟨9,7,0,a29⟩,⟨49,0,4,a30⟩]
private def a31 := f8 0 0 (-5) (-5) (-5) (-5) (-15) (-11)
private def a32 := f8 5 5 0 0 0 0 (-10) (-5)
private def a33 := f8 16 16 16 11 11 11 5 5
private def a34 := f8 (-30) (-35) (-35) (-35) (-41) (-41) (-41) (-46)
private def a35 := f8 45 45 5 40 40 0 30 35
private def sx7 : List ChainStep := [⟨21,0,0,a31⟩,⟨43,0,1,a32⟩,⟨10,0,0,a33⟩,⟨32,0,0,a34⟩,⟨54,0,10,a35⟩]
private def a36 := f8 (-153) (-151) (-155) (-151) (-154) (-164) (-168) (-164)
private def a37 := f8 21 25 16 0 8 12 (-6) 11
private def a38 := f8 95 139 187 231 187 181 137 181
private def a39 := f8 (-1346) (-1302) (-1346) (-1351) (-1395) (-1351) (-1307) (-1259)
private def sx8 : List ChainStep := [⟨25,0,0,a36⟩,⟨51,0,12,a37⟩,⟨12,0,0,a38⟩,⟨38,0,12,a39⟩]
private def a40 := f8 (-1064) 5 0 0 0 0 (-53) (-1075)
private def a41 := f8 (-248) 0 0 (-5) (-5) (-5) (-5) (-59)
private def a42 := f8 (-83) 5 5 0 0 0 0 (-5)
private def sx9 : List ChainStep := [⟨16,0,0,a40⟩,⟨33,0,0,a41⟩,⟨50,0,16,a42⟩]
private def a43 := f8 (-861) 5 11 5 5 5 5 0
private def a44 := f8 (-5) 5 5 0 0 0 0 (-109)
private def a45 := f8 13 13 7 7 7 7 2 2
private def sx10 : List ChainStep := [⟨18,0,0,a43⟩,⟨37,0,0,a44⟩,⟨56,0,18,a45⟩]
private def b0 := f8 60 0 56 (-4) 0 56 (-4) 52
private def b1 := f8 60 0 56 60 0 56 (-4) 52
private def b2 := f8 (-228) (-208) (-112) (-53) 43 102 122 218
private def b3 := f8 241 178 130 114 114 102 116 106
private def b4 := f8 480 424 376 360 (-380) 0 338 352
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,9,b1⟩,⟨15,7,8,b2⟩,⟨7,(-10),0,b3⟩,⟨39,0,4,b4⟩]
private def b5 := f8 1510 1342 2217 1275 1833 1360 1359 1489
private def b6 := f8 (-1429) (-1421) (-1397) (-1389) (-1381) (-1357) (-1421) (-1466)
private def b7 := f8 (-64) (-72) (-119) (-180) 0 8 16 40
private def sy1 : List ChainStep := [⟨11,(-12),4,b5⟩,⟨5,5,0,b6⟩,⟨17,0,2,b7⟩]
private def b8 := f8 480 (-1612) 384 (-711) 48 24 0 (-24)
private def b9 := f8 480 456 384 120 96 24 0 (-24)
private def b10 := f8 24 24 24 24 24 24 24 24
private def b11 := f8 0 0 0 0 0 0 0 0
private def b12 := f8 0 0 0 0 0 0 0 0
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 6 6 6 6 6 6 6 6
private def sy2 : List ChainStep := [⟨27,(-5),0,b8⟩,⟨13,(-7),6,b9⟩,⟨6,0,0,b10⟩,⟨20,0,0,b11⟩,⟨34,0,0,b12⟩,⟨48,0,0,b13⟩,⟨62,0,6,b14⟩]
private def b15 := f8 304 200 96 0 0 96 192 288
private def b16 := f8 16 (-88) (-192) (-288) (-288) (-192) (-96) 0
private def b17 := f8 12 12 12 12 12 12 12 12
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 (-519) 0 0 0
private def b20 := f8 0 0 0 0 0 0 0 0
private def b21 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,(-7),0,b15⟩,⟨62,0,12,b16⟩,⟨6,(-5),0,b17⟩,⟨13,0,0,b18⟩,⟨27,0,0,b19⟩,⟨34,0,0,b20⟩,⟨48,0,0,b21⟩]
private def b22 := f8 1578 1763 1763 1772 1780 1780 1780 1789
private def b23 := f8 (-1797) (-1789) (-1789) (-1797) (-1797) (-1789) (-1789) (-1789)
private def b24 := f8 (-8) 0 (-8) (-8) (-8) 0 0 0
private def b25 := f8 0 (-8) (-8) (-8) 0 0 0 0
private def b26 := f8 (-8) (-8) (-8) (-8) (-8) (-8) (-8) 0
private def sy4 : List ChainStep := [⟨17,(-2),0,b22⟩,⟨8,0,0,b23⟩,⟨26,0,0,b24⟩,⟨44,0,0,b25⟩,⟨62,0,6,b26⟩]
private def b27 := f8 106 34 106 229 589 1093 139 2533
private def b28 := f8 (-34) (-34) (-34) (-34) (-34) (-34) (-34) (-34)
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def b31 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,5,18,b27⟩,⟨8,(-7),0,b28⟩,⟨17,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,0,b31⟩]
private def b32 := f8 280 188 72 (-8) 0 72 147 259
private def b33 := f8 28 (-64) (-179) (-992) (-252) (-179) (-67) 8
private def b34 := f8 (-4) 4 (-12) (-4) 4 (-12) 0 8
private def b35 := f8 1333 1317 1324 1333 1317 1324 1267 1353
private def sy6 : List ChainStep := [⟨19,(-7),0,b32⟩,⟨39,0,8,b33⟩,⟨9,7,0,b34⟩,⟨49,0,4,b35⟩]
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 2362 2362 2362 2362 2362 2362 2362 2362
private def b38 := f8 (-2362) (-2362) (-2362) (-2362) (-2362) (-2362) (-2362) (-2362)
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 0 0 0 0 0 0 0 0
private def sy7 : List ChainStep := [⟨21,0,0,b36⟩,⟨43,0,0,b37⟩,⟨10,0,0,b38⟩,⟨32,0,0,b39⟩,⟨54,0,10,b40⟩]
private def b41 := f8 (-4) 0 (-126) 0 0 (-4) 0 (-4)
private def b42 := f8 0 (-4) 0 (-4) (-4) 0 (-4) 0
private def b43 := f8 4 (-40) 4 48 48 4 (-40) 4
private def b44 := f8 44 88 44 0 0 44 88 44
private def sy8 : List ChainStep := [⟨25,0,0,b41⟩,⟨51,0,12,b42⟩,⟨12,0,0,b43⟩,⟨38,0,12,b44⟩]
private def b45 := f8 0 0 0 0 0 0 0 0
private def b46 := f8 (-464) (-216) (-216) (-216) (-216) (-216) (-216) (-216)
private def b47 := f8 144 232 232 232 232 232 232 144
private def sy9 : List ChainStep := [⟨16,0,0,b45⟩,⟨33,0,0,b46⟩,⟨50,0,16,b47⟩]
private def b48 := f8 0 0 0 0 0 0 0 0
private def b49 := f8 (-152) 0 0 (-48) 0 0 0 (-152)
private def b50 := f8 18 18 18 18 18 18 18 18
private def sy10 : List ChainStep := [⟨18,0,0,b48⟩,⟨37,0,0,b49⟩,⟨56,0,18,b50⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a10 (xIdx s) + a17 (xIdx s) + b10 (yIdx s) + b17 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a23 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 9 => a29 (xIdx s) + b34 (yIdx s)
  | 10 => a33 (xIdx s) + b38 (yIdx s)
  | 11 => a5 (xIdx s) + b5 (yIdx s)
  | 12 => a38 (xIdx s) + b43 (yIdx s)
  | 13 => a9 (xIdx s) + a18 (xIdx s) + b9 (yIdx s) + b18 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a40 (xIdx s) + b45 (yIdx s)
  | 17 => m2 s + a7 (xIdx s) + a24 (xIdx s) + b7 (yIdx s) + b22 (yIdx s) + b29 (yIdx s)
  | 18 => a43 (xIdx s) + b48 (yIdx s)
  | 19 => a27 (xIdx s) + b32 (yIdx s)
  | 20 => a11 (xIdx s) + a15 (xIdx s) + b11 (yIdx s) + b15 (yIdx s)
  | 21 => a31 (xIdx s) + b36 (yIdx s)
  | 22 => m3 s
  | 24 => m5 s
  | 25 => a36 (xIdx s) + b41 (yIdx s)
  | 26 => a22 (xIdx s) + b24 (yIdx s) + b27 (yIdx s)
  | 27 => m7 s + a8 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b19 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a34 (xIdx s) + b39 (yIdx s)
  | 33 => a41 (xIdx s) + b46 (yIdx s)
  | 34 => a12 (xIdx s) + a20 (xIdx s) + b12 (yIdx s) + b20 (yIdx s)
  | 37 => a44 (xIdx s) + b49 (yIdx s)
  | 38 => a39 (xIdx s) + b44 (yIdx s)
  | 39 => a4 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b33 (yIdx s)
  | 43 => a32 (xIdx s) + b37 (yIdx s)
  | 44 => m1 s + a25 (xIdx s) + b25 (yIdx s) + b30 (yIdx s)
  | 45 => m4 s
  | 48 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 49 => m6 s + a30 (xIdx s) + b35 (yIdx s)
  | 50 => a42 (xIdx s) + b47 (yIdx s)
  | 51 => a37 (xIdx s) + b42 (yIdx s)
  | 54 => a35 (xIdx s) + b40 (yIdx s)
  | 56 => a45 (xIdx s) + b50 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a14 (xIdx s) + a16 (xIdx s) + a26 (xIdx s) + b14 (yIdx s) + b16 (yIdx s) + b26 (yIdx s) + b31 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 550688 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s : Fin 64, okS s = true → okP 17 s = true → m2 s - 6 * ((X s + (-2)) ^ 2 + (Y s + (-2)) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m3 s1 + m4 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m5 s1 + m6 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s : Fin 64, okS s = true → okP 27 s = true → m7 s - 12 * ((X s + (-7)) ^ 2 + (Y s + (-5)) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ -410 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -188 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -1306 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ -16 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 353 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ -14 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 1329 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -10 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 44 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq53 : q 53 = 6) (hq55 : q 55 = 1) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_53 : i ≠ 53 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_53 (q.injective (Fin.ext e |>.trans hq53.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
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
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk53 : i = 53
    · subst hk53; rw [hq53]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk53 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 550688 + ∑ i : Fin 64, Mtot i (q i) := by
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
  have h2d_18 : m2 (q 17) - 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 0 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide)) (hokP 17)
    have hsx : Sx q 18 = X (q 17) + (-2) := by rw [Sx_18, hq35, hq53, Xf_48, Xf_6]; try ring
    have hsy : Sy q 18 = Y (q 17) + (-2) := by rw [Sy_18, hq35, hq53, Yf_48, Yf_6]; try ring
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
  have h2d_28 : m7 (q 27) - 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 0 := by
    have hb := b2_28_ok (q 27) (hokS 27 (by decide)) (hokP 27)
    have hsx : Sx q 28 = X (q 27) + (-7) := by rw [Sx_28, hq55, Xf_1]; try ring
    have hsy : Sy q 28 = Y (q 27) + (-5) := by rw [Sy_28, hq55, Yf_1]; try ring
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
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (16 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -410 := by
    convert chainVal_zero_le_dpList xq sx0 (-410) dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_1]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17)) - (4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ -188 := by
    convert chainVal_zero_le_dpList xq sx1 (-188) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq41, hq47, hq53, hq59, Xf_57, Xf_63, Xf_48, Xf_56, Xf_7, Xf_6, Xf_0]; ring
  have hcx_2 : (a8 (xq 27) + a9 (xq 13) + a10 (xq 6) + a11 (xq 20) + a12 (xq 34) + a13 (xq 48) + a14 (xq 62)) - (6 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_14, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_3 : (a15 (xq 20) + a16 (xq 62) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (12 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_5 : (a22 (xq 26) + a23 (xq 8) + a24 (xq 17) + a25 (xq 44) + a26 (xq 62)) - (18 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList xq sx5 (-6) dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, hq53, Xf_48, Xf_6]; ring
  have hcx_6 : (a27 (xq 19) + a28 (xq 39) + a29 (xq 9) + a30 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a31 (xq 21) + a32 (xq 43) + a33 (xq 10) + a34 (xq 32) + a35 (xq 54)) - (1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx7 2 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a36 (xq 25) + a37 (xq 51) + a38 (xq 12) + a39 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ -1306 := by
    convert chainVal_zero_le_dpList xq sx8 (-1306) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a40 (xq 16) + a41 (xq 33) + a42 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList xq sx9 (-16) dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a43 (xq 18) + a44 (xq 37) + a45 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (9 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 353 := by
    convert chainVal_zero_le_dpList yq sy0 353 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_1]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17)) - (4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq41, hq47, hq53, hq59, Yf_57, Yf_63, Yf_48, Yf_56, Yf_7, Yf_6, Yf_0]; ring
  have hcy_2 : (b8 (yq 27) + b9 (yq 13) + b10 (yq 6) + b11 (yq 20) + b12 (yq 34) + b13 (yq 48) + b14 (yq 62)) - (6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, hq55, Yf_56, Yf_1]; ring
  have hcy_3 : (b15 (yq 20) + b16 (yq 62) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq41, hq55, Yf_56, Yf_1]; ring
  have hcy_4 : (b22 (yq 17) + b23 (yq 8) + b24 (yq 26) + b25 (yq 44) + b26 (yq 62)) - (6 * Sy q 9 ^ 2) ≤ -14 := by
    convert chainVal_zero_le_dpList yq sy4 (-14) dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_9, hq35, hq53, Yf_48, Yf_6]; ring
  have hcy_5 : (b27 (yq 26) + b28 (yq 8) + b29 (yq 17) + b30 (yq 44) + b31 (yq 62)) - (18 * Sy q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, hq53, Yf_48, Yf_6]; ring
  have hcy_6 : (b32 (yq 19) + b33 (yq 39) + b34 (yq 9) + b35 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 1329 := by
    convert chainVal_zero_le_dpList yq sy6 1329 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b36 (yq 21) + b37 (yq 43) + b38 (yq 10) + b39 (yq 32) + b40 (yq 54)) - (10 * Sy q 11 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList yq sy7 (-10) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_8 : (b41 (yq 25) + b42 (yq 51) + b43 (yq 12) + b44 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList yq sy8 44 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b45 (yq 16) + b46 (yq 33) + b47 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b48 (yq 18) + b49 (yq 37) + b50 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 17)) + (m3 (q 22) + m4 (q 45)) + (m5 (q 24) + m6 (q 49)) + (m7 (q 27)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17)) + (a8 (xq 27) + a9 (xq 13) + a10 (xq 6) + a11 (xq 20) + a12 (xq 34) + a13 (xq 48) + a14 (xq 62)) + (a15 (xq 20) + a16 (xq 62) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 26) + a23 (xq 8) + a24 (xq 17) + a25 (xq 44) + a26 (xq 62)) + (a27 (xq 19) + a28 (xq 39) + a29 (xq 9) + a30 (xq 49)) + (a31 (xq 21) + a32 (xq 43) + a33 (xq 10) + a34 (xq 32) + a35 (xq 54)) + (a36 (xq 25) + a37 (xq 51) + a38 (xq 12) + a39 (xq 38)) + (a40 (xq 16) + a41 (xq 33) + a42 (xq 50)) + (a43 (xq 18) + a44 (xq 37) + a45 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17)) + (b8 (yq 27) + b9 (yq 13) + b10 (yq 6) + b11 (yq 20) + b12 (yq 34) + b13 (yq 48) + b14 (yq 62)) + (b15 (yq 20) + b16 (yq 62) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 17) + b23 (yq 8) + b24 (yq 26) + b25 (yq 44) + b26 (yq 62)) + (b27 (yq 26) + b28 (yq 8) + b29 (yq 17) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 19) + b33 (yq 39) + b34 (yq 9) + b35 (yq 49)) + (b36 (yq 21) + b37 (yq 43) + b38 (yq 10) + b39 (yq 32) + b40 (yq 54)) + (b41 (yq 25) + b42 (yq 51) + b43 (yq 12) + b44 (yq 38)) + (b45 (yq 16) + b46 (yq 33) + b47 (yq 50)) + (b48 (yq 18) + b49 (yq 37) + b50 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a10 (xq 6) + a17 (xq 6) + b10 (yq 6) + b17 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a23 (xq 8) + b23 (yq 8) + b28 (yq 8)) + (a29 (xq 9) + b34 (yq 9)) + (a33 (xq 10) + b38 (yq 10)) + (a5 (xq 11) + b5 (yq 11)) + (a38 (xq 12) + b43 (yq 12)) + (a9 (xq 13) + a18 (xq 13) + b9 (yq 13) + b18 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a40 (xq 16) + b45 (yq 16)) + (m2 (q 17) + a7 (xq 17) + a24 (xq 17) + b7 (yq 17) + b22 (yq 17) + b29 (yq 17)) + (a43 (xq 18) + b48 (yq 18)) + (a27 (xq 19) + b32 (yq 19)) + (a11 (xq 20) + a15 (xq 20) + b11 (yq 20) + b15 (yq 20)) + (a31 (xq 21) + b36 (yq 21)) + (m3 (q 22)) + 0 + (m5 (q 24)) + (a36 (xq 25) + b41 (yq 25)) + (a22 (xq 26) + b24 (yq 26) + b27 (yq 26)) + (m7 (q 27) + a8 (xq 27) + a19 (xq 27) + b8 (yq 27) + b19 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a34 (xq 32) + b39 (yq 32)) + (a41 (xq 33) + b46 (yq 33)) + (a12 (xq 34) + a20 (xq 34) + b12 (yq 34) + b20 (yq 34)) + 0 + 0 + (a44 (xq 37) + b49 (yq 37)) + (a39 (xq 38) + b44 (yq 38)) + (a4 (xq 39) + a28 (xq 39) + b4 (yq 39) + b33 (yq 39)) + 0 + 0 + 0 + (a32 (xq 43) + b37 (yq 43)) + (m1 (q 44) + a25 (xq 44) + b25 (yq 44) + b30 (yq 44)) + (m4 (q 45)) + 0 + 0 + (a13 (xq 48) + a21 (xq 48) + b13 (yq 48) + b21 (yq 48)) + (m6 (q 49) + a30 (xq 49) + b35 (yq 49)) + (a42 (xq 50) + b47 (yq 50)) + (a37 (xq 51) + b42 (yq 51)) + 0 + 0 + (a35 (xq 54) + b40 (yq 54)) + 0 + (a45 (xq 56) + b50 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a14 (xq 62) + a16 (xq 62) + a26 (xq 62) + b14 (yq 62) + b16 (yq 62) + b26 (yq 62) + b31 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 16 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 6 * Sx q 14 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2 + 18 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 9 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 9 ^ 2 + 18 * Sy q 27 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 36 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_18, h2d_23, h2d_25, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L1

namespace L2
private def U := f64 (f8 (-18836) (-17556) (-17156) (-15452) (-16916) 0 (-16690) (-3111)) (f8 (-14343) (-9910) (-17403) 1 1 (-15677) (-6070) (-5334)) (f8 0 1 (-16491) 1 (-2544) (-9860) (-17780) 76368) (f8 (-13019) (-9694) (-6572) 1 (-16283) 108976 (-16347) 1821) (f8 1 (-30711) 0 79920 (-18836) (-12943) 0 1) (f8 (-18836) 106624 (-18836) (-3778) 3162 (-13851) (-18836) 113680) (f8 (-16491) 1 (-12761) (-20636) (-18836) 1 0 77552) (f8 (-11604) (-12955) (-18836) 138768 (-18836) (-12059) 2547 3720)
private def V := f64 (f8 0 0 49617 43490 43490 49666 63722 0) (f8 63854 43526 33308 28764 28764 33336 43786 64101) (f8 49660 33308 24980 21396 21396 24980 33336 49730) (f8 43498 28764 21396 19348 19348 21396 28764 43568) (f8 43498 28764 21396 19348 19348 21396 28764 43568) (f8 49660 33343 24988 21396 21396 25016 33372 49730) (f8 0 43786 33343 28764 28764 33372 43626 64208) (f8 0 0 49745 43562 43611 49773 64407 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 1 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 53 && s.val == 6) && !(i.val == 53 && s.val == 55)
private def m0 := f64 (f8 0 0 4896 4000 3232 2592 2080 0) (f8 6560 5408 4384 3488 2720 2080 1568 1184) (f8 6176 5024 4000 3104 2336 1696 1184 800) (f8 5920 4768 3744 2848 2080 1440 928 544) (f8 5792 4640 3616 2720 1952 1312 800 416) (f8 5792 4640 3616 2720 1952 1312 800 416) (f8 0 4768 3744 2848 2080 1440 928 544) (f8 0 0 4000 3104 2336 1696 1184 0)
private def m1 := f64 (f8 0 0 (-348) (-220) (-220) (-348) (-220) 0) (f8 (-384) (-256) (-220) (-3350) (-348) (-256) (-128) (-256)) (f8 (-310) (-384) (-256) (-92) (-7886) (-384) (-256) (-384)) (f8 (-182) (-3350) (-128) 256 (-128) (-256) (-3350) (-256)) (f8 (-84) (-128) 0 (-11790) (-11790) (-384) (-3350) (-228)) (f8 (-212) (-1977) (-128) 256 (-7886) (-5554) (-2006) (-356)) (f8 0 (-516) (-388) (-3350) 0 (-2006) (-356) (-484)) (f8 0 0 (-516) (-132) (-128) (-256) (-228) 0)
private def m2 := f64 (f8 0 0 256 128 132 260 644 0) (f8 484 356 128 0 (-8173) 0 384 241) (f8 356 484 256 (-15206) (-256) (-128) 256 212) (f8 228 356 384 (-20356) (-128) 0 128 84) (f8 256 384 256 (-20356) (-256) (-15108) 256 (-825)) (f8 384 256 384 (-15108) (-15108) (-11432) 384 310) (f8 0 128 256 348 (-7924) (-5236) 256 384) (f8 0 0 348 220 (-786) 348 384 0)
private def m3 := f64 (f8 0 0 131 45 (-662) 0 86 0) (f8 303 45 (-127) (-5962) (-6019) (-3753) 0 86) (f8 131 (-127) (-299) (-384) (-384) (-9768) (-127) 86) (f8 45 (-213) (-384) (-470) (-470) (-384) (-5657) 0) (f8 45 (-213) (-12846) (-470) (-470) (-384) (-213) 0) (f8 131 (-4142) (-299) (-384) (-384) (-299) (-127) 86) (f8 0 45 (-127) (-213) (-213) (-127) 45 172) (f8 0 0 131 45 45 131 258 0)
private def m4 := f64 (f8 0 0 (-470) (-556) (-556) (-470) 0 0) (f8 45 (-213) (-384) (-470) (-470) (-384) (-213) 0) (f8 (-41) (-299) (-470) (-556) (-556) (-470) (-299) (-973)) (f8 (-41) (-299) (-20203) (-556) (-556) (-19702) (-11665) (-430)) (f8 (-41) (-299) (-20289) (-26007) (-556) (-19788) (-470) (-515)) (f8 45 (-213) (-384) (-470) (-556) (-556) (-470) (-515)) (f8 0 (-41) (-213) (-384) (-470) (-470) (-384) 0) (f8 0 0 (-1457) (-213) (-299) (-984) (-213) 0)
private def m5 := f64 (f8 0 0 218 145 109 109 145 0) (f8 254 145 73 36 (-7267) 0 36 109) (f8 145 36 (-36) (-73) (-13732) (-10403) (-36) 22) (f8 73 (-36) (-13753) (-18590) (-145) (-109) (-7045) 0) (f8 36 (-73) (-13753) (-182) (-182) (-145) (-73) 0) (f8 36 (-73) (-10425) (-182) (-13718) (-10425) (-4733) 36) (f8 0 (-36) (-109) (-145) (-145) (-109) (-36) 0) (f8 0 0 (-36) (-73) (-73) (-36) (-36) 0)
private def m6 := f64 (f8 0 0 (-1921) 182 145 145 145 0) (f8 327 218 (-9571) 73 36 36 36 73) (f8 218 (-8176) 36 0 (-16836) (-36) (-7871) 0) (f8 145 36 (-18302) (-21036) (-73) (-73) (-73) (-36)) (f8 109 (-9830) (-18302) (-109) (-109) (-73) (-73) (-36)) (f8 73 (-36) (-15695) (-145) (-145) (-14257) (-36) 0) (f8 0 (-36) (-109) (-9703) (-145) (-8063) (-36) 73) (f8 0 0 (-73) (-109) (-109) (-73) 0 0)
private def m7 := f64 (f8 0 0 (-6780) (-4110) 0 (-352) (-13974) 0) (f8 (-14106) (-4146) (-224) 352 352 0 (-4405) 928) (f8 (-6823) 480 832 704 704 576 224 249) (f8 (-4117) 249 704 1408 1056 704 249 (-4188)) (f8 0 352 704 1500 (-704) 704 352 (-4188)) (f8 352 (-875) 796 704 704 540 (-903) (-6894)) (f8 0 (-455) (-103) 249 352 (-903) (-4245) (-14459)) (f8 0 0 (-455) (-4181) (-4231) (-6937) (-516) 0)
private def m8 := f64 (f8 0 0 352 0 103 455 807 0) (f8 1220 (-1674) (-188) (-352) (-352) (-444) (-92) 0) (f8 (-3328) (-188) (-540) (-1945) (-1148) (-796) (-444) (-3399)) (f8 0 (-352) (-1945) (-1148) (-4377) (-1945) (-352) 0) (f8 103 (-352) (-704) (-1056) (-4377) (-1945) (-352) 103) (f8 (-3328) (-224) (-576) (-704) (-1945) (-1084) (-480) (-3399)) (f8 0 (-576) (-224) (-352) (-352) (-480) (-128) (-8916)) (f8 0 0 352 0 0 (-3442) 928 0)
private def m9 := f64 (f8 0 0 64 (-71) 249 57 377 0) (f8 384 249 384 249 569 377 57 356) (f8 64 384 889 0 0 676 356 36) (f8 (-78) 242 1202 0 960 (-2297) 676 356) (f8 242 562 0 0 1280 960 356 36) (f8 (-1376) 348 0 0 1308 640 320 (-1447)) (f8 0 480 348 178 498 320 0 (-320)) (f8 0 0 28 (-142) 178 0 320 0)
private def m10 := f64 (f8 0 0 249 71 391 221 89 0) (f8 569 249 (-419) (-739) (-419) (-3353) (-231) 89) (f8 249 (-71) (-8288) (-1059) (-739) 221 (-99) 221) (f8 214 (-391) (-711) (-1031) (-15939) (-11338) (-5134) 7) (f8 (-106) (-5479) (-391) (-16067) (-16003) (-11402) (-5198) 327) (f8 214 (-106) (-8330) (-11431) (-11367) (-640) (-320) 185) (f8 0 192 (-128) (-320) 0 (-320) 0 (-916)) (f8 0 0 192 (-316) 320 185 320 0)
private def m11 := f64 (f8 0 0 192 (-3207) (-3207) (-5543) 0 0) (f8 640 (-3242) (-256) 0 0 (-284) 0 448) (f8 (-5536) (-256) 192 0 0 (-57) (-448) 0) (f8 (-3214) 0 448 (-2105) (-2105) (-313) 0 0) (f8 (-3214) 0 448 0 896 (-313) 0 (-3285)) (f8 (-896) (-448) 0 (-313) 448 (-92) (-448) 0) (f8 0 (-1188) (-740) 0 0 (-768) (-3342) 0) (f8 0 0 (-5621) (-3278) (-3328) 0 448 0)
private def m12 := f64 (f8 0 0 (-1397) 448 448 896 1636 0) (f8 (-5907) (-170) 448 0 0 448 896 (-6153)) (f8 (-1440) 448 0 (-448) (-2361) (-1081) 448 896) (f8 448 0 (-448) (-5177) (-448) (-2361) 0 448) (f8 0 0 (-2361) (-5177) (-5177) (-2361) 0 448) (f8 0 448 (-1088) (-2361) (-2361) (-1116) 256 (-1511)) (f8 0 0 284 0 0 256 (-270) (-6260)) (f8 0 0 (-1525) 448 (-256) (-1554) (-6459) 0)
private def m13 := f64 (f8 0 0 480 (-2343) 0 (-4551) (-10671) 0) (f8 846 366 96 480 480 0 (-2638) 960) (f8 480 0 295 775 960 480 0 480) (f8 0 480 0 480 1735 (-89) 480 0) (f8 0 480 480 960 1255 (-89) 480 (-2421)) (f8 (-4544) 0 480 480 775 480 (-160) 266) (f8 0 (-480) 0 480 480 (-160) 266 (-214)) (f8 0 0 (-480) 0 0 (-4658) 746 0)
private def m14 := f64 (f8 0 0 (-1365) 0 0 480 960 0) (f8 214 (-266) 0 (-480) (-480) 0 480 (-5865)) (f8 (-1408) 0 (-480) (-775) (-480) (-480) 0 480) (f8 0 (-480) (-775) (-1255) (-6041) (-480) (-480) 0) (f8 0 (-480) (-1255) (-1735) (-1255) 0 (-480) 0) (f8 (-480) 0 (-775) (-1255) (-775) (-295) 0 (-480)) (f8 0 (-480) 0 (-480) (-480) (-96) (-366) (-5972)) (f8 0 0 480 0 0 (-480) 0 0)
private def m15 := f64 (f8 0 0 62 (-77) (-216) (-77) 62 0) (f8 757 340 201 62 (-77) 62 20 159) (f8 876 479 340 201 62 (-10733) (-119) 20) (f8 1015 618 479 340 201 62 20 (-119)) (f8 876 (-6081) 618 556 417 (-14256) 159 20) (f8 737 876 757 695 556 417 (-5046) (-119)) (f8 0 834 695 556 417 556 139 0) (f8 0 0 834 695 556 695 278 0)
private def m16 := f64 (f8 0 0 (-695) (-556) (-695) (-834) (-695) 0) (f8 0 (-417) (-556) (-417) (-556) (-695) (-834) (-695)) (f8 119 (-278) (-417) (-556) (-695) (-757) (-876) (-737)) (f8 (-20) (-159) (-278) (-417) (-556) (-618) (-737) (-876)) (f8 119 (-20) (-139) (-278) (-417) (-479) (-876) (-1015)) (f8 (-20) 119 77 (-62) (-201) (-340) (-737) (-876)) (f8 0 (-20) (-62) 77 (-62) (-201) (-618) (-757)) (f8 0 0 77 216 77 (-62) (-479) 0)
private def a0 := f8 580 320 60 (-199) 0 199 (-60) (-320)
private def a1 := f8 (-673) (-933) (-1193) (-1453) (-1254) (-1054) (-1314) (-1574)
private def a2 := f8 2197 2048 1671 1522 1145 994 617 468
private def a3 := f8 505 441 420 427 434 420 405 384
private def a4 := f8 3190 3169 1731 0 0 1710 3133 3069
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,29,a1⟩,⟨15,(-7),32,a2⟩,⟨7,0,0,a3⟩,⟨39,0,16,a4⟩]
private def a5 := f8 (-772) (-828) (-384) (-686) (-128) 0 (-28) 4
private def a6 := f8 (-96) 0 32 4 132 260 388 516
private def a7 := f8 (-1223) (-1191) (-1159) (-1589) (-996) (-868) (-740) (-612)
private def a8 := f8 (-356) (-256) (-288) (-256) (-160) 0 (-2122) 288
private def sx1 : List ChainStep := [⟨11,(-2),0,a5⟩,⟨5,14,0,a6⟩,⟨17,0,0,a7⟩,⟨53,0,8,a8⟩]
private def a9 := f8 581 107 (-243) (-186) (-1441) 352 0 (-103)
private def a10 := f8 (-249) (-160) (-71) 153 153 (-441) 0 89
private def a11 := f8 14 14 14 7 7 7 7 0
private def a12 := f8 7 0 (-57) 0 0 (-7) (-7) (-7)
private def a13 := f8 338 330 330 330 330 323 323 323
private def a14 := f8 7 7 7 0 0 0 0 (-7)
private def a15 := f8 14 7 7 7 7 0 0 0
private def sx2 : List ChainStep := [⟨27,(-7),48,a9⟩,⟨13,7,24,a10⟩,⟨6,0,0,a11⟩,⟨20,0,0,a12⟩,⟨34,0,0,a13⟩,⟨48,0,0,a14⟩,⟨62,0,24,a15⟩]
private def a16 := f8 (-505) (-1273) (-1657) (-1823) (-1823) (-1706) (-671) (-561)
private def a17 := f8 1823 1657 881 505 505 889 1657 2270
private def a18 := f8 48 48 48 48 48 48 48 (-3415)
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 10628 10628 10628 10628 10628 10628 10628 10628
private def a21 := f8 (-10628) (-10628) (-10628) (-10628) (-10628) (-10628) (-10628) (-10628)
private def a22 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,7,0,a16⟩,⟨62,0,48,a17⟩,⟨6,(-7),0,a18⟩,⟨13,0,0,a19⟩,⟨27,0,0,a20⟩,⟨34,0,0,a21⟩,⟨48,0,0,a22⟩]
private def a23 := f8 0 (-318) (-490) (-788) (-886) (-782) (-1274) (-740)
private def a24 := f8 782 886 568 396 98 0 106 318
private def a25 := f8 (-63) (-255) (-277) (-352) (-352) (-312) (-312) (-504)
private def a26 := f8 228 228 (-514) (-62) (-62) (-62) (-22) (-120)
private def a27 := f8 13 13 (-179) (-277) (-277) (-277) (-236) (-334)
private def a28 := f8 358 166 24 24 24 24 11 (-181)
private def sx4 : List ChainStep := [⟨17,5,0,a23⟩,⟨53,0,13,a24⟩,⟨8,0,0,a25⟩,⟨26,0,0,a26⟩,⟨44,0,0,a27⟩,⟨62,0,24,a28⟩]
private def a29 := f8 (-644) (-356) 452 274 562 0 (-288) (-418)
private def a30 := f8 130 0 (-562) (-850) (-562) (-740) (-452) 356
private def a31 := f8 288 288 288 288 288 288 288 288
private def a32 := f8 0 (-558) 0 0 0 0 0 0
private def a33 := f8 0 0 0 0 0 0 0 0
private def a34 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a29⟩,⟨53,0,72,a30⟩,⟨8,5,0,a31⟩,⟨17,0,0,a32⟩,⟨44,0,0,a33⟩,⟨62,0,0,a34⟩]
private def a35 := f8 (-39) (-177) (-680) (-943) (-943) (-695) (-411) 0
private def a36 := f8 1361 766 262 0 0 284 695 943
private def a37 := f8 20 (-44) (-72) (-8) (-8) (-86) (-115) (-51)
private def a38 := f8 (-1610) (-1674) (-1717) (-1717) (-1653) (-1681) (-1745) (-1681)
private def sx6 : List ChainStep := [⟨19,(-7),0,a35⟩,⟨39,0,27,a36⟩,⟨9,7,0,a37⟩,⟨49,0,16,a38⟩]
private def a39 := f8 36 193 (-260) 193 191 33 70 (-88)
private def a40 := f8 123 (-34) 2 (-155) (-172) 0 (-158) 0
private def a41 := f8 0 0 0 (-36) (-36) (-36) (-36) (-71)
private def a42 := f8 0 0 0 (-36) (-36) (-36) (-36) (-71)
private def a43 := f8 76 40 (-74) 40 40 (-110) 4 4
private def sx7 : List ChainStep := [⟨21,0,0,a39⟩,⟨43,0,39,a40⟩,⟨10,0,0,a41⟩,⟨32,0,0,a42⟩,⟨54,0,40,a43⟩]
private def a44 := f8 (-98) 0 (-154) 0 2 (-152) (-202) (-207)
private def a45 := f8 17363 17358 17308 17153 17074 17310 17156 17254
private def a46 := f8 (-17191) (-17156) (-17120) (-17085) (-17120) (-17156) (-17191) (-17227)
private def a47 := f8 (-12364) (-12399) (-12435) (-12470) (-12506) (-12470) (-12435) (-12762)
private def sx8 : List ChainStep := [⟨25,0,0,a44⟩,⟨51,0,47,a45⟩,⟨12,0,0,a46⟩,⟨38,0,48,a47⟩]
private def a48 := f8 (-4138) 71 36 36 36 36 0 0
private def a49 := f8 (-903) 36 36 0 0 0 0 (-36)
private def a50 := f8 28 28 28 (-7) (-7) (-7) (-7) (-341)
private def sx9 : List ChainStep := [⟨16,0,0,a48⟩,⟨33,0,0,a49⟩,⟨50,0,64,a50⟩]
private def a51 := f8 (-36) 36 7 0 0 0 0 0
private def a52 := f8 (-36) 36 36 0 0 0 0 0
private def a53 := f8 72 22 36 36 36 36 1 1
private def sx10 : List ChainStep := [⟨18,0,0,a51⟩,⟨37,0,0,a52⟩,⟨56,0,72,a53⟩]
private def b0 := f8 (-448) (-1206) (-111) (-201) (-217) 0 120 337
private def b1 := f8 (-337) (-217) 0 (-90) (-107) 111 230 448
private def b2 := f8 (-775) (-669) (-334) 0 334 669 1003 1337
private def b3 := f8 (-8429) (-8735) (-8784) (-8834) (-8884) (-8905) (-8884) (-8884)
private def b4 := f8 10135 9986 9794 6668 6618 8357 9659 9680
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,29,b1⟩,⟨15,7,32,b2⟩,⟨7,(-10),0,b3⟩,⟨39,0,16,b4⟩]
private def b5 := f8 (-6732) (-6105) (-5021) (-3983) (-3951) (-2753) (-2525) (-1426)
private def b6 := f8 (-11884) (-11852) (-11820) (-11788) (-11794) (-11848) (-11880) (-11972)
private def b7 := f8 13185 13217 13185 13178 13210 13242 12946 13306
private def b8 := f8 0 (-96) (-128) (-96) (-1837) (-365) 4 36
private def sy1 : List ChainStep := [⟨11,(-12),0,b5⟩,⟨5,0,0,b6⟩,⟨17,0,0,b7⟩,⟨53,0,8,b8⟩]
private def b9 := f8 7392 5184 3360 1920 864 192 (-96) 0
private def b10 := f8 864 768 672 576 480 (-128) 96 0
private def b11 := f8 96 96 96 96 96 96 96 96
private def b12 := f8 0 0 0 0 0 0 0 0
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,(-5),48,b9⟩,⟨13,(-7),24,b10⟩,⟨6,0,0,b11⟩,⟨20,0,0,b12⟩,⟨34,0,0,b13⟩,⟨48,0,0,b14⟩,⟨62,0,0,b15⟩]
private def b16 := f8 71 (-96) (-864) (-1248) (-1248) (-1152) (-768) 0
private def b17 := f8 1410 1152 384 0 0 0 1152 1248
private def b18 := f8 48 48 48 48 48 48 48 (-3429)
private def b19 := f8 6756 6756 6756 6756 6756 6756 6756 6756
private def b20 := f8 (-6756) (-6756) (-6756) (-6756) (-9000) (-6756) (-6756) (-6756)
private def b21 := f8 0 0 0 0 0 0 0 0
private def b22 := f8 0 0 0 0 0 0 0 (-3477)
private def sy3 : List ChainStep := [⟨20,(-7),0,b16⟩,⟨62,0,48,b17⟩,⟨6,(-5),0,b18⟩,⟨13,0,0,b19⟩,⟨27,0,0,b20⟩,⟨34,0,0,b21⟩,⟨48,0,24,b22⟩]
private def b23 := f8 (-10551) (-11121) (-11134) (-11240) (-11216) (-11110) (-11004) (-10897)
private def b24 := f8 11628 11058 11045 10939 10963 11069 11176 11282
private def b25 := f8 (-24) 0 0 (-53) (-156) (-28) (-28) (-28)
private def b26 := f8 (-48) (-24) (-77) (-77) (-77) (-53) (-53) (-81)
private def b27 := f8 (-24) (-24) (-24) (-53) (-53) (-53) (-53) (-28)
private def b28 := f8 0 0 0 0 0 0 24 (-28)
private def sy4 : List ChainStep := [⟨17,(-7),0,b23⟩,⟨53,0,13,b24⟩,⟨8,0,0,b25⟩,⟨26,0,0,b26⟩,⟨44,0,0,b27⟩,⟨62,0,6,b28⟩]
private def b29 := f8 (-288) 0 288 664 376 88 110 (-178)
private def b30 := f8 (-974) (-1262) (-1240) (-1528) (-1816) (-1528) (-1152) (-864)
private def b31 := f8 1152 1152 1152 1152 1152 1152 1152 1152
private def b32 := f8 0 0 0 0 0 0 0 0
private def b33 := f8 0 0 0 0 0 0 0 0
private def b34 := f8 808 808 808 808 808 808 808 808
private def sy5 : List ChainStep := [⟨26,0,0,b29⟩,⟨53,0,72,b30⟩,⟨8,(-7),0,b31⟩,⟨17,0,0,b32⟩,⟨44,0,0,b33⟩,⟨62,0,17,b34⟩]
private def b35 := f8 2967 2613 2260 1976 1976 2231 2521 2896
private def b36 := f8 (-1942) (-2295) (-2649) (-2932) (-2932) (-2677) (-2302) (-2012)
private def b37 := f8 21 28 (-36) 0 0 (-64) 0 36
private def b38 := f8 64 0 0 36 (-28) (-21) (-281) 22
private def sy6 : List ChainStep := [⟨19,(-7),0,b35⟩,⟨39,0,27,b36⟩,⟨9,7,0,b37⟩,⟨49,0,16,b38⟩]
private def b39 := f8 (-619) (-541) (-571) (-414) (-456) (-998) (-631) (-697)
private def b40 := f8 66 0 (-17) (-174) (-217) (-59) (-90) (-12)
private def b41 := f8 (-3259) 659 659 631 631 631 602 602
private def b42 := f8 (-12092) (-12092) (-12092) (-12120) (-12120) (-12120) (-12120) (-12148)
private def b43 := f8 (-11138) (-11166) (-11166) (-11166) (-11166) (-11194) (-11230) (-11208)
private def sy7 : List ChainStep := [⟨21,0,0,b39⟩,⟨43,0,39,b40⟩,⟨10,0,0,b41⟩,⟨32,0,0,b42⟩,⟨54,0,40,b43⟩]
private def b44 := f8 (-197) (-56) (-210) (-56) (-98) (-252) (-116) (-270)
private def b45 := f8 73 (-248) 56 (-98) (-141) 13 (-141) 0
private def b46 := f8 161 197 232 268 239 204 168 (-4048)
private def b47 := f8 107 71 36 0 (-28) 7 43 78
private def sy8 : List ChainStep := [⟨25,0,0,b44⟩,⟨51,0,47,b45⟩,⟨12,0,0,b46⟩,⟨38,0,48,b47⟩]
private def b48 := f8 (-21133) (-17151) (-16952) (-16952) (-16952) (-16952) (-16980) (-16980)
private def b49 := f8 16952 16952 16952 16924 16924 16924 16924 16924
private def b50 := f8 369 369 369 341 341 341 341 0
private def sy9 : List ChainStep := [⟨16,0,0,b48⟩,⟨33,0,0,b49⟩,⟨50,0,64,b50⟩]
private def b51 := f8 (-3406) 28 28 14 0 0 0 (-14)
private def b52 := f8 (-554) 0 0 (-14) (-28) (-28) (-28) (-43)
private def b53 := f8 71 57 42 42 42 28 14 0
private def sy10 : List ChainStep := [⟨18,0,0,b51⟩,⟨37,0,0,b52⟩,⟨56,0,72,b53⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a11 (xIdx s) + a18 (xIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a25 (xIdx s) + a31 (xIdx s) + b25 (yIdx s) + b31 (yIdx s)
  | 9 => a37 (xIdx s) + b37 (yIdx s)
  | 10 => a41 (xIdx s) + b41 (yIdx s)
  | 11 => m0 s + a5 (xIdx s) + b5 (yIdx s)
  | 12 => a46 (xIdx s) + b46 (yIdx s)
  | 13 => a10 (xIdx s) + a19 (xIdx s) + b10 (yIdx s) + b19 (yIdx s)
  | 14 => m1 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a48 (xIdx s) + b48 (yIdx s)
  | 17 => m3 s + a7 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 18 => a51 (xIdx s) + b51 (yIdx s)
  | 19 => m5 s + a35 (xIdx s) + b35 (yIdx s)
  | 20 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 21 => a39 (xIdx s) + b39 (yIdx s)
  | 22 => m7 s
  | 24 => m9 s
  | 25 => a44 (xIdx s) + b44 (yIdx s)
  | 26 => a26 (xIdx s) + a29 (xIdx s) + b26 (yIdx s) + b29 (yIdx s)
  | 27 => a9 (xIdx s) + a20 (xIdx s) + b9 (yIdx s) + b20 (yIdx s)
  | 28 => m11 s
  | 30 => m13 s
  | 31 => m15 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a42 (xIdx s) + b42 (yIdx s)
  | 33 => a49 (xIdx s) + b49 (yIdx s)
  | 34 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b21 (yIdx s)
  | 37 => a52 (xIdx s) + b52 (yIdx s)
  | 38 => a47 (xIdx s) + b47 (yIdx s)
  | 39 => m6 s + a4 (xIdx s) + a36 (xIdx s) + b4 (yIdx s) + b36 (yIdx s)
  | 43 => a40 (xIdx s) + b40 (yIdx s)
  | 44 => m2 s + a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 45 => m8 s
  | 48 => a14 (xIdx s) + a22 (xIdx s) + b14 (yIdx s) + b22 (yIdx s)
  | 49 => m10 s + a38 (xIdx s) + b38 (yIdx s)
  | 50 => a50 (xIdx s) + b50 (yIdx s)
  | 51 => a45 (xIdx s) + b45 (yIdx s)
  | 53 => m4 s + a8 (xIdx s) + a24 (xIdx s) + a30 (xIdx s) + b8 (yIdx s) + b24 (yIdx s) + b30 (yIdx s)
  | 54 => a43 (xIdx s) + b43 (yIdx s)
  | 56 => a53 (xIdx s) + b53 (yIdx s)
  | 57 => m12 s
  | 61 => m14 s
  | 62 => a15 (xIdx s) + a17 (xIdx s) + a28 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b17 (yIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 63 => m16 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2236698 := by decide +kernel
private lemma b2_12_ok : ∀ s : Fin 64, okS s = true → okP 11 s = true → m0 s - 16 * ((X s + (-2)) ^ 2 + (Y s + (-12)) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m1 s1 + m2 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 17 s1 = true → okP 53 s2 = true → m3 s1 + m4 s2 - 10 * ((X s1 + X s2 + 5) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -437 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m5 s1 + m6 s2 - 4 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -65 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m7 s1 + m8 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m9 s1 + m10 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 250 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m11 s1 + m12 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m13 s1 + m14 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m15 s1 + m16 s2 - 34 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 15 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 3052 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ -1447 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -24 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 13 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -1623 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -12433 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ -24 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 12 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 791 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 11 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -23296 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 45 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 277 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -29 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq55 : q 55 = 1) (hq59 : q 59 = 0) (hne_53_6 : q 53 ≠ 6) (hne_53_55 : q 53 ≠ 55) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 53 then Or.inr (fun e => hne_53_6 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 53 then Or.inr (fun e => hne_53_55 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2236698 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) - 16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 0 := by
    have hb := b2_12_ok (q 11) (hokS 11 (by decide)) (hokP 11)
    have hsx : Sx q 12 = X (q 11) + (-2) := by rw [Sx_12, hq23, hq35, hq47, hq59, Xf_57, Xf_48, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + (-12) := by rw [Sy_12, hq23, hq35, hq47, hq59, Yf_57, Yf_48, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m1 (q 14) + m2 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_18 : m3 (q 17) + m4 (q 53) - 10 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ -437 := by
    have hb := b2_18_ok (q 17) (q 53) (fun e => (by decide : (17 : Fin 64) ≠ 53) (q.injective e)) (hokS 17 (by decide)) (hokS 53 (by decide)) (hokP 17) (hokP 53)
    have hsx : Sx q 18 = X (q 17) + X (q 53) + 5 := by rw [Sx_18, hq35, Xf_48]; try ring
    have hsy : Sy q 18 = Y (q 17) + Y (q 53) + (-7) := by rw [Sy_18, hq35, Yf_48]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m5 (q 19) + m6 (q 39) - 4 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -65 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m7 (q 22) + m8 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m9 (q 24) + m10 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 250 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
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
  have h2d_32 : m15 (q 31) + m16 (q 63) - 34 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 15 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (29 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 3052 := by
    convert chainVal_zero_le_dpList xq sx0 3052 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_1]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 53)) - (8 * Sx q 6 ^ 2) ≤ -1447 := by
    convert chainVal_zero_le_dpList xq sx1 (-1447) dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq35, hq41, hq47, hq59, Xf_57, Xf_63, Xf_48, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a9 (xq 27) + a10 (xq 13) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48) + a15 (xq 62)) - (48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList xq sx2 (-24) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_3 : (a16 (xq 20) + a17 (xq 62) + a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq41, hq55, Xf_56, Xf_1]; ring
  have hcx_4 : (a23 (xq 17) + a24 (xq 53) + a25 (xq 8) + a26 (xq 26) + a27 (xq 44) + a28 (xq 62)) - (13 * Sx q 18 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx4 13 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_48]; ring
  have hcx_5 : (a29 (xq 26) + a30 (xq 53) + a31 (xq 8) + a32 (xq 17) + a33 (xq 44) + a34 (xq 62)) - (72 * Sx q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_48]; ring
  have hcx_6 : (a35 (xq 19) + a36 (xq 39) + a37 (xq 9) + a38 (xq 49)) - (27 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ -1623 := by
    convert chainVal_zero_le_dpList xq sx6 (-1623) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a39 (xq 21) + a40 (xq 43) + a41 (xq 10) + a42 (xq 32) + a43 (xq 54)) - (39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx7 2 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a44 (xq 25) + a45 (xq 51) + a46 (xq 12) + a47 (xq 38)) - (47 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ -12433 := by
    convert chainVal_zero_le_dpList xq sx8 (-12433) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a48 (xq 16) + a49 (xq 33) + a50 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx9 1 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a51 (xq 18) + a52 (xq 37) + a53 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx10 1 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (29 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy0 3 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_1]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 53)) - (8 * Sy q 6 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq35, hq41, hq47, hq59, Yf_57, Yf_63, Yf_48, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b9 (yq 27) + b10 (yq 13) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48) + b15 (yq 62)) - (48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, hq41, hq55, Yf_56, Yf_1]; ring
  have hcy_3 : (b16 (yq 20) + b17 (yq 62) + b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList yq sy3 (-24) dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, hq55, Yf_56, Yf_1]; ring
  have hcy_4 : (b23 (yq 17) + b24 (yq 53) + b25 (yq 8) + b26 (yq 26) + b27 (yq 44) + b28 (yq 62)) - (13 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy4 12 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_48]; ring
  have hcy_5 : (b29 (yq 26) + b30 (yq 53) + b31 (yq 8) + b32 (yq 17) + b33 (yq 44) + b34 (yq 62)) - (72 * Sy q 27 ^ 2 + 17 * Sy q 9 ^ 2) ≤ 791 := by
    convert chainVal_zero_le_dpList yq sy5 791 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_48]; ring
  have hcy_6 : (b35 (yq 19) + b36 (yq 39) + b37 (yq 9) + b38 (yq 49)) - (27 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList yq sy6 11 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b39 (yq 21) + b40 (yq 43) + b41 (yq 10) + b42 (yq 32) + b43 (yq 54)) - (39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -23296 := by
    convert chainVal_zero_le_dpList yq sy7 (-23296) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b44 (yq 25) + b45 (yq 51) + b46 (yq 12) + b47 (yq 38)) - (47 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 45 := by
    convert chainVal_zero_le_dpList yq sy8 45 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b48 (yq 16) + b49 (yq 33) + b50 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ 277 := by
    convert chainVal_zero_le_dpList yq sy9 277 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b51 (yq 18) + b52 (yq 37) + b53 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ -29 := by
    convert chainVal_zero_le_dpList yq sy10 (-29) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11)) + (m1 (q 14) + m2 (q 44)) + (m3 (q 17) + m4 (q 53)) + (m5 (q 19) + m6 (q 39)) + (m7 (q 22) + m8 (q 45)) + (m9 (q 24) + m10 (q 49)) + (m11 (q 28) + m12 (q 57)) + (m13 (q 30) + m14 (q 61)) + (m15 (q 31) + m16 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 53)) + (a9 (xq 27) + a10 (xq 13) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48) + a15 (xq 62)) + (a16 (xq 20) + a17 (xq 62) + a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 17) + a24 (xq 53) + a25 (xq 8) + a26 (xq 26) + a27 (xq 44) + a28 (xq 62)) + (a29 (xq 26) + a30 (xq 53) + a31 (xq 8) + a32 (xq 17) + a33 (xq 44) + a34 (xq 62)) + (a35 (xq 19) + a36 (xq 39) + a37 (xq 9) + a38 (xq 49)) + (a39 (xq 21) + a40 (xq 43) + a41 (xq 10) + a42 (xq 32) + a43 (xq 54)) + (a44 (xq 25) + a45 (xq 51) + a46 (xq 12) + a47 (xq 38)) + (a48 (xq 16) + a49 (xq 33) + a50 (xq 50)) + (a51 (xq 18) + a52 (xq 37) + a53 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 53)) + (b9 (yq 27) + b10 (yq 13) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48) + b15 (yq 62)) + (b16 (yq 20) + b17 (yq 62) + b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 17) + b24 (yq 53) + b25 (yq 8) + b26 (yq 26) + b27 (yq 44) + b28 (yq 62)) + (b29 (yq 26) + b30 (yq 53) + b31 (yq 8) + b32 (yq 17) + b33 (yq 44) + b34 (yq 62)) + (b35 (yq 19) + b36 (yq 39) + b37 (yq 9) + b38 (yq 49)) + (b39 (yq 21) + b40 (yq 43) + b41 (yq 10) + b42 (yq 32) + b43 (yq 54)) + (b44 (yq 25) + b45 (yq 51) + b46 (yq 12) + b47 (yq 38)) + (b48 (yq 16) + b49 (yq 33) + b50 (yq 50)) + (b51 (yq 18) + b52 (yq 37) + b53 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a11 (xq 6) + a18 (xq 6) + b11 (yq 6) + b18 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a25 (xq 8) + a31 (xq 8) + b25 (yq 8) + b31 (yq 8)) + (a37 (xq 9) + b37 (yq 9)) + (a41 (xq 10) + b41 (yq 10)) + (m0 (q 11) + a5 (xq 11) + b5 (yq 11)) + (a46 (xq 12) + b46 (yq 12)) + (a10 (xq 13) + a19 (xq 13) + b10 (yq 13) + b19 (yq 13)) + (m1 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a48 (xq 16) + b48 (yq 16)) + (m3 (q 17) + a7 (xq 17) + a23 (xq 17) + a32 (xq 17) + b7 (yq 17) + b23 (yq 17) + b32 (yq 17)) + (a51 (xq 18) + b51 (yq 18)) + (m5 (q 19) + a35 (xq 19) + b35 (yq 19)) + (a12 (xq 20) + a16 (xq 20) + b12 (yq 20) + b16 (yq 20)) + (a39 (xq 21) + b39 (yq 21)) + (m7 (q 22)) + 0 + (m9 (q 24)) + (a44 (xq 25) + b44 (yq 25)) + (a26 (xq 26) + a29 (xq 26) + b26 (yq 26) + b29 (yq 26)) + (a9 (xq 27) + a20 (xq 27) + b9 (yq 27) + b20 (yq 27)) + (m11 (q 28)) + 0 + (m13 (q 30)) + (m15 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a42 (xq 32) + b42 (yq 32)) + (a49 (xq 33) + b49 (yq 33)) + (a13 (xq 34) + a21 (xq 34) + b13 (yq 34) + b21 (yq 34)) + 0 + 0 + (a52 (xq 37) + b52 (yq 37)) + (a47 (xq 38) + b47 (yq 38)) + (m6 (q 39) + a4 (xq 39) + a36 (xq 39) + b4 (yq 39) + b36 (yq 39)) + 0 + 0 + 0 + (a40 (xq 43) + b40 (yq 43)) + (m2 (q 44) + a27 (xq 44) + a33 (xq 44) + b27 (yq 44) + b33 (yq 44)) + (m8 (q 45)) + 0 + 0 + (a14 (xq 48) + a22 (xq 48) + b14 (yq 48) + b22 (yq 48)) + (m10 (q 49) + a38 (xq 49) + b38 (yq 49)) + (a50 (xq 50) + b50 (yq 50)) + (a45 (xq 51) + b45 (yq 51)) + 0 + (m4 (q 53) + a8 (xq 53) + a24 (xq 53) + a30 (xq 53) + b8 (yq 53) + b24 (yq 53) + b30 (yq 53)) + (a43 (xq 54) + b43 (yq 54)) + 0 + (a53 (xq 56) + b53 (yq 56)) + (m12 (q 57)) + 0 + 0 + 0 + (m14 (q 61)) + (a15 (xq 62) + a17 (xq 62) + a28 (xq 62) + a34 (xq 62) + b15 (yq 62) + b17 (yq 62) + b28 (yq 62) + b34 (yq 62)) + (m16 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 10 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 4 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 34 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 29 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 6 ^ 2 + 48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 21 ^ 2 + 13 * Sx q 18 ^ 2 + 24 * Sx q 9 ^ 2 + 72 * Sx q 27 ^ 2 + 27 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 47 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 29 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 13 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2 + 72 * Sy q 27 ^ 2 + 17 * Sy q 9 ^ 2 + 27 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 47 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 144 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sy q 9), sq_nonneg (Sx q 18), sq_nonneg (Sy q 18), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22), sq_nonneg (Sx q 26), sq_nonneg (Sy q 26), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_18, h2d_20, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L2

namespace L3
private def U := f64 (f8 (-43488) (-38368) (-36768) (-29920) (-35808) 9472 (-34080) (-16005)) (f8 0 (-6944) (-35872) 0 (-37344) (-3872) 5728 13929) (f8 0 0 0 37600 0 307 (-35040) 305472) (f8 (-20192) 11456 33798 42080 (-33248) 435904 (-33504) 36266) (f8 0 (-59072) 0 319680 (-43488) (-54080) 0 70048) (f8 (-43488) 426496 (-43488) 7565 0 (-27744) (-43488) 454720) (f8 (-34080) 26272 (-18336) 0 (-43488) 62856 (-12704) 310208) (f8 (-14880) (-19936) (-43488) 555072 (-43488) (-16352) 1 44915)
private def V := f64 (f8 0 224480 167008 142304 142304 167008 224224 0) (f8 0 142560 101600 83168 83168 101600 142688 224736) (f8 167008 101600 68064 53728 53728 68064 101600 167008) (f8 142304 83168 53728 45536 45536 53728 83168 142304) (f8 142304 83168 53728 45536 45536 53728 83168 142304) (f8 167008 101600 68064 53728 53728 68064 101600 167328) (f8 0 142944 101600 83168 83168 101600 142688 225901) (f8 0 0 167008 142304 142304 167008 224608 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 55 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 8 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-15360) (-2432) 4992 2304 384 (-768) 0) (f8 0 (-256) 8832 5376 2688 768 (-384) (-768)) (f8 18432 13440 (-14848) (-22784) (-22784) 1152 0 (-384)) (f8 18432 13440 9216 5760 (-36864) 1152 0 0) (f8 0 13824 9600 6144 (-36864) 1536 (-7680) 0) (f8 18432 (-3840) (-14848) (-22784) 3072 1152 0 (-384)) (f8 0 128 (-3072) 6144 3456 1536 384 (-16013)) (f8 0 0 10752 768 768 2688 (-14720) 0)
private def m1 := f64 (f8 0 18547 14323 10867 8179 6259 5107 0) (f8 0 18163 13939 (-30733) 7795 5875 4723 4339) (f8 22771 (-19029) 13555 (-59477) (-50069) 5491 4339 3955) (f8 22771 17779 (-58936) (-80184) 7411 (-58936) 4339 4339) (f8 23155 18163 (-54285) 10483 (-66125) (-54285) 4723 4339) (f8 5043 (-17869) 14323 (-58317) (-48909) (-43213) (-17869) 4723) (f8 0 (-256) (-17792) (-28800) (-19392) 6643 0 5107) (f8 0 0 15859 307 9715 5043 6643 0)
private def m2 := f64 (f8 0 0 256 768 768 256 768 0) (f8 0 512 768 1280 1280 768 384 768) (f8 589 (-6144) 768 768 768 256 (-128) (-128)) (f8 1101 768 (-29696) 768 (-768) (-29696) (-11520) 768) (f8 768 (-11520) (-256) (-45312) (-45312) (-768) 768 768) (f8 141 640 (-768) (-29696) (-768) (-256) 768 256) (f8 0 128 (-256) (-11520) (-11520) (-128) 384 768) (f8 0 0 128 768 768 256 (-128) 0)
private def m3 := f64 (f8 0 128 (-256) (-768) (-4736) (-256) 384 0) (f8 0 (-384) 128 (-256) (-33152) 256 (-128) 371) (f8 (-256) (-768) (-47232) (-62080) 1280 (-128) (-22912) (-256)) (f8 (-768) (-768) (-256) 1280 (-256) (-62080) (-256) (-768)) (f8 (-768) (-256) 256 (-256) (-768) (-256) (-33664) (-1101)) (f8 (-256) 128 (-256) (-768) (-768) (-47232) (-22912) (-589)) (f8 0 (-384) (-768) (-1280) (-1280) (-768) (-512) (-77)) (f8 0 0 (-256) (-768) (-768) (-256) 0 0)
private def m4 := f64 (f8 0 9600 6528 4992 4992 5376 5376 0) (f8 0 6528 3456 1920 1920 3456 5376 5376) (f8 9600 4992 1920 (-31872) 384 1920 3456 5376) (f8 9600 4992 1920 384 384 384 1920 4992) (f8 11136 6528 3456 (-48768) (-48768) (-31872) 1920 4992) (f8 14208 9600 (-21120) 3456 1920 1920 3456 6528) (f8 0 14208 9600 6528 4992 4992 6528 9600) (f8 0 0 14208 11136 9600 9600 11136 0)
private def m5 := f64 (f8 0 0 (-3072) (-4608) (-4608) (-3072) 0 0) (f8 0 (-9472) (-3456) (-4992) (-4992) (-3456) (-1536) 0) (f8 4224 (-29440) (-56576) (-4992) (-4992) (-4992) (-3456) (-3072)) (f8 4224 (-384) (-72704) (-4992) (-94963) (-4992) (-41728) (-4608)) (f8 5760 (-41472) (-72704) (-94963) (-4992) (-4992) (-4992) (-8960)) (f8 8832 4224 1152 (-1920) (-72691) (-56563) (-3456) (-3520)) (f8 0 8832 4224 1152 (-384) (-384) (-384) 0) (f8 0 0 8832 5760 4224 4224 (-384) 0)
private def m6 := f64 (f8 0 (-61568) (-31744) (-20864) (-20864) (-2816) (-61312) 0) (f8 0 (-7552) (-7808) (-2816) (-2816) (-3328) (-21248) (-61824)) (f8 (-31744) (-6144) (-1920) (-1408) (-1408) (-1920) (-2304) (-896)) (f8 (-20864) (-2816) (-1408) 2304 896 (-1408) (-2816) (-20864)) (f8 (-4608) (-3200) (-1408) 1408 2816 (-1408) (-3200) (-20864)) (f8 (-31744) (-3328) (-1920) (-1408) (-1408) (-1920) (-2304) (-32064)) (f8 0 (-21504) (-2304) (-2816) (-3200) (-7808) (-3200) 512) (f8 0 0 (-31744) (-20864) (-20864) (-31744) (-61696) 0)
private def m7 := f64 (f8 0 (-30976) 6016 (-2560) (-2560) (-9344) (-30720) 0) (f8 0 (-2816) 3328 2816 2816 2304 (-2944) (-31232)) (f8 896 2304 0 (-3584) 0 0 3328 (-9344)) (f8 (-2560) 2816 (-1408) (-13312) (-1408) (-3584) 2816 4608) (f8 2304 2816 0 (-13312) (-2304) (-3584) 2816 (-2560)) (f8 (-9344) 2304 1920 512 (-3584) 0 3328 (-9664)) (f8 0 (-3200) 3328 2816 2816 2304 4736 8960) (f8 0 0 (-9344) 4224 4224 (-9344) (-31104) 0)
private def m8 := f64 (f8 0 (-704) 0 1280 0 0 1280 0) (f8 0 576 1280 2560 1280 1280 2304 1280) (f8 576 1856 2560 (-9216) 2560 (-4096) 1280 (-5760)) (f8 1280 2560 (-9216) (-20480) (-20480) 2560 256 1024) (f8 1536 1280 (-9216) (-20480) (-20480) (-9216) 2560 (-512)) (f8 256 1536 (-1280) (-2560) (-9216) 2560 1280 (-6080)) (f8 0 256 1280 768 2048 1280 0 (-25741)) (f8 0 0 0 (-512) 768 0 (-24448) 0)
private def m9 := f64 (f8 0 1280 0 (-768) 512 0 (-2496) 0) (f8 0 0 (-1280) (-2048) (-768) (-1280) (-256) (-4736)) (f8 0 (-1280) (-2560) (-46464) 512 (-33920) (-12736) (-256)) (f8 (-1280) (-2560) (-1280) 0 3840 (-45568) (-20288) (-1536)) (f8 (-1024) (-1280) (-45312) (-64000) 0 (-1280) (-2560) (-1280)) (f8 0 (-1280) (-1280) (-46464) (-45568) (-2560) (-12736) (-576)) (f8 0 (-2304) (-1280) (-1280) (-21760) (-1280) (-576) 0) (f8 0 0 0 0 (-1280) 0 704 0)
private def m10 := f64 (f8 0 (-49152) (-22400) (-13056) 768 (-22400) (-48896) 0) (f8 0 768 (-1024) 0 0 (-3072) (-13440) 1792) (f8 (-22400) (-1024) 768 (-1024) 0 0 (-1792) (-22400)) (f8 (-13056) 0 1792 (-8448) 512 (-1280) 0 (-13056)) (f8 (-13056) 0 0 (-8448) (-8448) (-1280) 0 (-13056)) (f8 (-2816) (-1024) 0 (-1280) (-1280) (-256) (-3072) (-256)) (f8 0 (-13696) (-1792) 0 0 (-2048) (-13440) (-50573)) (f8 0 0 (-22400) (-13056) 768 (-3840) (-49280) 0)
private def m11 := f64 (f8 0 5632 (-6016) (-768) 1024 3584 5376 0) (f8 0 3840 1792 0 0 1792 0 (-24832)) (f8 256 1792 256 0 0 0 1024 2816) (f8 1792 0 1280 0 0 0 0 1792) (f8 (-768) 0 1280 (-512) 0 (-9472) 0 (-768)) (f8 0 1792 0 0 1024 (-4352) 1024 0) (f8 0 0 1792 0 0 1024 (-1152) 0) (f8 0 0 (-6016) (-768) 1024 0 (-24704) 0)
private def m12 := f64 (f8 0 (-44160) (-18432) 0 0 1920 3712 0) (f8 0 1536 384 1920 1920 0 1792 0) (f8 (-768) (-640) 2304 3840 0 1920 0 (-18432)) (f8 1152 1920 (-384) 2304 3840 0 1920 0) (f8 (-9600) 1920 0 0 1920 3840 1920 0) (f8 (-18432) 0 1920 0 (-384) 1920 (-640) (-18752)) (f8 0 (-10240) 0 1920 1920 0 (-9984) 0) (f8 0 0 1920 0 1152 1920 0 0)
private def m13 := f64 (f8 0 0 (-5888) (-1152) 0 (-1920) (-23168) 0) (f8 0 1920 0 (-1920) (-1920) 0 1920 (-23680)) (f8 1920 (-384) (-1920) (-12416) 0 (-6784) 0 (-5888)) (f8 0 (-1920) (-12416) (-1920) (-384) (-12416) (-1920) 0) (f8 0 (-1920) (-1920) (-24192) (-2304) (-384) (-1920) (-1152)) (f8 1920 0 (-6784) (-1920) (-3840) (-6784) (-384) 768) (f8 0 (-1792) 0 (-1920) (-1920) (-384) (-1536) (-24845)) (f8 0 0 (-1920) 0 0 (-5888) (-23552) 0)
private def m14 := f64 (f8 0 3433 3374 3433 3493 3470 3529 0) (f8 0 0 3433 3493 3552 3529 3552 3493) (f8 3849 3671 (-40823) 3552 3611 3552 3493 3433) (f8 3790 3730 3671 (-74834) 3671 3611 3552 3493) (f8 3849 3790 (-54939) (-75278) 3730 3671 3611 3552) (f8 3909 3849 3790 3730 (-54816) (-40667) (-16928) 3493) (f8 0 3872 3813 3790 3849 (-16197) 3611 3552) (f8 0 0 3872 3849 3909 3968 3790 0)
private def m15 := f64 (f8 0 (-3909) (-3968) (-3909) (-3849) (-3872) (-3813) 0) (f8 0 (-3849) (-3909) (-3849) (-3790) (-3813) (-3872) (-3849)) (f8 (-3493) (-24169) (-3730) (-3790) (-3730) (-3790) (-3849) (-3909)) (f8 (-3552) (-3611) (-61838) (-3730) (-3671) (-61742) (-3790) (-3849)) (f8 (-3493) (-3552) (-3611) (-3671) (-3611) (-61902) (-3730) (-3790)) (f8 (-3433) (-3493) (-3552) (-3611) (-3552) (-48009) (-24270) (-3849)) (f8 0 (-3552) (-3529) (-3552) (-3493) (-3552) (-3730) (-3790)) (f8 0 0 (-3470) (-3493) (-3433) (-3374) (-3552) 0)
private def a0 := f8 942 279 722 59 503 663 0 443
private def a1 := f8 (-224) (-887) (-443) (-1106) (-946) (-503) (-2112) (-722)
private def a2 := f8 2944 1920 1280 640 0 (-640) (-1664) (-2304)
private def a3 := f8 1701 1829 1957 2085 2085 1829 1701 1701
private def a4 := f8 256 256 (-5504) (-12288) (-12288) (-5568) (-589) 256
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,90,a1⟩,⟨15,(-7),128,a2⟩,⟨7,2,0,a3⟩,⟨39,0,64,a4⟩]
private def a5 := f8 448 1344 768 (-1408) 0 448 1344 448
private def a6 := f8 (-384) 0 384 768 1152 1536 1920 2368
private def a7 := f8 35744 33312 36512 36896 37280 37664 35552 38496
private def a8 := f8 2163 2547 2931 3059 (-6336) 0 4531 4915
private def sx1 : List ChainStep := [⟨11,(-2),64,a5⟩,⟨5,14,0,a6⟩,⟨17,0,0,a7⟩,⟨53,0,32,a8⟩]
private def a9 := f8 909 1165 469 (-72) (-459) (-691) (-768) (-691)
private def a10 := f8 768 768 768 768 768 768 0 0
private def a11 := f8 0 0 0 0 0 0 0 0
private def a12 := f8 9504 9504 9504 9504 9504 9504 9504 9504
private def a13 := f8 (-9504) (-9504) (-9504) (-9504) (-9504) (-9504) (-9504) (-9504)
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 56768 56768 56768 56768 56768 56768 56768 56768
private def sx2 : List ChainStep := [⟨27,(-5),19,a9⟩,⟨13,7,0,a10⟩,⟨6,0,0,a11⟩,⟨20,0,0,a12⟩,⟨34,0,0,a13⟩,⟨48,0,0,a14⟩,⟨62,0,0,a15⟩]
private def a16 := f8 0 0 0 0 0 0 (-1920) 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 (-13824)
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 0 0 0 0 (-4264) 0 0 0
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 0 0 0 0 0 0 0 (-13824)
private def sx3 : List ChainStep := [⟨20,7,0,a16⟩,⟨62,0,0,a17⟩,⟨6,(-5),0,a18⟩,⟨13,0,0,a19⟩,⟨27,0,0,a20⟩,⟨34,0,0,a21⟩,⟨48,0,96,a22⟩]
private def a23 := f8 1472 (-576) (-2112) (-2880) (-3584) (-3584) (-2816) (-1280)
private def a24 := f8 3584 2880 0 (-768) (-1472) (-1472) (-704) 832
private def a25 := f8 96 96 96 96 96 96 96 (-2208)
private def a26 := f8 (-46099) (-46099) (-46099) (-46099) (-46099) (-46099) (-46099) (-46099)
private def a27 := f8 46099 46099 46099 46099 46099 46099 46099 46099
private def a28 := f8 96 96 96 96 96 96 96 96
private def sx4 : List ChainStep := [⟨17,5,0,a23⟩,⟨53,0,96,a24⟩,⟨8,0,0,a25⟩,⟨26,0,0,a26⟩,⟨44,0,0,a27⟩,⟨62,0,96,a28⟩]
private def a29 := f8 (-4608) (-3456) (-2304) (-1152) 0 (-1869) (-3840) (-4992)
private def a30 := f8 3840 1869 0 (-1152) 0 1152 2304 3456
private def a31 := f8 1152 1152 1152 1152 1152 1152 1152 1152
private def a32 := f8 0 0 0 0 0 0 0 0
private def a33 := f8 0 0 0 0 0 0 0 0
private def a34 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a29⟩,⟨53,0,288,a30⟩,⟨8,5,0,a31⟩,⟨17,0,0,a32⟩,⟨44,0,0,a33⟩,⟨62,0,0,a34⟩]
private def a35 := f8 1984 704 (-1344) (-2624) (-2624) (-1600) 0 1984
private def a36 := f8 3968 2304 256 (-1024) (-1024) 0 1984 3584
private def a37 := f8 (-1088) (-1088) (-1088) (-1088) (-1088) (-1344) (-1344) (-1088)
private def a38 := f8 0 (-256) (-256) (-896) (-1152) (-256) (-256) 0
private def sx6 : List ChainStep := [⟨19,(-7),0,a35⟩,⟨39,0,128,a36⟩,⟨9,7,0,a37⟩,⟨49,0,64,a38⟩]
private def a39 := f8 (-9811) (-9427) (-10067) (-9427) (-9427) (-10067) (-9427) (-9811)
private def a40 := f8 9171 8787 9427 8787 8787 9427 8787 9171
private def a41 := f8 (-1920) 0 0 0 0 0 0 0
private def a42 := f8 640 640 640 640 640 640 640 640
private def a43 := f8 0 (-256) 0 0 0 0 (-384) 0
private def sx7 : List ChainStep := [⟨21,0,0,a39⟩,⟨43,0,160,a40⟩,⟨10,0,0,a41⟩,⟨32,0,0,a42⟩,⟨54,0,160,a43⟩]
private def a44 := f8 (-384) (-384) (-1152) (-384) (-384) (-1152) (-768) (-384)
private def a45 := f8 (-384) 0 384 (-512) (-384) 384 (-384) (-384)
private def a46 := f8 768 768 768 768 768 768 768 (-1536)
private def a47 := f8 (-17824) (-17824) (-17824) (-17824) (-18592) (-17824) (-17824) (-19104)
private def sx8 : List ChainStep := [⟨25,0,0,a44⟩,⟨51,0,192,a45⟩,⟨12,0,0,a46⟩,⟨38,0,192,a47⟩]
private def a48 := f8 (-52704) (-52704) (-52704) (-52704) (-52704) (-52704) (-52704) (-52704)
private def a49 := f8 52704 52704 52704 52704 52704 52704 52704 52704
private def a50 := f8 (-1024) 256 256 256 256 256 256 256
private def sx9 : List ChainStep := [⟨16,0,0,a48⟩,⟨33,0,0,a49⟩,⟨50,0,256,a50⟩]
private def a51 := f8 (-13824) 0 0 0 0 0 0 0
private def a52 := f8 (-2304) 0 0 0 0 0 0 0
private def a53 := f8 288 288 288 288 288 288 288 288
private def sx10 : List ChainStep := [⟨18,0,0,a51⟩,⟨37,0,0,a52⟩,⟨56,0,288,a53⟩]
private def b0 := f8 27 96 283 142 0 187 256 443
private def b1 := f8 (-114) (-46) 142 0 (-142) 46 114 302
private def b2 := f8 (-2121) (-1609) (-457) 823 1335 2487 3639 4919
private def b3 := f8 512 384 256 128 0 (-256) (-384) (-384)
private def b4 := f8 5824 7296 6528 (-6784) (-6784) 0 5888 5760
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,241,b1⟩,⟨15,7,128,b2⟩,⟨7,(-12),0,b3⟩,⟨39,0,64,b4⟩]
private def b5 := f8 27424 24096 39008 25248 32608 27424 23968 27104
private def b6 := f8 (-25632) (-25504) (-25120) (-24992) (-24992) (-25120) (-25504) (-25120)
private def b7 := f8 (-256) (-512) (-384) (-384) (-256) (-128) 0 384
private def b8 := f8 (-384) (-512) (-640) (-768) (-11405) (-384) 0 128
private def sy1 : List ChainStep := [⟨11,(-12),64,b5⟩,⟨5,0,0,b6⟩,⟨17,0,0,b7⟩,⟨53,0,32,b8⟩]
private def b9 := f8 0 0 0 0 (-9408) 0 0 0
private def b10 := f8 0 0 0 0 0 0 0 0
private def b11 := f8 0 0 0 0 0 0 0 0
private def b12 := f8 0 0 0 0 0 0 0 0
private def b13 := f8 0 0 0 0 0 0 0 0
private def b14 := f8 0 0 0 0 0 0 0 (-13824)
private def b15 := f8 96 96 96 96 96 96 96 96
private def sy2 : List ChainStep := [⟨27,(-7),0,b9⟩,⟨13,(-7),0,b10⟩,⟨6,0,0,b11⟩,⟨20,0,0,b12⟩,⟨34,0,0,b13⟩,⟨48,0,0,b14⟩,⟨62,0,96,b15⟩]
private def b16 := f8 1715 (-13) (-1792) (-2560) (-2560) (-1792) (-1024) 0
private def b17 := f8 4531 2547 768 0 0 768 1792 2560
private def b18 := f8 243 243 243 0 0 0 0 (-243)
private def b19 := f8 96 96 (-147) (-147) (-147) (-147) (-147) (-389)
private def b20 := f8 0 0 (-243) (-243) (-243) (-243) (-243) (-485)
private def b21 := f8 30 30 30 30 30 30 30 (-212)
private def sy4 : List ChainStep := [⟨17,(-7),0,b16⟩,⟨53,0,96,b17⟩,⟨8,0,0,b18⟩,⟨26,0,0,b19⟩,⟨44,0,0,b20⟩,⟨62,0,30,b21⟩]
private def b22 := f8 19419 20301 21184 22336 23219 21440 20800 20160
private def b23 := f8 2419 1779 0 (-640) 243 1125 2277 3160
private def b24 := f8 (-22579) (-22579) (-22579) (-22848) (-22848) (-22336) (-22336) (-22605)
private def b25 := f8 (-243) (-243) 256 0 0 0 0 512
private def b26 := f8 (-1267) (-755) (-1024) (-1024) (-1024) (-1024) (-512) (-768)
private def b27 := f8 (-177) 322 66 52 52 52 578 308
private def sy5 : List ChainStep := [⟨26,0,0,b22⟩,⟨53,0,288,b23⟩,⟨8,(-7),0,b24⟩,⟨17,0,0,b25⟩,⟨44,0,0,b26⟩,⟨62,0,65,b27⟩]
private def b28 := f8 4864 3072 1280 0 0 1280 2560 4608
private def b29 := f8 256 (-1536) (-3328) (-4608) (-4608) (-3328) (-1280) 0
private def b30 := f8 128 (-128) (-128) 128 128 (-128) 128 128
private def b31 := f8 0 (-256) (-256) 0 (-896) (-256) (-1728) 256
private def sy6 : List ChainStep := [⟨19,(-7),0,b28⟩,⟨39,0,128,b29⟩,⟨9,7,0,b30⟩,⟨49,0,64,b31⟩]
private def b32 := f8 (-384) 0 (-640) 0 0 (-640) (-768) (-384)
private def b33 := f8 (-256) 128 0 (-640) (-640) 0 (-640) (-256)
private def b34 := f8 640 640 640 640 640 640 640 640
private def b35 := f8 (-17376) (-17376) (-17376) (-17376) (-17376) (-17376) (-17376) (-17376)
private def b36 := f8 0 0 0 0 0 (-384) 0 0
private def sy7 : List ChainStep := [⟨21,0,0,b32⟩,⟨43,0,160,b33⟩,⟨10,0,0,b34⟩,⟨32,0,0,b35⟩,⟨54,0,160,b36⟩]
private def b37 := f8 (-18976) (-18976) (-19744) (-18976) (-18976) (-19744) (-18976) (-18976)
private def b38 := f8 18208 18208 18976 18208 18208 18976 18208 18208
private def b39 := f8 (-16128) 768 768 768 768 768 768 768
private def b40 := f8 0 0 0 0 0 0 0 0
private def sy8 : List ChainStep := [⟨25,0,0,b37⟩,⟨51,0,192,b38⟩,⟨12,0,0,b39⟩,⟨38,0,192,b40⟩]
private def b41 := f8 16896 16896 16896 16896 16896 16896 16896 0
private def b42 := f8 (-16896) (-16896) (-16896) (-16896) (-16896) (-16896) (-16896) (-20736)
private def b43 := f8 256 256 256 256 256 256 256 256
private def sy9 : List ChainStep := [⟨16,0,0,b41⟩,⟨33,0,0,b42⟩,⟨50,0,256,b43⟩]
private def b44 := f8 (-34080) (-34080) (-34080) (-34080) (-34080) (-34080) (-34080) (-34080)
private def b45 := f8 34080 34080 34080 34080 34080 34080 34080 31776
private def b46 := f8 288 288 288 288 288 32 32 288
private def sy10 : List ChainStep := [⟨18,0,0,b44⟩,⟨37,0,0,b45⟩,⟨56,0,288,b46⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a6 (xIdx s) + b6 (yIdx s)
  | 6 => a11 (xIdx s) + a18 (xIdx s) + b11 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a25 (xIdx s) + a31 (xIdx s) + b18 (yIdx s) + b24 (yIdx s)
  | 9 => a37 (xIdx s) + b30 (yIdx s)
  | 10 => a41 (xIdx s) + b34 (yIdx s)
  | 11 => a5 (xIdx s) + b5 (yIdx s)
  | 12 => a46 (xIdx s) + b39 (yIdx s)
  | 13 => m0 s + a10 (xIdx s) + a19 (xIdx s) + b10 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a48 (xIdx s) + b41 (yIdx s)
  | 17 => a7 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 18 => a51 (xIdx s) + b44 (yIdx s)
  | 19 => a35 (xIdx s) + b28 (yIdx s)
  | 20 => m4 s + a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s)
  | 21 => a39 (xIdx s) + b32 (yIdx s)
  | 22 => m6 s
  | 24 => m8 s
  | 25 => a44 (xIdx s) + b37 (yIdx s)
  | 26 => a26 (xIdx s) + a29 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 27 => m1 s + a9 (xIdx s) + a20 (xIdx s) + b9 (yIdx s)
  | 28 => m10 s
  | 30 => m12 s
  | 31 => m14 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a42 (xIdx s) + b35 (yIdx s)
  | 33 => a49 (xIdx s) + b42 (yIdx s)
  | 34 => a13 (xIdx s) + a21 (xIdx s) + b13 (yIdx s)
  | 37 => a52 (xIdx s) + b45 (yIdx s)
  | 38 => a47 (xIdx s) + b40 (yIdx s)
  | 39 => a4 (xIdx s) + a36 (xIdx s) + b4 (yIdx s) + b29 (yIdx s)
  | 43 => a40 (xIdx s) + b33 (yIdx s)
  | 44 => m3 s + a27 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | 45 => m7 s
  | 48 => a14 (xIdx s) + a22 (xIdx s) + b14 (yIdx s)
  | 49 => m9 s + a38 (xIdx s) + b31 (yIdx s)
  | 50 => a50 (xIdx s) + b43 (yIdx s)
  | 51 => a45 (xIdx s) + b38 (yIdx s)
  | 53 => a8 (xIdx s) + a24 (xIdx s) + a30 (xIdx s) + b8 (yIdx s) + b17 (yIdx s) + b23 (yIdx s)
  | 54 => a43 (xIdx s) + b36 (yIdx s)
  | 56 => a53 (xIdx s) + b46 (yIdx s)
  | 57 => m11 s
  | 61 => m13 s
  | 62 => m5 s + a15 (xIdx s) + a17 (xIdx s) + a28 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b27 (yIdx s)
  | 63 => m15 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 8739805 := by decide +kernel
private lemma b2_14_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 13 s1 = true → okP 27 s2 = true → m0 s1 + m1 s2 - 96 * ((X s1 + X s2 + 2) ^ 2 + (Y s1 + Y s2 + (-14)) ^ 2) ≤ 3955 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 128 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 20 s1 = true → okP 62 s2 = true → m4 s1 + m5 s2 - 192 * ((X s1 + X s2 + 7) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m6 s1 + m7 s2 - 352 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m8 s1 + m9 s2 - 320 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m10 s1 + m11 s2 - 448 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m12 s1 + m13 s2 - 480 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m14 s1 + m15 s2 - 14 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 27 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 5 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 39315 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 56801 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -96 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -256 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -160 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -17824 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 3713 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 256 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -17536 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq55 : q 55 = 8) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_55 : i ≠ 55 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_55 (q.injective (Fin.ext e |>.trans hq55.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk55 : i = 55
    · subst hk55; rw [hq55]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk55 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 64, W i * R (q i)) ≤ 8739805 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 16 * W i * R (q i)) = 16 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_14 : m0 (q 13) + m1 (q 27) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 3955 := by
    have hb := b2_14_ok (q 13) (q 27) (fun e => (by decide : (13 : Fin 64) ≠ 27) (q.injective e)) (hokS 13 (by decide)) (hokS 27 (by decide)) (hokP 13) (hokP 27)
    have hsx : Sx q 14 = X (q 13) + X (q 27) + 2 := by rw [Sx_14, hq41, hq55, Xf_56, Xf_8]; try ring
    have hsy : Sy q 14 = Y (q 13) + Y (q 27) + (-14) := by rw [Sy_14, hq41, hq55, Yf_56, Yf_8]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_21 : m4 (q 20) + m5 (q 62) - 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (q 62) (fun e => (by decide : (20 : Fin 64) ≠ 62) (q.injective e)) (hokS 20 (by decide)) (hokS 62 (by decide)) (hokP 20) (hokP 62)
    have hsx : Sx q 21 = X (q 20) + X (q 62) + 7 := by rw [Sx_21, hq41, Xf_56]; try ring
    have hsy : Sy q 21 = Y (q 20) + Y (q 62) + (-7) := by rw [Sy_21, hq41, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m6 (q 22) + m7 (q 45) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m8 (q 24) + m9 (q 49) - 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m10 (q 28) + m11 (q 57) - 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m12 (q 30) + m13 (q 61) - 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m14 (q 31) + m15 (q 63) - 14 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 27 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) - (90 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx0 5 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, hq55, Xf_57, Xf_7, Xf_8]; ring
  have hcx_1 : (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 53)) - (64 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2) ≤ 39315 := by
    convert chainVal_zero_le_dpList xq sx1 39315 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq41, hq47, hq59, Xf_57, Xf_63, Xf_48, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a9 (xq 27) + a10 (xq 13) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48) + a15 (xq 62)) - (19 * Sx q 28 ^ 2) ≤ 56801 := by
    convert chainVal_zero_le_dpList xq sx2 56801 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, hq41, hq55, Xf_56, Xf_8]; ring
  have hcx_3 : (a16 (xq 20) + a17 (xq 62) + a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList xq sx3 (-96) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_7, hq41, hq55, Xf_56, Xf_8]; ring
  have hcx_4 : (a23 (xq 17) + a24 (xq 53) + a25 (xq 8) + a26 (xq 26) + a27 (xq 44) + a28 (xq 62)) - (96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_48]; ring
  have hcx_5 : (a29 (xq 26) + a30 (xq 53) + a31 (xq 8) + a32 (xq 17) + a33 (xq 44) + a34 (xq 62)) - (288 * Sx q 27 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, hq35, Xf_48]; ring
  have hcx_6 : (a35 (xq 19) + a36 (xq 39) + a37 (xq 9) + a38 (xq 49)) - (128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList xq sx6 (-256) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a39 (xq 21) + a40 (xq 43) + a41 (xq 10) + a42 (xq 32) + a43 (xq 54)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ -160 := by
    convert chainVal_zero_le_dpList xq sx7 (-160) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a44 (xq 25) + a45 (xq 51) + a46 (xq 12) + a47 (xq 38)) - (192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2) ≤ -17824 := by
    convert chainVal_zero_le_dpList xq sx8 (-17824) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a48 (xq 16) + a49 (xq 33) + a50 (xq 50)) - (256 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a51 (xq 18) + a52 (xq 37) + a53 (xq 56)) - (288 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) - (241 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 3713 := by
    convert chainVal_zero_le_dpList yq sy0 3713 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, hq55, Yf_57, Yf_7, Yf_8]; ring
  have hcy_1 : (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 53)) - (64 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2) ≤ 256 := by
    convert chainVal_zero_le_dpList yq sy1 256 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq41, hq47, hq59, Yf_57, Yf_63, Yf_48, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b9 (yq 27) + b10 (yq 13) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48) + b15 (yq 62)) - (96 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_7, hq41, hq55, Yf_56, Yf_8]; ring
  have hcy_4 : (b16 (yq 17) + b17 (yq 53) + b18 (yq 8) + b19 (yq 26) + b20 (yq 44) + b21 (yq 62)) - (96 * Sy q 18 ^ 2 + 30 * Sy q 9 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy4 3 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_48]; ring
  have hcy_5 : (b22 (yq 26) + b23 (yq 53) + b24 (yq 8) + b25 (yq 17) + b26 (yq 44) + b27 (yq 62)) - (288 * Sy q 27 ^ 2 + 65 * Sy q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_48]; ring
  have hcy_6 : (b28 (yq 19) + b29 (yq 39) + b30 (yq 9) + b31 (yq 49)) - (128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b32 (yq 21) + b33 (yq 43) + b34 (yq 10) + b35 (yq 32) + b36 (yq 54)) - (160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ -17536 := by
    convert chainVal_zero_le_dpList yq sy7 (-17536) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b37 (yq 25) + b38 (yq 51) + b39 (yq 12) + b40 (yq 38)) - (192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b41 (yq 16) + b42 (yq 33) + b43 (yq 50)) - (256 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b44 (yq 18) + b45 (yq 37) + b46 (yq 56)) - (288 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 20) + m5 (q 62)) + (m6 (q 22) + m7 (q 45)) + (m8 (q 24) + m9 (q 49)) + (m10 (q 28) + m11 (q 57)) + (m12 (q 30) + m13 (q 61)) + (m14 (q 31) + m15 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39)) + (a5 (xq 11) + a6 (xq 5) + a7 (xq 17) + a8 (xq 53)) + (a9 (xq 27) + a10 (xq 13) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48) + a15 (xq 62)) + (a16 (xq 20) + a17 (xq 62) + a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 17) + a24 (xq 53) + a25 (xq 8) + a26 (xq 26) + a27 (xq 44) + a28 (xq 62)) + (a29 (xq 26) + a30 (xq 53) + a31 (xq 8) + a32 (xq 17) + a33 (xq 44) + a34 (xq 62)) + (a35 (xq 19) + a36 (xq 39) + a37 (xq 9) + a38 (xq 49)) + (a39 (xq 21) + a40 (xq 43) + a41 (xq 10) + a42 (xq 32) + a43 (xq 54)) + (a44 (xq 25) + a45 (xq 51) + a46 (xq 12) + a47 (xq 38)) + (a48 (xq 16) + a49 (xq 33) + a50 (xq 50)) + (a51 (xq 18) + a52 (xq 37) + a53 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39)) + (b5 (yq 11) + b6 (yq 5) + b7 (yq 17) + b8 (yq 53)) + (b9 (yq 27) + b10 (yq 13) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48) + b15 (yq 62)) + (b16 (yq 17) + b17 (yq 53) + b18 (yq 8) + b19 (yq 26) + b20 (yq 44) + b21 (yq 62)) + (b22 (yq 26) + b23 (yq 53) + b24 (yq 8) + b25 (yq 17) + b26 (yq 44) + b27 (yq 62)) + (b28 (yq 19) + b29 (yq 39) + b30 (yq 9) + b31 (yq 49)) + (b32 (yq 21) + b33 (yq 43) + b34 (yq 10) + b35 (yq 32) + b36 (yq 54)) + (b37 (yq 25) + b38 (yq 51) + b39 (yq 12) + b40 (yq 38)) + (b41 (yq 16) + b42 (yq 33) + b43 (yq 50)) + (b44 (yq 18) + b45 (yq 37) + b46 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a6 (xq 5) + b6 (yq 5)) + (a11 (xq 6) + a18 (xq 6) + b11 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a25 (xq 8) + a31 (xq 8) + b18 (yq 8) + b24 (yq 8)) + (a37 (xq 9) + b30 (yq 9)) + (a41 (xq 10) + b34 (yq 10)) + (a5 (xq 11) + b5 (yq 11)) + (a46 (xq 12) + b39 (yq 12)) + (m0 (q 13) + a10 (xq 13) + a19 (xq 13) + b10 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a48 (xq 16) + b41 (yq 16)) + (a7 (xq 17) + a23 (xq 17) + a32 (xq 17) + b7 (yq 17) + b16 (yq 17) + b25 (yq 17)) + (a51 (xq 18) + b44 (yq 18)) + (a35 (xq 19) + b28 (yq 19)) + (m4 (q 20) + a12 (xq 20) + a16 (xq 20) + b12 (yq 20)) + (a39 (xq 21) + b32 (yq 21)) + (m6 (q 22)) + 0 + (m8 (q 24)) + (a44 (xq 25) + b37 (yq 25)) + (a26 (xq 26) + a29 (xq 26) + b19 (yq 26) + b22 (yq 26)) + (m1 (q 27) + a9 (xq 27) + a20 (xq 27) + b9 (yq 27)) + (m10 (q 28)) + 0 + (m12 (q 30)) + (m14 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a42 (xq 32) + b35 (yq 32)) + (a49 (xq 33) + b42 (yq 33)) + (a13 (xq 34) + a21 (xq 34) + b13 (yq 34)) + 0 + 0 + (a52 (xq 37) + b45 (yq 37)) + (a47 (xq 38) + b40 (yq 38)) + (a4 (xq 39) + a36 (xq 39) + b4 (yq 39) + b29 (yq 39)) + 0 + 0 + 0 + (a40 (xq 43) + b33 (yq 43)) + (m3 (q 44) + a27 (xq 44) + a33 (xq 44) + b20 (yq 44) + b26 (yq 44)) + (m7 (q 45)) + 0 + 0 + (a14 (xq 48) + a22 (xq 48) + b14 (yq 48)) + (m9 (q 49) + a38 (xq 49) + b31 (yq 49)) + (a50 (xq 50) + b43 (yq 50)) + (a45 (xq 51) + b38 (yq 51)) + 0 + (a8 (xq 53) + a24 (xq 53) + a30 (xq 53) + b8 (yq 53) + b17 (yq 53) + b23 (yq 53)) + (a43 (xq 54) + b36 (yq 54)) + 0 + (a53 (xq 56) + b46 (yq 56)) + (m11 (q 57)) + 0 + 0 + 0 + (m13 (q 61)) + (m5 (q 62) + a15 (xq 62) + a17 (xq 62) + a28 (xq 62) + a34 (xq 62) + b15 (yq 62) + b21 (yq 62) + b27 (yq 62)) + (m15 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 14 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 90 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 64 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2 + 19 * Sx q 28 ^ 2 + 96 * Sx q 7 ^ 2 + 96 * Sx q 18 ^ 2 + 96 * Sx q 9 ^ 2 + 288 * Sx q 27 ^ 2 + 128 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2 + 256 * Sx q 17 ^ 2 + 288 * Sx q 19 ^ 2 + 241 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 64 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2 + 96 * Sy q 7 ^ 2 + 96 * Sy q 18 ^ 2 + 30 * Sy q 9 ^ 2 + 288 * Sy q 27 ^ 2 + 65 * Sy q 9 ^ 2 + 128 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2 + 256 * Sy q 17 ^ 2 + 288 * Sy q 19 ^ 2) + 576 ≤ 16 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sy q 9), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_15, h2d_21, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L3

namespace L4
private def U := f64 (f8 (-17560) (-16280) (-15880) (-14168) (-15640) (-12040) 0 (-12067)) (f8 1 (-8663) (-15809) 952 0 0 (-5073) 1306) (f8 0 0 0 1 (-3128) (-9514) (-16024) 76368) (f8 (-11735) (-8637) 0 (-17995) (-14551) 108976 (-14967) 1) (f8 (-10872) (-28144) 0 79920 (-17560) (-26896) (-11144) 1) (f8 (-17560) 106624 (-17560) (-2028) 1 (-13048) (-17560) 113680) (f8 (-24336) (-252) (-11272) (-18027) (-17560) 0 (-10008) 1) (f8 (-10400) (-12120) (-17560) 138768 (-17560) (-10872) 1 3448)
private def V := f64 (f8 0 62961 48506 42328 42328 48506 62961 0) (f8 62812 42474 32088 27480 27480 32088 42570 62963) (f8 48504 32088 23704 20120 20120 23704 32088 48504) (f8 42328 27480 20120 18072 18072 20120 27480 42328) (f8 42328 27480 20120 18072 18072 20120 27480 42328) (f8 48509 32088 23704 20120 20120 23704 32088 48568) (f8 0 42328 32090 27480 27480 32090 42424 63021) (f8 0 0 48506 42328 42328 48506 62872 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 48 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 55 && s.val == 1) && !(i.val == 55 && s.val == 8)
private def m0 := f64 (f8 0 (-329) (-201) (-55) 22 (-106) 22 0) (f8 (-311) (-201) (-73) 55 150 22 (-106) 22) (f8 (-183) (-73) (-5239) 183 256 (-5239) 22 (-49)) (f8 (-55) 73 (-7607) (-11511) (-128) 0 128 79) (f8 73 201 (-7607) (-11511) (-11511) (-128) 0 128) (f8 (-55) 73 (-55) 0 (-7607) 0 (-1719) (-151)) (f8 0 (-55) 73 201 105 (-23) (-151) (-2892)) (f8 0 0 (-55) 78 (-23) (-151) (-279) 0)
private def m1 := f64 (f8 0 480 352 224 123 251 384 0) (f8 480 352 (-5221) 96 0 128 256 384) (f8 201 329 (-11424) (-15134) 128 256 128 256) (f8 73 201 (-15087) 457 (-20333) (-15085) 0 (-815)) (f8 121 73 201 (-20328) (-20328) (-15080) (-7853) (-811)) (f8 249 (-5165) 73 (-55) 18 146 256 384) (f8 0 307 179 (-7848) 146 274 402 512) (f8 0 0 307 179 256 384 530 0)
private def m2 := f64 (f8 0 (-306) 749 467 326 326 467 0) (f8 1313 749 326 44 (-7369) (-97) 44 326) (f8 890 467 (-10680) (-237) (-14115) (-10680) (-4698) 44) (f8 608 185 (-14119) (-19060) (-519) (-519) (-378) (-97)) (f8 467 44 (-237) (-378) (-519) (-14119) (-378) (-97)) (f8 467 44 (-237) (-14085) (-378) (-378) (-237) 0) (f8 0 185 (-97) (-7266) (-237) (-237) 0 0) (f8 0 0 0 (-141) (-141) 0 0 0)
private def m3 := f64 (f8 0 1454 1031 749 608 608 608 0) (f8 1454 (-2872) (-8793) (-12304) 185 185 185 326) (f8 1031 608 (-16587) 44 (-21256) (-97) (-97) 44) (f8 749 (-9067) (-18015) (-24085) (-237) (-237) (-237) (-227)) (f8 608 185 (-21056) (-27126) (-237) (-237) (-237) (-97)) (f8 608 185 (-16656) (-237) (-21325) (-237) (-97) 0) (f8 0 185 (-97) (-237) (-12566) (-97) 141 141) (f8 0 0 0 (-141) (-141) 0 282 0)
private def m4 := f64 (f8 0 (-1664) (-1312) (-480) (-4704) (-7426) 706 0) (f8 (-14820) (-1312) (-960) (-128) (-128) 2 224 576) (f8 (-608) (-256) 96 224 224 224 (-128) (-7424)) (f8 (-4704) (-128) 224 224 928 224 (-224) 224) (f8 0 (-128) 224 (-128) 224 224 (-128) (-4704)) (f8 (-7429) 0 352 224 224 352 0 (-352)) (f8 0 (-576) (-224) (-128) (-224) (-704) (-4800) (-15029)) (f8 0 0 (-576) (-224) (-576) (-7426) (-1408) 0)
private def m5 := f64 (f8 0 1408 928 576 224 576 928 0) (f8 704 352 0 128 128 0 352 (-8475)) (f8 352 0 (-352) (-224) (-224) (-352) 0 352) (f8 128 128 (-224) (-576) 128 (-224) 128 0) (f8 (-1280) 128 (-576) (-3904) (-3904) (-224) 128 (-1280)) (f8 (-224) 128 (-224) (-576) (-224) (-576) 256 608) (f8 0 (-354) (-2) 128 128 256 608 960) (f8 0 0 (-354) (-1280) 480 832 1664 0)
private def m6 := f64 (f8 0 325 5 325 5 5 325 0) (f8 384 64 325 645 325 325 5 325) (f8 64 384 64 384 1285 0 325 5) (f8 384 704 384 704 1664 1280 645 325) (f8 320 640 704 0 (-5120) 1600 640 320) (f8 0 320 1262 0 (-2304) 640 320 0) (f8 0 0 318 318 638 318 0 (-320)) (f8 0 0 (-2) (-2) 318 (-1506) (-6145) 0)
private def m7 := f64 (f8 0 320 2 (-318) 2 2 320 0) (f8 320 0 (-320) (-5600) (-622) (-3518) (-622) 320) (f8 0 (-960) (-1280) (-11552) (-942) (-1262) (-942) 0) (f8 (-320) (-1280) (-11454) (-16096) (-16032) (-942) (-5435) (-320)) (f8 (-325) (-960) (-11518) (-16160) (-1344) (-384) (-704) (-384)) (f8 (-5) (-640) (-8446) (-11552) (-11488) (-64) (-384) (-64)) (f8 0 (-5) (-645) (-965) (-645) (-3109) (-64) (-794)) (f8 0 0 (-5) (-5) (-325) (-5) (-325) 0)
private def m8 := f64 (f8 0 (-896) (-6114) (-3776) (-896) (-448) 192 0) (f8 0 (-448) (-896) (-448) (-448) (-704) (-256) (-704)) (f8 (-448) (-896) (-512) (-768) (-512) (-256) (-704) (-1152)) (f8 (-192) (-448) (-448) (-896) (-2560) (-512) (-448) (-896)) (f8 (-3776) (-448) 0 (-2560) (-512) (-64) (-448) (-896)) (f8 (-6117) (-896) (-448) 0 (-64) (-512) (-896) (-6176)) (f8 0 (-448) (-704) (-448) (-448) (-1218) (-1344) (-12949)) (f8 0 0 (-6114) (-3776) (-3776) (-448) (-12801) 0)
private def m9 := f64 (f8 0 (-5849) 448 896 192 1152 896 0) (f8 (-5700) 1344 896 448 448 704 448 896) (f8 1344 896 512 (-1920) 0 448 896 1344) (f8 896 448 64 (-4736) (-4736) 0 448 640) (f8 896 448 (-1920) 960 896 (-1920) 448 192) (f8 1152 704 256 512 768 512 896 448) (f8 0 256 704 448 448 896 448 (-5909)) (f8 0 0 256 896 896 1344 896 0)
private def m10 := f64 (f8 0 0 (-480) 0 (-96) 384 736 0) (f8 0 (-480) 0 384 384 (-96) 256 (-11291)) (f8 (-224) 0 480 (-192) 864 384 (-96) (-224)) (f8 256 384 384 (-2112) 1824 (-192) 384 256) (f8 (-2560) 384 864 (-2112) 1344 864 384 (-96)) (f8 (-4773) (-96) 384 864 864 480 0 (-4832)) (f8 0 (-576) (-96) 384 384 0 (-480) (-11349)) (f8 0 0 (-576) (-2560) (-96) (-480) (-11201) 0)
private def m11 := f64 (f8 0 (-5913) 480 96 96 576 1056 0) (f8 (-5764) 480 0 (-384) (-384) 96 576 1056) (f8 (-1440) 0 (-480) (-3008) (-3008) (-384) 96 576) (f8 96 (-384) (-864) (-1344) (-5952) (-3008) (-384) 96) (f8 (-256) (-384) (-1344) (-1824) (-5952) (-384) (-384) (-256)) (f8 224 96 (-864) (-3008) (-3008) (-480) 0 224) (f8 0 (-256) 96 (-384) (-384) 0 480 0) (f8 0 0 (-384) 96 0 480 0 0)
private def a0 := f8 18 37 33 51 (-14) 4 0 18
private def a1 := f8 14 33 28 47 (-18) 0 (-4) 14
private def a2 := f8 1668 1430 1192 955 717 479 242 4
private def a3 := f8 (-210) (-146) 0 146 170 193 0 239
private def a4 := f8 15248 15395 15418 15441 15424 15488 15552 15698
private def a5 := f8 (-15780) (-15757) (-15734) (-15798) (-15734) (-15669) (-15477) (-15331)
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,64,a1⟩,⟨15,(-7),32,a2⟩,⟨7,7,0,a3⟩,⟨39,0,0,a4⟩,⟨55,0,16,a5⟩]
private def a6 := f8 (-738) 352 64 (-480) (-160) 0 160 448
private def a7 := f8 112 272 336 368 400 496 656 720
private def a8 := f8 352 288 416 480 0 736 800 896
private def a9 := f8 (-704) (-672) (-640) (-576) (-480) (-384) (-256) (-160)
private def sx1 : List ChainStep := [⟨11,(-2),16,a6⟩,⟨5,14,0,a7⟩,⟨17,0,0,a8⟩,⟨53,0,8,a9⟩]
private def a10 := f8 (-359) (-338) (-463) (-587) (-712) (-755) (-740) (-720)
private def a11 := f8 417 373 249 124 0 15 35 55
private def a12 := f8 17143 17239 17335 17578 17578 17578 17674 17098
private def a13 := f8 (-16840) (-16840) (-16840) (-16840) (-16840) (-16840) (-16840) (-20360)
private def a14 := f8 0 0 0 0 0 0 0 0
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a10⟩,⟨55,0,18,a11⟩,⟨13,7,24,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,24,a17⟩]
private def a18 := f8 0 (-1010) (-1152) (-1536) (-1536) (-1152) (-384) 0
private def a19 := f8 1536 1152 384 0 0 384 1152 1682
private def a20 := f8 48 48 48 48 48 48 48 48
private def a21 := f8 (-23569) (-23569) (-23935) (-23569) (-23569) (-23569) (-23569) (-23569)
private def a22 := f8 23569 23569 23569 23569 23569 23569 23569 23569
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 28998 28998 28998 28998 28998 28998 28998 28998
private def sx3 : List ChainStep := [⟨20,7,0,a18⟩,⟨62,0,48,a19⟩,⟨6,0,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩,⟨55,0,0,a25⟩]
private def a26 := f8 870 486 249 0 (-192) (-192) 0 384
private def a27 := f8 1062 812 576 192 0 0 192 576
private def a28 := f8 (-846) (-846) (-846) (-846) (-846) (-846) (-846) (-1437)
private def a29 := f8 (-4155) (-4155) (-4155) (-4155) (-4155) (-4155) (-4155) (-4155)
private def a30 := f8 4155 4155 4155 4155 4155 4155 4155 4155
private def a31 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,5,0,a26⟩,⟨53,0,24,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,0,a31⟩]
private def a32 := f8 (-606) (-434) (-195) 620 310 0 (-288) (-606)
private def a33 := f8 142 (-146) (-457) (-3371) (-1055) (-815) 0 172
private def a34 := f8 444 439 434 386 386 434 434 386
private def a35 := f8 58 9 5 0 0 0 0 0
private def a36 := f8 (-5) (-5) (-9) (-58) (-63) (-63) (-63) (-63)
private def a37 := f8 29 29 24 (-25) (-29) (-29) (-29) (-29)
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,72,a33⟩,⟨8,5,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,24,a37⟩]
private def a38 := f8 (-8) (-127) (-358) (-502) (-502) (-358) (-200) 0
private def a39 := f8 537 375 145 (-3059) 0 145 345 502
private def a40 := f8 (-15) (-15) (-45) (-15) (-15) (-45) (-45) (-15)
private def a41 := f8 0 (-30) (-30) (-94) (-30) (-30) (-441) 7
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,14,a39⟩,⟨9,7,0,a40⟩,⟨49,0,16,a41⟩]
private def a42 := f8 (-53) 5 (-155) 0 0 (-160) 0 (-53)
private def a43 := f8 (-103) (-155) 5 (-155) (-155) 0 (-199) (-103)
private def a44 := f8 155 155 155 155 155 155 155 155
private def a45 := f8 0 0 0 0 0 0 0 0
private def a46 := f8 40 (-88) (-88) 40 40 40 40 40
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,40,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,40,a46⟩]
private def a47 := f8 (-379) (-190) (-190) 0 0 (-192) (-187) (-379)
private def a48 := f8 0 (-192) (-187) (-379) (-379) (-190) (-190) 0
private def a49 := f8 382 379 379 379 379 379 377 377
private def a50 := f8 (-382) 0 (-2) (-2) (-2) (-2) (-2) (-382)
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,48,a48⟩,⟨12,0,0,a49⟩,⟨38,0,48,a50⟩]
private def a51 := f8 (-15640) (-15640) (-15640) (-15640) (-15640) (-15640) (-15640) (-15640)
private def a52 := f8 14616 15640 15640 15640 15640 15640 15640 15640
private def a53 := f8 (-320) 64 64 64 64 64 62 (-320)
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,64,a53⟩]
private def a54 := f8 (-15208) (-15208) (-15208) (-15208) (-15208) (-15208) (-15208) (-15208)
private def a55 := f8 15208 15208 15208 15208 15208 15208 15208 14760
private def a56 := f8 0 0 0 0 0 0 0 0
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,72,a56⟩]
private def b0 := f8 3455 3425 3443 3434 3425 3443 3413 3432
private def b1 := f8 12 (-18) 0 (-9) (-18) 0 (-30) (-12)
private def b2 := f8 (-5750) (-5475) (-5201) (-4712) (-4437) (-3907) (-3169) (-2895)
private def b3 := f8 1593 1739 1885 1991 1949 2055 2160 1794
private def b4 := f8 (-887) (-768) (-649) (-544) (-439) (-293) (-146) 0
private def b5 := f8 256 (-2995) 0 64 256 576 837 983
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,64,b1⟩,⟨15,7,32,b2⟩,⟨7,(-5),0,b3⟩,⟨39,0,0,b4⟩,⟨55,0,16,b5⟩]
private def b6 := f8 3170 (-1015) 0 194 (-542) 0 (-1015) (-800)
private def b7 := f8 1072 1104 1168 1200 1200 1168 1200 1264
private def b8 := f8 (-216) (-168) (-120) (-120) (-671) (-64) (-670) 32
private def b9 := f8 (-184) (-120) (-152) (-184) (-152) (-1155) (-24) 0
private def sy1 : List ChainStep := [⟨11,(-12),16,b6⟩,⟨5,0,0,b7⟩,⟨17,0,0,b8⟩,⟨53,0,8,b9⟩]
private def b10 := f8 33 (-96) 0 139 278 417 513 225
private def b11 := f8 (-225) (-513) (-417) (-321) (-182) (-43) 96 (-33)
private def b12 := f8 (-139) (-427) (-523) (-619) (-1056) (-1344) (-1440) (-1536)
private def b13 := f8 1536 1536 1536 1536 1536 1536 1536 1536
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 (-9128) (-9128) (-9128) (-9128) (-9128) (-9128) (-9128) (-9128)
private def b16 := f8 9128 9128 9128 9128 9128 9128 9128 9128
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b10⟩,⟨55,0,48,b11⟩,⟨13,(-7),24,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,0,b17⟩]
private def b18 := f8 2304 1152 94 0 0 384 768 1536
private def b19 := f8 768 (-384) (-1152) (-2590) (-1536) (-1152) (-384) 0
private def b20 := f8 48 48 48 48 48 48 48 (-3472)
private def b21 := f8 0 0 0 0 0 0 0 0
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 24 24 24 24 24 24 24 24
private def sy3 : List ChainStep := [⟨20,(-7),0,b18⟩,⟨62,0,48,b19⟩,⟨6,0,0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,0,b24⟩,⟨55,0,24,b25⟩]
private def b26 := f8 960 384 0 (-192) (-192) 0 192 576
private def b27 := f8 576 0 (-384) (-576) (-576) (-384) 0 192
private def b28 := f8 24 24 24 24 24 24 24 24
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def b31 := f8 6297 6297 6297 6297 6297 6297 6297 6297
private def sy4 : List ChainStep := [⟨17,(-7),0,b26⟩,⟨53,0,24,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,0,b31⟩]
private def b32 := f8 (-1371) (-1085) (-798) (-766) (-480) (-895) (-1181) (-1466)
private def b33 := f8 11986 11844 11429 11143 11430 11461 11748 12035
private def b34 := f8 (-12292) (-11572) (-11575) (-11576) (-11700) (-11575) (-11572) (-11625)
private def b35 := f8 907 909 910 857 855 854 854 856
private def b36 := f8 46 (-7) (-9) (-12) (-12) (-12) (-7) (-9)
private def b37 := f8 9 9 0 0 0 0 9 7
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,72,b33⟩,⟨8,(-7),0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,24,b37⟩]
private def b38 := f8 3349 3657 3462 3283 3312 3462 3432 3777
private def b39 := f8 (-3372) (-3403) (-3598) (-3777) (-3748) (-5022) (-3432) (-3283)
private def b40 := f8 (-50) (-20) (-84) (-50) (-20) (-534) (-50) (-15)
private def b41 := f8 34 (-30) 0 34 (-30) 0 (-66) 34
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,14,b39⟩,⟨9,7,0,b40⟩,⟨49,0,16,b41⟩]
private def b42 := f8 386 439 281 439 439 0 334 386
private def b43 := f8 (-544) (-491) (-439) (-597) (-597) (-439) (-597) (-544)
private def b44 := f8 (-3874) 158 158 158 158 158 158 158
private def b45 := f8 0 0 0 (-256) 0 0 0 0
private def b46 := f8 40 40 40 40 40 40 40 40
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,39,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,40,b46⟩]
private def b47 := f8 (-91) 98 98 288 288 98 0 (-91)
private def b48 := f8 16110 15921 15921 15731 15731 15921 15921 16110
private def b49 := f8 (-16024) (-16021) (-16019) (-16019) (-16017) (-16019) (-16021) (-16024)
private def b50 := f8 (-382) 2 0 (-2) 0 0 2 5
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,48,b48⟩,⟨12,0,0,b49⟩,⟨38,0,48,b50⟩]
private def b51 := f8 0 0 0 0 0 0 0 0
private def b52 := f8 (-1024) 0 0 0 0 0 0 0
private def b53 := f8 64 64 64 64 64 64 64 (-320)
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,64,b53⟩]
private def b54 := f8 (-3520) 0 0 0 0 0 0 0
private def b55 := f8 (-640) 0 0 (-192) 0 0 0 0
private def b56 := f8 72 72 72 72 72 72 72 72
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,72,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a13 (xIdx s) + a20 (xIdx s) + b13 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => a6 (xIdx s) + b6 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a12 (xIdx s) + a21 (xIdx s) + b12 (yIdx s) + b21 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => a8 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => m2 s + a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m4 s
  | 24 => m6 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => a10 (xIdx s) + a22 (xIdx s) + b10 (yIdx s) + b22 (yIdx s)
  | 28 => m8 s
  | 30 => m10 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => m3 s + a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m1 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m5 s
  | 48 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 49 => m7 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 55 => a5 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m9 s
  | 61 => m11 s
  | 62 => a17 (xIdx s) + a19 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b19 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2166710 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 201 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m2 s1 + m3 s2 - 17 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -207 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m4 s1 + m5 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m6 s1 + m7 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m8 s1 + m9 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m10 s1 + m11 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -8 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 28998 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ -20 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -2 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ -72 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 207 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -120 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 6297 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -23 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 9 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 48) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) (hne_55_1 : q 55 ≠ 1) (hne_55_8 : q 55 ≠ 8) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨(if h : i = 55 then Or.inr (fun e => hne_55_1 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 55 then Or.inr (fun e => hne_55_8 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2166710 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 201 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m2 (q 19) + m3 (q 39) - 17 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -207 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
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
  have h2d_29 : m8 (q 28) + m9 (q 57) - 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m10 (q 30) + m11 (q 61) - 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) - (64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx0 1 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, Xf_57, Xf_7]; ring
  have hcx_1 : (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) - (16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq41, hq47, hq59, Xf_57, Xf_63, Xf_48, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (18 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ -8 := by
    convert chainVal_zero_le_dpList xq sx2 (-8) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7, hq41, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) - (48 * Sx q 21 ^ 2) ≤ 28998 := by
    convert chainVal_zero_le_dpList xq sx3 28998 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, hq41, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (24 * Sx q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq35, Xf_48]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_48]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (14 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ -20 := by
    convert chainVal_zero_le_dpList xq sx6 (-20) dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ -2 := by
    convert chainVal_zero_le_dpList xq sx8 (-2) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList xq sx10 (-72) dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) - (64 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 207 := by
    convert chainVal_zero_le_dpList yq sy0 207 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, Yf_57, Yf_7]; ring
  have hcy_1 : (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) - (16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2) ≤ -120 := by
    convert chainVal_zero_le_dpList yq sy1 (-120) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq41, hq47, hq59, Yf_57, Yf_63, Yf_48, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, hq41, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (24 * Sy q 18 ^ 2) ≤ 6297 := by
    convert chainVal_zero_le_dpList yq sy4 6297 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, hq35, Yf_48]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList yq sy5 (-23) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_48]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (14 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList yq sy6 9 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy7 2 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy8 1 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 19) + m3 (q 39)) + (m4 (q 22) + m5 (q 45)) + (m6 (q 24) + m7 (q 49)) + (m8 (q 28) + m9 (q 57)) + (m10 (q 30) + m11 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) + (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) + (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a13 (xq 6) + a20 (xq 6) + b13 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (a6 (xq 11) + b6 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a12 (xq 13) + a21 (xq 13) + b12 (yq 13) + b21 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (a8 (xq 17) + a26 (xq 17) + a35 (xq 17) + b8 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (m2 (q 19) + a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m4 (q 22)) + 0 + (m6 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (a10 (xq 27) + a22 (xq 27) + b10 (yq 27) + b22 (yq 27)) + (m8 (q 28)) + 0 + (m10 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a23 (xq 34) + b15 (yq 34) + b23 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (m3 (q 39) + a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (a43 (xq 43) + b43 (yq 43)) + (m1 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m5 (q 45)) + 0 + 0 + (a16 (xq 48) + a24 (xq 48) + b16 (yq 48) + b24 (yq 48)) + (m7 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + (a5 (xq 55) + a11 (xq 55) + a25 (xq 55) + b5 (yq 55) + b11 (yq 55) + b25 (yq 55)) + (a56 (xq 56) + b56 (yq 56)) + (m9 (q 57)) + 0 + 0 + 0 + (m11 (q 61)) + (a17 (xq 62) + a19 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b19 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 17 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2 + 18 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 18 ^ 2 + 72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2 + 14 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 64 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 24 * Sy q 18 ^ 2 + 72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2 + 14 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 144 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sy q 22), sq_nonneg (Sx q 28)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_20, h2d_23, h2d_25, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L4

namespace L5
private def U := f64 (f8 (-21307) (-20027) (-19627) (-17915) (-19387) (-18031) 0 1) (f8 (-24314) (-12124) (-32011) 0 (-20347) 0 (-8907) (-7136)) (f8 0 1 (-34358) 1 1 0 (-18491) 76368) (f8 (-14811) 0 0 (-4507) (-18587) 108976 (-18811) (-618)) (f8 0 (-35606) (-31734) 79920 (-21307) 0 0 1) (f8 (-21307) 106624 (-21307) (-6390) 1126 (-18075) (-21307) 113680) (f8 0 (-4656) (-14987) (-17366) (-21307) 1 0 1) (f8 (-14051) (-15579) (-21307) 138768 (-21307) (-14523) 0 678)
private def V := f64 (f8 0 66374 52155 45979 45979 52123 66267 0) (f8 66523 45979 35803 31227 31227 35803 46214 0) (f8 52166 35803 27451 23867 23867 27451 35803 52166) (f8 45979 31227 23867 21819 21819 23867 31227 45979) (f8 45979 31227 23867 21819 21819 23867 31227 45979) (f8 52155 35803 27451 23867 23867 27451 35803 52155) (f8 66353 45979 35803 31227 31227 35803 45990 66470) (f8 0 0 52635 46011 45979 52539 66662 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 15 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 32 160 501 501 373 21 0) (f8 0 128 288 629 (-2976) 245 (-107) 0) (f8 0 128 (-5152) 501 (-7520) 117 (-11) (-107)) (f8 128 256 245 117 (-11424) (-7520) 117 128) (f8 128 128 117 (-11) (-11424) (-11) 117 128) (f8 0 0 (-11) (-139) (-11) (-5152) (-11) 0) (f8 128 128 117 (-2976) 117 245 117 (-11)) (f8 0 0 128 117 245 117 (-11) 0)
private def m1 := f64 (f8 0 11 (-117) (-245) (-117) (-128) 0 0) (f8 11 (-117) (-245) (-8363) 11 (-117) (-128) 0) (f8 0 11 (-117) 11 139 11 0 0) (f8 (-1013) (-117) (-15275) 139 11 (-15392) (-8267) (-128)) (f8 (-1013) (-8149) 11 (-245) (-20533) (-245) (-8267) (-128)) (f8 0 11 (-11669) (-373) (-15392) (-373) (-128) 0) (f8 235 (-117) (-245) (-501) (-8320) (-5707) (-1408) 0) (f8 0 0 (-373) (-501) (-501) (-373) (-32) 0)
private def m2 := f64 (f8 0 412 412 405 405 462 576 0) (f8 245 299 (-4203) 235 235 292 405 0) (f8 188 242 (-9678) (-12974) 121 (-9660) 292 462) (f8 185 185 121 (-17742) 64 121 235 405) (f8 185 128 121 (-17116) (-17049) (-12267) (-5956) 405) (f8 128 128 128 71 71 128 (-4412) 412) (f8 0 71 71 71 71 128 242 412) (f8 0 0 14 14 71 128 242 0)
private def m3 := f64 (f8 0 228 228 284 398 469 583 0) (f8 57 114 (-9198) (-12409) 228 299 412 0) (f8 0 57 57 57 114 171 284 455) (f8 0 0 0 0 0 57 171 341) (f8 0 (-9426) (-17916) (-57) (-23385) (-17589) 114 284) (f8 0 (-7883) (-57) (-114) (-114) (-15054) 57 228) (f8 7 (-3744) (-114) (-12629) (-114) (-9092) 57 228) (f8 0 0 (-171) (-171) (-117) (-60) 53 0)
private def m4 := f64 (f8 0 1877 1280 821 592 592 821 0) (f8 1648 960 (-4800) 133 (-96) (-96) 133 0) (f8 960 272 (-187) (-416) (-14405) (-555) (-325) 133) (f8 501 (-187) (-645) (-19488) (-19488) (-784) (-555) (-96)) (f8 272 (-416) (-14299) (-1104) (-1104) (-14352) (-555) (-96)) (f8 272 (-4875) (-10805) (-14416) (-1104) (-875) (-416) 133) (f8 501 (-187) (-645) (-875) (-875) (-645) (-187) 165) (f8 0 0 (-187) (-416) (-416) (-187) 0 0)
private def m5 := f64 (f8 0 1968 405 821 (-3291) 592 779 0) (f8 1803 1115 592 133 (-96) (-96) 91 0) (f8 (-1355) 427 (-32) (-325) (-22037) (-17477) (-368) (-139)) (f8 656 (-32) (-491) (-28213) (-784) (-784) (-597) (-368)) (f8 427 (-261) (-720) (-25173) (-25168) (-19072) (-597) (-368)) (f8 427 (-261) (-720) (-949) (-949) (-720) (-368) (-139)) (f8 459 (-229) (-688) (-917) (-13397) (-688) (-229) 320) (f8 0 0 (-459) (-688) (-688) (-2091) 0 0)
private def m6 := f64 (f8 0 (-608) (-1504) (-5888) (-5888) (-8576) (-1536) 0) (f8 (-832) (-5888) (-1312) (-1504) (-1408) (-2624) (-1888) 0) (f8 (-1184) (-1536) (-1184) (-1056) (-1056) (-1184) (-2624) (-1184)) (f8 (-1408) (-1408) (-1056) 0 0 (-1056) (-1408) (-1056)) (f8 (-5888) (-1408) (-1056) 0 (-352) (-1056) (-1408) (-5888)) (f8 (-1408) (-1536) (-1184) (-1056) (-1056) (-1184) (-2240) (-8608)) (f8 (-15893) (-1184) (-2624) (-1504) (-1504) (-2240) (-5899) (-2944)) (f8 0 0 (-1504) (-1856) (-5888) (-8992) (-16203) 0)
private def m7 := f64 (f8 0 2944 2208 1856 1856 1504 (-6752) 0) (f8 2944 1888 1312 1408 1408 1536 1184 0) (f8 2112 1536 1056 704 352 704 1536 (-1611)) (f8 96 1408 704 352 (-2624) (-192) 1408 1760) (f8 96 1408 0 0 0 (-192) 1408 96) (f8 (-1600) 1536 704 (-192) 352 704 1536 1184) (f8 1536 1888 1312 1408 1408 1312 85 832) (f8 0 0 0 64 1856 0 608 0)
private def m8 := f64 (f8 0 11 (-448) (-768) (-587) (-267) (-320) 0) (f8 (-288) (-139) (-128) (-448) (-267) 53 (-640) 0) (f8 (-608) (-288) (-288) (-128) 192 0 (-320) (-640)) (f8 (-288) 32 32 (-5792) 32 (-2976) (-608) (-320)) (f8 (-288) 32 352 32 352 32 (-288) (-320)) (f8 (-608) (-320) 0 320 320 0 (-320) (-640)) (f8 (-6549) (-640) (-320) 0 0 (-320) (-640) (-960)) (f8 0 0 (-640) (-320) (-768) (-640) (-6859) 0)
private def m9 := f64 (f8 0 960 640 320 320 640 960 0) (f8 960 640 320 (-4992) 0 320 640 0) (f8 640 320 (-7936) (-11008) (-320) (-7989) 288 608) (f8 320 288 (-32) (-15573) (-32) (-352) (-32) 288) (f8 320 608 (-10859) (-15467) 288 (-10912) (-4960) 288) (f8 640 320 (-7947) (-192) 128 288 288 608) (f8 960 267 (-53) (-5013) 448 (-2987) 139 (-341)) (f8 0 0 267 587 768 309 (-501) 0)
private def m10 := f64 (f8 0 (-12267) (-5728) 0 (-3392) (-160) (-896) 0) (f8 (-12416) (-3392) (-448) (-160) (-160) (-896) (-1344) 0) (f8 (-160) (-448) 0 288 (-480) (-160) (-896) (-1344)) (f8 (-608) (-160) (-160) 288 1632 (-480) (-160) 0) (f8 (-160) (-160) 288 736 (-2272) 288 (-160) 0) (f8 (-608) (-608) (-160) 288 288 (-160) (-896) (-1344)) (f8 (-12245) (-1344) (-896) (-160) (-160) (-608) (-3403) (-12363)) (f8 0 0 (-6208) (-3424) (-608) (-6112) (-12555) 0)
private def m11 := f64 (f8 0 1504 1056 608 608 1056 1792 0) (f8 1792 1056 608 160 160 608 1056 0) (f8 448 608 160 (-288) (-2208) 160 608 608) (f8 0 160 (-736) (-5024) (-736) (-2208) 160 160) (f8 0 160 (-1184) (-5024) (-1184) 160 160 608) (f8 448 608 (-736) (-1184) (-736) 0 448 160) (f8 1792 1056 608 160 160 448 896 (-5899)) (f8 0 0 (-1792) (-32) 0 448 1344 0)
private def m12 := f64 (f8 0 747 480 0 288 (-4544) (-10752) 0) (f8 0 267 0 480 480 (-128) (-2603) 0) (f8 480 0 480 960 960 480 (-128) 480) (f8 0 480 960 1440 0 960 480 0) (f8 0 480 960 0 0 960 480 0) (f8 (-480) 0 480 960 0 480 0 256) (f8 0 (-480) 0 480 480 0 256 736) (f8 0 0 (-480) 0 (-2368) 480 0 0)
private def m13 := f64 (f8 0 0 (-480) 0 0 480 960 0) (f8 (-736) (-256) 0 (-480) (-480) 0 480 0) (f8 (-256) 0 (-480) (-3104) (-3104) (-480) 0 480) (f8 0 (-480) (-3104) (-6048) (-6048) (-3104) (-480) 0) (f8 0 (-480) (-960) (-6048) (-6048) (-960) (-480) 0) (f8 (-480) 0 (-1696) (-960) (-3104) (-480) 0 (-480)) (f8 (-5653) 480 (-64) (-480) (-480) 0 (-267) 0) (f8 0 0 (-1920) (-288) 0 (-1824) (-5963) 0)
private def m14 := f64 (f8 0 347 459 453 341 229 0 0) (f8 571 459 571 565 229 117 (-112) 0) (f8 565 (-4677) (-10731) (-14384) 341 229 0 (-112)) (f8 677 565 677 565 453 341 112 0) (f8 789 677 565 677 565 453 224 112) (f8 901 789 677 565 (-14160) 341 229 224) (f8 1013 901 789 677 565 (-4720) 331 219) (f8 0 0 677 565 677 565 443 0)
private def m15 := f64 (f8 0 (-453) (-565) (-677) (-565) (-677) (-789) 0) (f8 (-219) (-341) (-453) (-565) (-8272) (-789) (-901) 0) (f8 (-224) (-229) (-341) (-453) (-565) (-677) (-789) (-901)) (f8 (-112) (-8037) (-453) (-565) (-677) (-565) (-677) (-789)) (f8 0 (-229) (-341) (-453) (-20091) (-15072) (-565) (-677)) (f8 112 (-117) (-11227) (-341) (-453) (-565) (-453) (-565)) (f8 224 (-5) (-117) (-7931) (-8000) (-571) (-459) (-571)) (f8 0 0 (-229) (-341) (-453) (-459) (-347) 0)
private def a0 := f8 555 272 299 277 (-5) (-27) 0 (-283)
private def a1 := f8 283 0 27 5 (-277) (-299) (-272) (-555)
private def a2 := f8 629 491 373 235 117 (-21) (-139) (-277)
private def a3 := f8 (-6354) (-6343) (-6333) (-6269) (-6141) (-6013) (-5949) (-5938)
private def a4 := f8 (-416) (-405) (-395) (-331) (-267) (-139) (-11) 0
private def a5 := f8 6610 6621 6503 6439 6503 6695 7015 7026
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,36,a1⟩,⟨15,(-7),32,a2⟩,⟨7,7,0,a3⟩,⟨39,0,0,a4⟩,⟨55,0,16,a5⟩]
private def a6 := f8 (-347) (-1602) (-2491) (-3899) (-3899) (-3355) (-4113) (-3931)
private def a7 := f8 3364 3524 3620 3755 3652 4011 3972 4331
private def a8 := f8 (-807) (-647) (-487) (-352) (-818) (-96) 0 160
private def a9 := f8 5410 5570 5666 2697 2758 4639 6217 6377
private def sx1 : List ChainStep := [⟨11,(-12),16,a6⟩,⟨5,14,0,a7⟩,⟨17,0,0,a8⟩,⟨53,0,8,a9⟩]
private def a10 := f8 53 (-43) 299 171 0 (-171) (-267) (-363)
private def a11 := f8 21 (-75) (-245) (-4384) (-4448) (-2432) (-299) (-427)
private def a12 := f8 (-192) (-43) 53 341 437 587 683 971
private def a13 := f8 (-3424) 0 0 0 0 0 0 (-384)
private def a14 := f8 480 480 480 480 480 480 480 480
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 0 0 0 0 0 0 0 0
private def a17 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a10⟩,⟨55,0,48,a11⟩,⟨13,7,24,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,0,a17⟩]
private def a18 := f8 1280 896 384 0 0 384 1152 1483
private def a19 := f8 0 (-512) (-896) (-1280) (-1280) (-896) (-128) 203
private def a20 := f8 0 0 0 0 0 0 0 0
private def a21 := f8 (-10795) (-10795) (-10795) (-10795) (-10795) (-10795) (-11297) (-10795)
private def a22 := f8 10843 10843 10843 10843 10843 10843 10843 10843
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 24 24 24 24 24 24 24 24
private def sx3 : List ChainStep := [⟨20,7,0,a18⟩,⟨62,0,48,a19⟩,⟨6,0,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩,⟨55,0,24,a25⟩]
private def a26 := f8 (-1448) (-1718) (-1853) (-1988) (-1988) (-1853) (-2173) (-2443)
private def a27 := f8 2849 2578 2258 1988 1853 1853 1988 1853
private def a28 := f8 (-730) 17 17 17 17 17 17 17
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def a31 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,(-5),0,a26⟩,⟨53,0,16,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,0,a31⟩]
private def a32 := f8 (-316) (-128) 0 228 356 (-60) 36 (-92)
private def a33 := f8 448 320 128 0 128 256 484 612
private def a34 := f8 (-492) (-641) (-801) (-961) (-961) (-801) (-694) (-854)
private def a35 := f8 320 469 320 160 0 0 107 267
private def a36 := f8 203 53 (-107) (-267) (-267) (-160) 0 (-160)
private def a37 := f8 363 203 43 (-107) (-107) 0 149 (-235)
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,72,a33⟩,⟨8,(-5),0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,24,a37⟩]
private def a38 := f8 (-721) (-459) (-449) (-486) (-529) (-438) (-449) (-358)
private def a39 := f8 561 427 438 401 (-2703) 449 438 529
private def a40 := f8 (-103) (-39) (-103) (-93) (-82) (-103) (-39) (-82)
private def a41 := f8 43 (-21) 43 0 (-107) 53 0 (-64)
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,3,a39⟩,⟨9,7,0,a40⟩,⟨49,0,16,a41⟩]
private def a42 := f8 32 160 0 160 160 0 160 0
private def a43 := f8 171 11 171 11 11 171 0 139
private def a44 := f8 (-171) (-171) (-171) (-171) (-171) (-171) (-171) (-171)
private def a45 := f8 (-14587) (-14587) (-14587) (-14587) (-14587) (-14587) (-14587) (-14587)
private def a46 := f8 (-13619) (-13619) (-13811) (-13619) (-13619) (-13619) (-13619) (-13619)
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,40,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,40,a46⟩]
private def a47 := f8 (-192) (-160) (-768) 0 0 (-181) (-192) (-224)
private def a48 := f8 32 0 (-11) (-192) (-192) 0 (-32) 0
private def a49 := f8 171 181 192 192 192 192 192 192
private def a50 := f8 (-15179) (-15051) (-15051) (-15051) (-15051) (-15051) (-15041) (-15030)
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,48,a48⟩,⟨12,0,0,a49⟩,⟨38,0,48,a50⟩]
private def a51 := f8 (-4192) 0 0 0 0 0 0 0
private def a52 := f8 (-960) 0 0 0 0 0 0 0
private def a53 := f8 64 64 64 64 64 64 64 64
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,64,a53⟩]
private def a54 := f8 0 0 0 0 0 0 0 0
private def a55 := f8 0 0 0 0 0 0 0 0
private def a56 := f8 0 0 0 0 0 0 0 0
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,72,a56⟩]
private def b0 := f8 (-443) (-341) (-272) (-203) (-101) 0 101 235
private def b1 := f8 (-677) (-576) (-475) (-405) (-336) (-235) (-133) 0
private def b2 := f8 (-453) (-304) (-155) (-5) 144 293 443 592
private def b3 := f8 (-7689) (-7636) (-7657) (-7620) (-7625) (-7700) (-7711) (-7689)
private def b4 := f8 8436 8383 6740 8399 8393 8415 8468 8415
private def b5 := f8 53 21 (-2624) (-235) (-5515) (-64) 0 53
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,4,b1⟩,⟨15,7,32,b2⟩,⟨7,(-5),0,b3⟩,⟨39,0,0,b4⟩,⟨55,0,16,b5⟩]
private def b6 := f8 (-80) 240 16 (-80) (-48) 112 400 (-80)
private def b7 := f8 672 576 480 384 288 192 96 0
private def b8 := f8 288 192 96 0 (-96) (-192) (-288) (-384)
private def b9 := f8 0 (-96) (-320) (-480) (-576) (-608) (-576) (-672)
private def sy1 : List ChainStep := [⟨11,2,16,b6⟩,⟨5,0,0,b7⟩,⟨17,0,0,b8⟩,⟨53,0,8,b9⟩]
private def b10 := f8 (-4341) (-4683) (-5024) (-5365) (-5269) (-4981) (-4555) (-4459)
private def b11 := f8 4405 4501 4597 0 5312 4971 4629 4288
private def b12 := f8 245 149 0 (-96) (-192) (-480) (-576) (-725)
private def b13 := f8 (-19339) (-18955) (-18955) (-18955) (-18955) (-18955) (-18955) (-18955)
private def b14 := f8 19403 19681 19393 19681 19681 19681 19681 19681
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 (-3424)
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b10⟩,⟨55,0,48,b11⟩,⟨13,(-7),24,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,24,b17⟩]
private def b18 := f8 (-26663) (-27068) (-27836) (-28220) (-28220) (-28092) (-27708) (-26940)
private def b19 := f8 28673 28140 27372 26988 26988 27244 28140 28268
private def b20 := f8 0 0 0 0 0 0 0 (-3424)
private def b21 := f8 0 0 0 0 0 0 0 0
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 18955 18955 18955 18955 18955 18955 18955 18955
private def b24 := f8 (-18955) (-18955) (-18955) (-18955) (-18955) (-18955) (-18955) (-18955)
private def b25 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,(-7),0,b18⟩,⟨62,0,48,b19⟩,⟨6,0,0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,0,b24⟩,⟨55,0,0,b25⟩]
private def b26 := f8 (-153) (-153) (-153) (-153) (-135) 0 270 338
private def b27 := f8 135 153 153 153 153 288 558 644
private def b28 := f8 17 17 17 17 (-143) 17 17 17
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def b31 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,7,0,b26⟩,⟨53,0,16,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,0,b31⟩]
private def b32 := f8 (-9407) (-9051) (-8870) (-8689) (-8863) (-9044) (-9226) (-9407)
private def b33 := f8 0 (-181) (-363) (-544) (-718) (-537) (-356) (-174)
private def b34 := f8 9300 9407 9300 9140 9300 9311 9418 9524
private def b35 := f8 107 0 0 0 11 117 224 117
private def b36 := f8 (-224) (-224) (-331) (-331) (-320) (-213) (-107) (-107)
private def b37 := f8 (-24439) (-24429) (-24535) (-24535) (-24535) (-24514) (-24322) (-24311)
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,72,b33⟩,⟨8,7,0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,24,b37⟩]
private def b38 := f8 (-16) (-27) (-80) (-53) (-53) (-27) 0 117
private def b39 := f8 101 0 (-53) (-27) (-27) 0 117 144
private def b40 := f8 (-162) (-215) (-215) (-151) (-151) (-151) (-98) (-130)
private def b41 := f8 64 11 75 75 (-85) 128 128 96
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,3,b39⟩,⟨9,7,0,b40⟩,⟨49,0,16,b41⟩]
private def b42 := f8 (-12939) (-12939) (-12971) (-12811) (-12779) (-12939) (-12950) (-12939)
private def b43 := f8 0 11 0 (-160) (-128) 32 0 0
private def b44 := f8 12939 12939 12939 12939 12939 12939 12939 12939
private def b45 := f8 0 0 0 0 0 0 0 0
private def b46 := f8 40 40 (-152) 40 40 (-152) 40 40
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,40,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,40,b46⟩]
private def b47 := f8 (-12379) (-12187) (-12379) (-12187) (-12155) (-12763) (-12187) (-12379)
private def b48 := f8 11611 11419 11579 11387 11419 11611 11419 11611
private def b49 := f8 160 768 768 768 768 768 768 768
private def b50 := f8 192 192 192 0 192 192 192 (-128)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,48,b48⟩,⟨12,0,0,b49⟩,⟨38,0,48,b50⟩]
private def b51 := f8 (-19387) (-19387) (-19387) (-19387) (-19387) (-19387) (-19387) (-19387)
private def b52 := f8 18427 19387 19387 19387 19387 19387 19387 19387
private def b53 := f8 64 64 64 (-256) (-256) 64 64 (-256)
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,64,b53⟩]
private def b54 := f8 15403 15403 15403 15403 15403 15403 15403 15403
private def b55 := f8 (-15403) (-15403) (-15403) (-15403) (-15403) (-15403) (-15403) (-15403)
private def b56 := f8 72 72 72 72 72 72 61 72
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,72,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a13 (xIdx s) + a20 (xIdx s) + b13 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => a6 (xIdx s) + b6 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a12 (xIdx s) + a21 (xIdx s) + b12 (yIdx s) + b21 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => m2 s + a8 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => m4 s + a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m6 s
  | 24 => m8 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => a10 (xIdx s) + a22 (xIdx s) + b10 (yIdx s) + b22 (yIdx s)
  | 28 => m10 s
  | 30 => m12 s
  | 31 => m14 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => m5 s + a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m1 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m7 s
  | 48 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 49 => m9 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => m3 s + a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 55 => a5 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m11 s
  | 61 => m13 s
  | 62 => a17 (xIdx s) + a19 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b19 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => m15 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2265740 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 17 s1 = true → okP 53 s2 = true → m2 s1 + m3 s2 - 7 * ((X s1 + X s2 + (-5)) ^ 2 + (Y s1 + Y s2 + 7) ^ 2) ≤ 65 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m4 s1 + m5 s2 - 28 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -771 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m6 s1 + m7 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m8 s1 + m9 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m10 s1 + m11 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m12 s1 + m13 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m14 s1 + m15 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 4635 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 23 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 17 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -28246 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -15051 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ -72 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -63 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -32 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -23 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 22 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -24558 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 16 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 192 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 15) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2265740 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_15 : m0 (q 14) + m1 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_18 : m2 (q 17) + m3 (q 53) - 7 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 65 := by
    have hb := b2_18_ok (q 17) (q 53) (fun e => (by decide : (17 : Fin 64) ≠ 53) (q.injective e)) (hokS 17 (by decide)) (hokS 53 (by decide)) (hokP 17) (hokP 53)
    have hsx : Sx q 18 = X (q 17) + X (q 53) + (-5) := by rw [Sx_18, hq35, Xf_15]; try ring
    have hsy : Sy q 18 = Y (q 17) + Y (q 53) + 7 := by rw [Sy_18, hq35, Yf_15]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) + m5 (q 39) - 28 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -771 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m6 (q 22) + m7 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m8 (q 24) + m9 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m10 (q 28) + m11 (q 57) - 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m12 (q 30) + m13 (q 61) - 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m14 (q 31) + m15 (q 63) - 28 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 0 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) - (36 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx0 1 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, Xf_57, Xf_7]; ring
  have hcx_1 : (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) - (16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2) ≤ 4635 := by
    convert chainVal_zero_le_dpList xq sx1 4635 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq35, hq41, hq47, hq59, Xf_57, Xf_63, Xf_15, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, hq41, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) - (48 * Sx q 21 ^ 2 + 24 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (16 * Sx q 18 ^ 2) ≤ 23 := by
    convert chainVal_zero_le_dpList xq sx4 23 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq35, Xf_15]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_15]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (3 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx6 17 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -28246 := by
    convert chainVal_zero_le_dpList xq sx7 (-28246) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ -15051 := by
    convert chainVal_zero_le_dpList xq sx8 (-15051) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList xq sx10 (-72) dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) - (4 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -63 := by
    convert chainVal_zero_le_dpList yq sy0 (-63) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, Yf_57, Yf_7]; ring
  have hcy_1 : (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) - (16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2) ≤ -32 := by
    convert chainVal_zero_le_dpList yq sy1 (-32) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq35, hq41, hq47, hq59, Yf_57, Yf_63, Yf_15, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 24 * Sy q 7 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList yq sy2 (-23) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq41, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) - (48 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq41, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (16 * Sy q 18 ^ 2) ≤ 22 := by
    convert chainVal_zero_le_dpList yq sy4 22 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, hq35, Yf_15]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2) ≤ -24558 := by
    convert chainVal_zero_le_dpList yq sy5 (-24558) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9, hq35, Yf_15]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (3 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy6 16 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 192 := by
    convert chainVal_zero_le_dpList yq sy8 192 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 17) + m3 (q 53)) + (m4 (q 19) + m5 (q 39)) + (m6 (q 22) + m7 (q 45)) + (m8 (q 24) + m9 (q 49)) + (m10 (q 28) + m11 (q 57)) + (m12 (q 30) + m13 (q 61)) + (m14 (q 31) + m15 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) + (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) + (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a13 (xq 6) + a20 (xq 6) + b13 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (a6 (xq 11) + b6 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a12 (xq 13) + a21 (xq 13) + b12 (yq 13) + b21 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (m2 (q 17) + a8 (xq 17) + a26 (xq 17) + a35 (xq 17) + b8 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (m4 (q 19) + a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m6 (q 22)) + 0 + (m8 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (a10 (xq 27) + a22 (xq 27) + b10 (yq 27) + b22 (yq 27)) + (m10 (q 28)) + 0 + (m12 (q 30)) + (m14 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a23 (xq 34) + b15 (yq 34) + b23 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (m5 (q 39) + a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (a43 (xq 43) + b43 (yq 43)) + (m1 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m7 (q 45)) + 0 + 0 + (a16 (xq 48) + a24 (xq 48) + b16 (yq 48) + b24 (yq 48)) + (m9 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (m3 (q 53) + a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + (a5 (xq 55) + a11 (xq 55) + a25 (xq 55) + b5 (yq 55) + b11 (yq 55) + b25 (yq 55)) + (a56 (xq 56) + b56 (yq 56)) + (m11 (q 57)) + 0 + 0 + 0 + (m13 (q 61)) + (a17 (xq 62) + a19 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b19 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (m15 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 7 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 28 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 28 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 36 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2 + 48 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 18 ^ 2 + 72 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2 + 3 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 4 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2 + 48 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 24 * Sy q 7 ^ 2 + 48 * Sy q 21 ^ 2 + 16 * Sy q 18 ^ 2 + 72 * Sy q 27 ^ 2 + 24 * Sy q 9 ^ 2 + 3 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 144 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 18), sq_nonneg (Sy q 18), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_18, h2d_20, h2d_23, h2d_25, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L5

namespace L6
private def U := f64 (f8 (-17463) (-16183) (-15783) (-14071) (-15543) 0 0 0) (f8 0 (-1) 0 0 (-15735) (-41590) 0 0) (f8 0 0 0 0 0 0 0 76368) (f8 0 (-24494) 1 0 (-26478) 108976 (-25646) 3701) (f8 (-10775) (-12407) 0 79920 (-17463) (-26774) 0 0) (f8 (-17463) 106624 (-17463) (-26805) 0 (-28878) (-17463) 113680) (f8 0 (-379) (-11303) 14108 (-17463) 0 (-9703) 1) (f8 (-10103) 0 (-17463) 138768 (-17463) 0 0 3618)
private def V := f64 (f8 0 62675 48283 42103 42103 48283 62751 0) (f8 62675 42103 31991 27383 27383 31991 42331 62923) (f8 48283 31991 23607 20023 20023 23607 31991 48283) (f8 42103 27383 20023 17975 17975 20023 27383 42103) (f8 42103 27383 20023 17975 17975 20023 27383 42103) (f8 48283 31991 23607 20023 20023 23607 31991 48283) (f8 62575 42275 31991 27383 27383 31991 42231 62875) (f8 0 0 48291 42103 42103 48291 0 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 41 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 57 && s.val != 62 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-9810) (-10066) (-10194) (-10194) (-10066) (-9810) 0) (f8 (-9810) (-10194) (-10450) (-10578) (-10578) (-10450) (-10194) (-9810)) (f8 (-10066) (-10450) (-10706) (-10834) (-10834) (-10706) (-10450) (-10066)) (f8 (-10194) (-10578) (-10834) (-10962) (-10962) (-10834) (-10578) (-10194)) (f8 (-10194) (-10578) (-10834) (-10962) (-10962) (-10834) (-10578) (-10194)) (f8 (-10066) (-10450) (-10706) (-10834) (-10834) (-10706) (-10450) (-10066)) (f8 (-9810) (-10194) (-10450) (-10578) (-10578) (-10450) (-10194) (-9810)) (f8 0 0 (-10066) (-10194) (-10194) (-10066) 0 0)
private def m1 := f64 (f8 0 (-4903) (-5031) (-4903) (-4903) (-5131) (-5003) 0) (f8 (-5031) (-4903) (-6695) (-8039) (-5159) (-5259) (-5131) (-5259)) (f8 (-5031) (-6695) (-4775) (-12583) (-12583) (-5387) (-6695) (-5131)) (f8 (-4903) (-8039) (-12583) (-16487) (-16487) (-12583) (-8039) (-4903)) (f8 (-4903) (-5123) (-12583) (-5123) (-5287) (-12583) (-8039) (-4903)) (f8 (-5031) (-4995) (-5123) (-12583) (-5379) (-5287) (-6695) (-5031)) (f8 (-5159) (-5031) (-4903) (-5123) (-5251) (-5159) (-5031) (-5159)) (f8 0 0 (-5031) (-4903) (-4867) (-5139) 0 0)
private def m2 := f64 (f8 0 128 (-36) (-164) (-128) 0 128 0) (f8 128 0 (-5632) (-36) 0 (-5596) 0 128) (f8 (-72) 128 256 348 (-15516) (-11804) (-36) 0) (f8 (-128) (-8356) 384 (-20764) (-20764) 220 0 (-128)) (f8 (-128) 0 384 384 0 (-15516) (-8284) (-128)) (f8 (-72) 128 356 256 (-128) (-256) (-5596) 0) (f8 228 100 (-5632) 0 0 (-5596) (-128) 0) (f8 0 0 0 (-128) (-128) 0 0 0)
private def m3 := f64 (f8 0 (-55) 1674 (-968) 1425 1425 1425 0) (f8 1923 1175 676 427 (-7785) 676 676 926) (f8 1175 427 (-11214) (-321) (-321) (-11214) (-5211) 427) (f8 676 (-72) (-571) (-19862) (-19864) (-14780) (-72) 177) (f8 427 (-7767) (-14762) (-1070) (-19846) (-820) (-321) 0) (f8 427 (-321) (-11178) (-1070) (-1070) (-820) (-321) 0) (f8 676 (-72) (-5210) (-820) (-820) (-571) (-249) 0) (f8 0 0 (-72) (-321) (-321) (-72) 0 0)
private def m4 := f64 (f8 0 722 1674 1247 748 499 499 0) (f8 1923 1175 676 427 0 (-249) (-249) 0) (f8 1175 427 (-17300) (-22228) (-22242) (-17300) (-748) (-1644)) (f8 676 (-10253) (-571) (-25464) (-25478) (-19000) (-998) (-748)) (f8 427 (-321) (-820) (-28302) (-28316) (-998) (-998) (-748)) (f8 427 (-321) (-17278) (-1070) (-22220) (-820) (-748) (-1622)) (f8 427 (-321) (-820) (-1070) (-1070) (-820) (-499) 0) (f8 0 0 (-998) (-1247) (-1247) (-998) 0 0)
private def m5 := f64 (f8 0 (-16887) (-15831) (-16055) (-16407) (-16055) (-30783) 0) (f8 (-17591) (-17239) (-17303) (-16151) (-16055) (-17303) (-20731) (-30955)) (f8 (-23227) (-16887) (-15831) (-15703) (-15703) (-15831) (-17303) (-16759)) (f8 (-16503) (-16151) (-15703) (-17111) (-15351) (-15703) (-16055) (-20503)) (f8 (-20503) (-16055) (-15703) (-16055) (-15703) (-15703) (-16151) (-15703)) (f8 (-15575) (-17303) (-15831) (-15703) (-15703) (-15831) (-17303) (-15575)) (f8 (-30607) (-20675) (-15927) (-16055) (-16151) (-16503) (-20631) (-15223)) (f8 0 0 (-16279) (-20503) (-16503) (-16855) 0 0)
private def m6 := f64 (f8 0 15927 16855 16503 16407 13075 16631 0) (f8 15223 15575 15927 16055 16055 15927 16279 7395) (f8 15575 15927 15831 15703 15703 15351 15927 15575) (f8 15703 16055 14455 15703 16055 14455 16055 14775) (f8 14775 16055 14455 15351 12023 14455 16055 16503) (f8 16759 16183 15351 15703 15703 15831 15927 13075) (f8 7743 16535 16183 16055 16055 16183 16535 17591) (f8 0 0 16055 16407 14775 13067 0 0)
private def m7 := f64 (f8 0 (-11319) (-11639) (-11327) (-11647) (-11639) (-11319) 0) (f8 (-11959) (-11639) (-11319) (-11007) (-11575) (-11319) (-11639) (-17931)) (f8 (-11639) (-11319) (-10999) (-13943) (-10367) (-10999) (-11319) (-11639)) (f8 (-11319) (-10999) (-13943) (-9719) (-16759) (-10039) (-10999) (-11703)) (f8 (-11319) (-10999) (-13943) (-9719) (-16759) (-13943) (-10999) (-11319)) (f8 (-11639) (-11319) (-12663) (-10039) (-13943) (-12663) (-11319) (-13019)) (f8 (-11959) (-11639) (-11319) (-10999) (-11575) (-11319) (-11639) (-11319)) (f8 0 0 (-11639) (-11319) (-11319) (-11639) 0 0)
private def m8 := f64 (f8 0 640 320 0 0 320 640 0) (f8 0 320 0 (-4960) (-4802) (-2910) 320 640) (f8 320 (-3292) 0 (-960) (-11166) (-8250) 0 320) (f8 0 (-640) (-11322) (-15932) (-1600) (-11322) (-320) (-156)) (f8 (-92) (-960) (-11258) (-1280) (-15710) (-1280) (-5048) 0) (f8 320 (-3292) (-8250) (-960) (-11166) (-960) 0 320) (f8 640 320 (-312) (-632) (-320) 0 320 640) (f8 0 0 320 328 8 320 0 0)
private def m9 := f64 (f8 0 60 34 9 (-17) (-43) (-68) 0) (f8 60 68 26 0 (-26) (-51) (-77) (-85)) (f8 34 43 17 (-9) (-17) (-43) (-68) (-77)) (f8 9 17 26 0 (-9) (-17) (-43) (-51)) (f8 (-34) (-26) (-17) (-9) 0 (-7836) 0 (-9)) (f8 (-60) (-68) (-60) (-34) (-9) 17 9 17) (f8 (-85) (-94) (-85) (-60) (-17) 9 34 26) (f8 0 0 (-94) (-68) (-26) 0 0 0)
private def m10 := f64 (f8 0 (-26) (-17) 9 34 60 102 0) (f8 (-26) (-34) (-26) 0 26 51 60 68) (f8 (-17) (-26) (-17) (-16235) 17 (-14835) 17 26) (f8 (-9) 0 (-9) (-23065) (-23091) (-20129) (-9) 0) (f8 17 (-9229) 17 9 (-17) (-26) (-34) (-26)) (f8 43 34 26 17 (-16306) (-51) (-60) (-51)) (f8 85 60 34 9 (-34) (-60) (-68) (-60)) (f8 0 0 26 0 (-26) (-51) 0 0)
private def m11 := f64 (f8 0 248 174 248 470 544 418 0) (f8 0 (-1238) 248 322 396 470 344 270) (f8 (-74) (-5900) (-12258) 248 470 396 322 344) (f8 0 74 248 322 396 322 396 470) (f8 174 100 (-15968) 396 322 396 322 396) (f8 100 174 248 322 248 (-11961) 396 470) (f8 174 100 (-5790) 248 (-8357) 396 322 396) (f8 0 0 100 174 248 322 0 0)
private def m12 := f64 (f8 0 (-248) (-322) (-248) (-174) (-100) (-26) 0) (f8 (-396) (-322) (-396) (-14709) (-248) (-174) (-100) (-174)) (f8 (-470) (-396) (-15882) (-248) (-18338) (-248) (-174) (-100)) (f8 (-396) (-322) (-396) (-322) (-396) (-18182) (-100) (-174)) (f8 (-570) (-396) (-322) (-396) (-322) (-248) (-174) (-100)) (f8 (-396) (-322) (-396) (-470) (-396) (-174) (-100) 74) (f8 (-270) (-396) (-470) (-396) (-322) (-248) (-4714) (-100)) (f8 0 0 (-544) (-470) (-396) (-174) 0 0)
private def m13 := f64 (f8 0 11127 10679 11127 8375 11575 (-753) 0) (f8 (-677) 8375 11127 11575 11575 11127 10359 (-925)) (f8 11575 10807 11511 11575 12023 11575 10807 10359) (f8 8375 11575 12023 9463 12471 11255 11575 8375) (f8 11703 11575 11255 12471 13367 11255 11575 8375) (f8 11767 11319 11767 12023 11255 11767 11127 10679) (f8 (-577) 10871 10807 11575 11575 10807 8247 (-877)) (f8 0 0 10679 8375 11127 6027 0 0)
private def m14 := f64 (f8 0 (-9911) (-10679) (-11127) (-11127) (-10679) (-10423) 0) (f8 (-17683) (-10871) (-11319) (-11575) (-11575) (-11319) (-10871) (-17931)) (f8 (-10679) (-11319) (-12471) (-13943) (-13943) (-12663) (-11319) (-13019)) (f8 (-11127) (-11575) (-13943) (-16759) (-16759) (-13943) (-11575) (-11703)) (f8 (-11127) (-11575) (-13943) (-16759) (-12023) (-13943) (-11575) (-11255)) (f8 (-10679) (-11127) (-12663) (-12023) (-11575) (-12663) (-11127) (-11575)) (f8 (-9911) (-10679) (-11127) (-11575) (-11575) (-11127) (-10679) (-11127)) (f8 0 0 (-11575) (-11127) (-11127) (-10679) 0 0)
private def m15 := f64 (f8 0 10679 6131 10903 8343 10199 10519 0) (f8 (-325) 10199 10519 11159 11159 10519 10039 (-573)) (f8 6131 10679 11159 11639 11479 10999 10519 6131) (f8 10679 11159 10583 8663 11959 11479 11159 10903) (f8 10679 11159 10583 13079 11639 10583 11159 10903) (f8 6131 10775 11255 10583 10583 10967 10775 6131) (f8 (-225) 10039 10519 11159 11159 10519 10295 (-525)) (f8 0 0 6123 10679 8343 11159 0 0)
private def m16 := f64 (f8 0 (-10679) (-11159) (-10679) (-10679) (-12091) (-9559) 0) (f8 (-9815) (-10903) (-10775) (-11159) (-11159) (-10775) (-10295) (-16747)) (f8 (-10423) (-10775) (-10967) (-12119) (-12599) (-12375) (-10775) (-12091)) (f8 (-10903) (-11159) (-11159) (-12599) (-16727) (-13783) (-11159) (-10679)) (f8 (-10903) (-11159) (-11479) (-11959) (-12599) (-13783) (-11159) (-10679)) (f8 (-10423) (-10679) (-10999) (-13783) (-11639) (-11159) (-10679) (-10199)) (f8 (-9559) (-10039) (-10679) (-11159) (-11159) (-10775) (-10199) (-9719)) (f8 0 0 (-10199) (-10679) (-10903) (-12099) 0 0)
private def a0 := f8 48 0 44 (-4) 40 44 88 40
private def a1 := f8 7 (-41) 3 7 51 3 47 (-1)
private def a2 := f8 (-2327) (-1515) (-1307) (-1895) (-2483) (-2751) (-2963) (-3155)
private def a3 := f8 3044 2980 3032 3148 3160 3032 3032 3044
private def a4 := f8 (-156) (-52) (-116) (-3006) (-168) (-104) 0 (-156)
private def a5 := f8 14232 14336 14144 14080 10040 14196 14388 14324
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,64,a1⟩,⟨15,(-7),32,a2⟩,⟨7,7,0,a3⟩,⟨39,0,0,a4⟩,⟨55,0,16,a5⟩]
private def a6 := f8 0 0 0 0 0 0 0 0
private def a7 := f8 0 0 0 0 0 0 0 0
private def a8 := f8 0 0 0 0 (-604) 0 0 0
private def a9 := f8 1318 1318 0 1222 (-1414) 101 1318 1318
private def sx1 : List ChainStep := [⟨11,0,0,a6⟩,⟨5,14,0,a7⟩,⟨17,0,0,a8⟩,⟨53,0,8,a9⟩]
private def a10 := f8 4994 4972 5026 4982 4960 4916 4894 4872
private def a11 := f8 (-5146) (-5168) (-7178) (-5234) (-5278) (-7404) (-5246) (-5268)
private def a12 := f8 36544 36700 36796 37084 37240 36644 36800 36896
private def a13 := f8 (-15987) (-15987) (-15987) (-15987) (-15987) (-15987) (-15987) (-16695)
private def a14 := f8 3670 3670 3670 3670 3670 3670 3670 3670
private def a15 := f8 512 512 0 512 512 0 512 512
private def a16 := f8 (-24526) (-24526) (-24526) (-24526) (-24526) (-24526) (-24526) (-24526)
private def a17 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a10⟩,⟨55,0,29,a11⟩,⟨13,7,24,a12⟩,⟨6,0,0,a13⟩,⟨20,0,0,a14⟩,⟨34,0,0,a15⟩,⟨48,0,0,a16⟩,⟨62,0,0,a17⟩]
private def a18 := f8 1688 536 92 0 0 384 1152 1688
private def a19 := f8 0 (-536) (-1304) (-1688) (-2740) (-1304) (-536) 616
private def a20 := f8 48 48 48 48 48 48 48 (-2636)
private def a21 := f8 0 0 0 0 0 0 0 0
private def a22 := f8 0 0 0 0 0 0 0 0
private def a23 := f8 0 0 0 0 0 0 0 0
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 (-4010) 0 0 0 (-192)
private def sx3 : List ChainStep := [⟨20,7,0,a18⟩,⟨62,0,48,a19⟩,⟨6,0,0,a20⟩,⟨13,0,0,a21⟩,⟨27,0,0,a22⟩,⟨34,0,0,a23⟩,⟨48,0,0,a24⟩,⟨55,0,24,a25⟩]
private def a26 := f8 1016 0 440 248 248 440 824 1008
private def a27 := f8 768 576 192 0 0 192 576 760
private def a28 := f8 (-992) (-992) (-992) (-992) (-992) (-992) (-992) (-992)
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def a31 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,7,0,a26⟩,⟨53,0,24,a27⟩,⟨8,0,0,a28⟩,⟨26,0,0,a29⟩,⟨44,0,0,a30⟩,⟨62,0,0,a31⟩]
private def a32 := f8 (-5740) (-5454) (-5239) (-4972) (-5015) (-5294) (-5465) (-5744)
private def a33 := f8 11279 10999 10829 10549 10507 10773 10989 11268
private def a34 := f8 (-11941) (-11941) (-11941) (-11941) (-11941) (-11941) (-11941) (-11941)
private def a35 := f8 1757 1757 1757 1757 1757 1757 1757 1757
private def a36 := f8 4649 4649 4649 4649 4649 4649 4649 4649
private def a37 := f8 0 0 0 0 0 0 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a32⟩,⟨53,0,69,a33⟩,⟨8,7,0,a34⟩,⟨17,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,24,a37⟩]
private def a38 := f8 3667 3698 3699 3681 3663 3663 3647 3713
private def a39 := f8 4765 4783 4747 4730 4730 4713 4779 4761
private def a40 := f8 (-8498) (-8535) (-8483) (-8505) (-8505) (-8531) (-8539) (-8501)
private def a41 := f8 64 (-382) 30 30 (-34) 30 (-282) 56
private def sx6 : List ChainStep := [⟨19,(-7),0,a38⟩,⟨39,0,0,a39⟩,⟨9,7,0,a40⟩,⟨49,0,16,a41⟩]
private def a42 := f8 16023 16023 15639 16023 16023 15867 16023 16023
private def a43 := f8 0 (-128) 156 0 0 156 0 0
private def a44 := f8 (-19927) (-16023) (-16023) (-16023) (-16023) (-16023) (-16023) (-16023)
private def a45 := f8 0 0 0 0 (-128) 0 0 0
private def a46 := f8 0 0 (-256) 0 0 (-256) 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a42⟩,⟨43,0,39,a43⟩,⟨10,0,0,a44⟩,⟨32,0,0,a45⟩,⟨54,0,40,a46⟩]
private def a47 := f8 15991 16183 15991 16183 16183 15991 16183 15991
private def a48 := f8 (-15991) (-16183) (-15991) (-16183) (-16183) (-15991) (-16183) (-15999)
private def a49 := f8 0 0 0 0 0 0 0 0
private def a50 := f8 (-11303) (-11047) (-11047) (-11047) (-11047) (-11047) (-11047) (-11047)
private def sx8 : List ChainStep := [⟨25,0,0,a47⟩,⟨51,0,48,a48⟩,⟨12,0,0,a49⟩,⟨38,0,48,a50⟩]
private def a51 := f8 (-4160) 0 0 0 0 0 0 0
private def a52 := f8 0 0 0 0 0 0 0 0
private def a53 := f8 256 256 256 256 0 256 256 256
private def sx9 : List ChainStep := [⟨16,0,0,a51⟩,⟨33,0,0,a52⟩,⟨50,0,64,a53⟩]
private def a54 := f8 (-14919) (-14919) (-14919) (-14919) (-14919) (-14919) (-14919) (-14919)
private def a55 := f8 14991 14991 14991 14991 14991 14991 14991 14991
private def a56 := f8 0 0 0 0 0 0 0 0
private def sx10 : List ChainStep := [⟨18,0,0,a54⟩,⟨37,0,0,a55⟩,⟨56,0,72,a56⟩]
private def b0 := f8 (-60) (-120) (-64) (-60) (-120) (-64) (-124) (-60)
private def b1 := f8 64 4 60 0 4 60 0 64
private def b2 := f8 (-988) (-912) (-592) (-272) (-548) 124 444 764
private def b3 := f8 (-13251) (-13083) (-13043) (-13095) (-13147) (-13211) (-13263) (-13251)
private def b4 := f8 8019 7775 7532 7838 7850 7532 7954 8122
private def b5 := f8 4111 4047 2453 3791 0 3803 3995 4163
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,64,b1⟩,⟨15,7,32,b2⟩,⟨7,(-5),0,b3⟩,⟨39,0,0,b4⟩,⟨55,0,16,b5⟩]
private def b6 := f8 10503 10503 10503 10503 10503 10503 10503 10503
private def b7 := f8 (-10503) (-10503) (-10503) (-10503) (-10503) (-10503) (-10503) (-10503)
private def b8 := f8 0 0 0 0 (-788) 0 0 0
private def b9 := f8 0 0 (-1589) (-3064) 0 0 0 0
private def sy1 : List ChainStep := [⟨11,0,0,b6⟩,⟨5,0,0,b7⟩,⟨17,0,0,b8⟩,⟨53,0,8,b9⟩]
private def b10 := f8 437 163 185 81 0 (-2) (-83) (-85)
private def b11 := f8 1994 1992 1911 1807 1829 0 1746 1472
private def b12 := f8 (-1813) (-1909) (-2869) (-2161) (-2257) (-2545) (-2641) (-2797)
private def b13 := f8 (-2564) 828 828 828 828 828 828 (-2564)
private def b14 := f8 0 0 0 0 0 0 0 0
private def b15 := f8 (-9415) (-9415) (-9415) (-9415) (-9415) (-9415) (-9415) (-9415)
private def b16 := f8 9415 9415 9415 9415 9415 9415 9415 9415
private def b17 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b10⟩,⟨55,0,29,b11⟩,⟨13,(-7),24,b12⟩,⟨6,0,0,b13⟩,⟨20,0,0,b14⟩,⟨34,0,0,b15⟩,⟨48,0,0,b16⟩,⟨62,0,0,b17⟩]
private def b18 := f8 (-6573) (-7109) (-8169) (-8261) (-8261) (-8169) (-7337) (-6573)
private def b19 := f8 8533 7773 7005 6621 6621 7005 7769 8309
private def b20 := f8 0 0 0 0 0 0 0 0
private def b21 := f8 (-984) 0 0 0 0 0 0 0
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 0 0 0 0 0 0 0 0
private def b24 := f8 0 0 0 0 0 0 0 0
private def b25 := f8 0 0 (-192) (-192) 0 0 0 0
private def sy3 : List ChainStep := [⟨20,(-7),0,b18⟩,⟨62,0,48,b19⟩,⟨6,0,0,b20⟩,⟨13,0,0,b21⟩,⟨27,0,0,b22⟩,⟨34,0,0,b23⟩,⟨48,0,0,b24⟩,⟨55,0,24,b25⟩]
private def b26 := f8 96 0 (-192) (-288) (-480) (-480) (-288) 96
private def b27 := f8 480 288 192 0 (-96) (-96) 96 480
private def b28 := f8 (-48) (-48) (-48) (-48) (-48) (-48) (-48) (-84)
private def b29 := f8 72 72 36 0 0 0 0 0
private def b30 := f8 36 36 0 (-36) (-36) (-36) (-36) (-36)
private def b31 := f8 0 0 (-36) (-1124) (-72) (-72) (-72) (-72)
private def sy4 : List ChainStep := [⟨17,5,0,b26⟩,⟨53,0,24,b27⟩,⟨8,0,0,b28⟩,⟨26,0,0,b29⟩,⟨44,0,0,b30⟩,⟨62,0,24,b31⟩]
private def b32 := f8 (-268) 11 291 570 467 188 0 (-280)
private def b33 := f8 (-838) (-1118) (-1306) (-1585) (-4527) (-1409) (-1129) (-850)
private def b34 := f8 1118 1118 1118 1118 1118 1118 1118 1118
private def b35 := f8 0 0 0 (-980) 0 0 0 0
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def sy5 : List ChainStep := [⟨26,0,0,b32⟩,⟨53,0,69,b33⟩,⟨8,5,0,b34⟩,⟨17,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,0,b37⟩]
private def b38 := f8 (-2) 17 37 (-2) 0 37 (-14) 22
private def b39 := f8 (-24) (-5) (-38) (-24) (-22) (-38) (-37) 0
private def b40 := f8 3 33 (-31) (-1) 0 (-31) 1 3
private def b41 := f8 2 (-62) (-32) (-30) (-188) (-32) (-290) 2
private def sy6 : List ChainStep := [⟨19,(-7),0,b38⟩,⟨39,0,0,b39⟩,⟨9,7,0,b40⟩,⟨49,0,16,b41⟩]
private def b42 := f8 (-24926) (-24926) (-25438) (-24926) (-24926) (-25082) (-25054) (-24926)
private def b43 := f8 24302 24430 24458 24302 24302 24458 24302 24302
private def b44 := f8 624 496 624 624 624 624 496 (-3280)
private def b45 := f8 0 0 0 0 (-128) 0 0 0
private def b46 := f8 0 0 (-256) 0 0 (-256) 0 0
private def sy7 : List ChainStep := [⟨21,0,0,b42⟩,⟨43,0,39,b43⟩,⟨10,0,0,b44⟩,⟨32,0,0,b45⟩,⟨54,0,40,b46⟩]
private def b47 := f8 (-192) (-192) (-192) 0 0 (-192) (-320) (-192)
private def b48 := f8 0 (-28) 0 (-212) (-192) 0 0 0
private def b49 := f8 192 192 192 192 192 192 0 0
private def b50 := f8 192 0 0 0 0 0 0 (-256)
private def sy8 : List ChainStep := [⟨25,0,0,b47⟩,⟨51,0,48,b48⟩,⟨12,0,0,b49⟩,⟨38,0,48,b50⟩]
private def b51 := f8 (-15543) (-15543) (-15543) (-15543) (-15543) (-15543) (-15735) (-15543)
private def b52 := f8 0 0 0 0 0 0 0 0
private def b53 := f8 0 0 0 0 0 0 0 0
private def sy9 : List ChainStep := [⟨16,0,0,b51⟩,⟨33,0,0,b52⟩,⟨50,0,64,b53⟩]
private def b54 := f8 (-192) (-192) (-192) (-192) (-192) (-192) (-192) (-192)
private def b55 := f8 (-320) 192 192 192 0 192 192 192
private def b56 := f8 0 0 0 0 0 (-128) (-128) 0
private def sy10 : List ChainStep := [⟨18,0,0,b54⟩,⟨37,0,0,b55⟩,⟨56,0,72,b56⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a7 (xIdx s) + b7 (yIdx s)
  | 6 => a13 (xIdx s) + a20 (xIdx s) + b13 (yIdx s) + b20 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a28 (xIdx s) + a34 (xIdx s) + b28 (yIdx s) + b34 (yIdx s)
  | 9 => a40 (xIdx s) + b40 (yIdx s)
  | 10 => a44 (xIdx s) + b44 (yIdx s)
  | 11 => m0 s + a6 (xIdx s) + b6 (yIdx s)
  | 12 => a49 (xIdx s) + b49 (yIdx s)
  | 13 => a12 (xIdx s) + a21 (xIdx s) + b12 (yIdx s) + b21 (yIdx s)
  | 14 => m1 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a51 (xIdx s) + b51 (yIdx s)
  | 17 => a8 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b8 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 18 => a54 (xIdx s) + b54 (yIdx s)
  | 19 => m3 s + a38 (xIdx s) + b38 (yIdx s)
  | 20 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 21 => a42 (xIdx s) + b42 (yIdx s)
  | 22 => m5 s
  | 24 => m7 s
  | 25 => a47 (xIdx s) + b47 (yIdx s)
  | 26 => m9 s + a29 (xIdx s) + a32 (xIdx s) + b29 (yIdx s) + b32 (yIdx s)
  | 27 => m11 s + a10 (xIdx s) + a22 (xIdx s) + b10 (yIdx s) + b22 (yIdx s)
  | 28 => m13 s
  | 30 => m15 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a45 (xIdx s) + b45 (yIdx s)
  | 33 => a52 (xIdx s) + b52 (yIdx s)
  | 34 => a15 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b23 (yIdx s)
  | 37 => a55 (xIdx s) + b55 (yIdx s)
  | 38 => a50 (xIdx s) + b50 (yIdx s)
  | 39 => m4 s + a4 (xIdx s) + a39 (xIdx s) + b4 (yIdx s) + b39 (yIdx s)
  | 43 => a43 (xIdx s) + b43 (yIdx s)
  | 44 => m2 s + a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 45 => m6 s
  | 48 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 49 => m8 s + a41 (xIdx s) + b41 (yIdx s)
  | 50 => a53 (xIdx s) + b53 (yIdx s)
  | 51 => a48 (xIdx s) + b48 (yIdx s)
  | 53 => m10 s + a9 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 54 => a46 (xIdx s) + b46 (yIdx s)
  | 55 => m12 s + a5 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 56 => a56 (xIdx s) + b56 (yIdx s)
  | 57 => m14 s
  | 61 => m16 s
  | 62 => a17 (xIdx s) + a19 (xIdx s) + a31 (xIdx s) + a37 (xIdx s) + b17 (yIdx s) + b19 (yIdx s) + b31 (yIdx s) + b37 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 2243432 := by decide +kernel
private lemma b2_12_ok : ∀ s : Fin 64, okS s = true → okP 11 s = true → m0 s - 16 * ((X s + 0) ^ 2 + (Y s + 0) ^ 2) ≤ -10994 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m1 s1 + m2 s2 - 32 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -5031 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m3 s1 + m4 s2 - 31 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -1115 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m5 s1 + m6 s2 - 88 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m7 s1 + m8 s2 - 80 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -11319 := by decide +kernel
private lemma b2_27_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 26 s1 = true → okP 53 s2 = true → m9 s1 + m10 s2 - 2 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 6 := by decide +kernel
private lemma b2_28_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 27 s1 = true → okP 55 s2 = true → m11 s1 + m12 s2 - 18 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 8 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m13 s1 + m14 s2 - 112 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m15 s1 + m16 s2 - 120 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 14272 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 1318 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -24 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ -21 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 41 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -40 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ -11047 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 192 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -2014 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ -24 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ -60 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 4 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 67 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -40 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -15607 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ -72 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq35 : q 35 = 62) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_35 : i ≠ 35 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_35 (q.injective (Fin.ext e |>.trans hq35.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 64, W i * R (q i)) ≤ 2243432 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 4 * W i * R (q i)) = 4 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) - 16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ -10994 := by
    have hb := b2_12_ok (q 11) (hokS 11 (by decide)) (hokP 11)
    have hsx : Sx q 12 = X (q 11) + 0 := by rw [Sx_12, hq23, hq35, hq47, hq59, Xf_57, Xf_62, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + 0 := by rw [Sy_12, hq23, hq35, hq47, hq59, Yf_57, Yf_62, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m1 (q 14) + m2 (q 44) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ -5031 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m3 (q 19) + m4 (q 39) - 31 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -1115 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m5 (q 22) + m6 (q 45) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m7 (q 24) + m8 (q 49) - 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ -11319 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m9 (q 26) + m10 (q 53) - 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ 6 := by
    have hb := b2_27_ok (q 26) (q 53) (fun e => (by decide : (26 : Fin 64) ≠ 53) (q.injective e)) (hokS 26 (by decide)) (hokS 53 (by decide)) (hokP 26) (hokP 53)
    have hsx : Sx q 27 = X (q 26) + X (q 53) + 0 := by rw [Sx_27]; try ring
    have hsy : Sy q 27 = Y (q 26) + Y (q 53) + 0 := by rw [Sy_27]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m11 (q 27) + m12 (q 55) - 18 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ 8 := by
    have hb := b2_28_ok (q 27) (q 55) (fun e => (by decide : (27 : Fin 64) ≠ 55) (q.injective e)) (hokS 27 (by decide)) (hokS 55 (by decide)) (hokP 27) (hokP 55)
    have hsx : Sx q 28 = X (q 27) + X (q 55) + 0 := by rw [Sx_28]; try ring
    have hsy : Sy q 28 = Y (q 27) + Y (q 55) + 0 := by rw [Sy_28]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m13 (q 28) + m14 (q 57) - 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m15 (q 30) + m16 (q 61) - 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) - (64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 14272 := by
    convert chainVal_zero_le_dpList xq sx0 14272 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, Xf_57, Xf_7]; ring
  have hcx_1 : (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) - (8 * Sx q 6 ^ 2) ≤ 1318 := by
    convert chainVal_zero_le_dpList xq sx1 1318 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq35, hq41, hq47, hq59, Xf_57, Xf_63, Xf_62, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) - (29 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, hq41, Xf_56]; ring
  have hcx_3 : (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) - (48 * Sx q 21 ^ 2 + 24 * Sx q 7 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList xq sx3 (-24) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_56]; ring
  have hcx_4 : (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) - (24 * Sx q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq35, Xf_62]; ring
  have hcx_5 : (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) - (69 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2) ≤ -21 := by
    convert chainVal_zero_le_dpList xq sx5 (-21) dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9, hq35, Xf_62]; ring
  have hcx_6 : (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) - (16 * Sx q 10 ^ 2) ≤ 41 := by
    convert chainVal_zero_le_dpList xq sx6 41 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) - (39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -40 := by
    convert chainVal_zero_le_dpList xq sx7 (-40) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) - (48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2) ≤ -11047 := by
    convert chainVal_zero_le_dpList xq sx8 (-11047) dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) - (64 * Sx q 17 ^ 2) ≤ 192 := by
    convert chainVal_zero_le_dpList xq sx9 192 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) - (72 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) - (64 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -2014 := by
    convert chainVal_zero_le_dpList yq sy0 (-2014) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, Yf_57, Yf_7]; ring
  have hcy_1 : (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) - (8 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq35, hq41, hq47, hq59, Yf_57, Yf_63, Yf_62, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) - (29 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy2 2 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, hq41, Yf_56]; ring
  have hcy_3 : (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList yq sy3 (-24) dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_56]; ring
  have hcy_4 : (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) - (24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2) ≤ -60 := by
    convert chainVal_zero_le_dpList yq sy4 (-60) dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_62]; ring
  have hcy_5 : (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) - (69 * Sy q 27 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, hq35, Yf_62]; ring
  have hcy_6 : (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) - (16 * Sy q 10 ^ 2) ≤ 67 := by
    convert chainVal_zero_le_dpList yq sy6 67 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) - (39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -40 := by
    convert chainVal_zero_le_dpList yq sy7 (-40) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) - (48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy8 0 dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) - (64 * Sy q 17 ^ 2) ≤ -15607 := by
    convert chainVal_zero_le_dpList yq sy9 (-15607) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) - (72 * Sy q 19 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList yq sy10 (-72) dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11)) + (m1 (q 14) + m2 (q 44)) + (m3 (q 19) + m4 (q 39)) + (m5 (q 22) + m6 (q 45)) + (m7 (q 24) + m8 (q 49)) + (m9 (q 26) + m10 (q 53)) + (m11 (q 27) + m12 (q 55)) + (m13 (q 28) + m14 (q 57)) + (m15 (q 30) + m16 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) + (a6 (xq 11) + a7 (xq 5) + a8 (xq 17) + a9 (xq 53)) + (a10 (xq 27) + a11 (xq 55) + a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48) + a17 (xq 62)) + (a18 (xq 20) + a19 (xq 62) + a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48) + a25 (xq 55)) + (a26 (xq 17) + a27 (xq 53) + a28 (xq 8) + a29 (xq 26) + a30 (xq 44) + a31 (xq 62)) + (a32 (xq 26) + a33 (xq 53) + a34 (xq 8) + a35 (xq 17) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 19) + a39 (xq 39) + a40 (xq 9) + a41 (xq 49)) + (a42 (xq 21) + a43 (xq 43) + a44 (xq 10) + a45 (xq 32) + a46 (xq 54)) + (a47 (xq 25) + a48 (xq 51) + a49 (xq 12) + a50 (xq 38)) + (a51 (xq 16) + a52 (xq 33) + a53 (xq 50)) + (a54 (xq 18) + a55 (xq 37) + a56 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) + (b6 (yq 11) + b7 (yq 5) + b8 (yq 17) + b9 (yq 53)) + (b10 (yq 27) + b11 (yq 55) + b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48) + b17 (yq 62)) + (b18 (yq 20) + b19 (yq 62) + b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48) + b25 (yq 55)) + (b26 (yq 17) + b27 (yq 53) + b28 (yq 8) + b29 (yq 26) + b30 (yq 44) + b31 (yq 62)) + (b32 (yq 26) + b33 (yq 53) + b34 (yq 8) + b35 (yq 17) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 19) + b39 (yq 39) + b40 (yq 9) + b41 (yq 49)) + (b42 (yq 21) + b43 (yq 43) + b44 (yq 10) + b45 (yq 32) + b46 (yq 54)) + (b47 (yq 25) + b48 (yq 51) + b49 (yq 12) + b50 (yq 38)) + (b51 (yq 16) + b52 (yq 33) + b53 (yq 50)) + (b54 (yq 18) + b55 (yq 37) + b56 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a7 (xq 5) + b7 (yq 5)) + (a13 (xq 6) + a20 (xq 6) + b13 (yq 6) + b20 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a28 (xq 8) + a34 (xq 8) + b28 (yq 8) + b34 (yq 8)) + (a40 (xq 9) + b40 (yq 9)) + (a44 (xq 10) + b44 (yq 10)) + (m0 (q 11) + a6 (xq 11) + b6 (yq 11)) + (a49 (xq 12) + b49 (yq 12)) + (a12 (xq 13) + a21 (xq 13) + b12 (yq 13) + b21 (yq 13)) + (m1 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a51 (xq 16) + b51 (yq 16)) + (a8 (xq 17) + a26 (xq 17) + a35 (xq 17) + b8 (yq 17) + b26 (yq 17) + b35 (yq 17)) + (a54 (xq 18) + b54 (yq 18)) + (m3 (q 19) + a38 (xq 19) + b38 (yq 19)) + (a14 (xq 20) + a18 (xq 20) + b14 (yq 20) + b18 (yq 20)) + (a42 (xq 21) + b42 (yq 21)) + (m5 (q 22)) + 0 + (m7 (q 24)) + (a47 (xq 25) + b47 (yq 25)) + (m9 (q 26) + a29 (xq 26) + a32 (xq 26) + b29 (yq 26) + b32 (yq 26)) + (m11 (q 27) + a10 (xq 27) + a22 (xq 27) + b10 (yq 27) + b22 (yq 27)) + (m13 (q 28)) + 0 + (m15 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a45 (xq 32) + b45 (yq 32)) + (a52 (xq 33) + b52 (yq 33)) + (a15 (xq 34) + a23 (xq 34) + b15 (yq 34) + b23 (yq 34)) + 0 + 0 + (a55 (xq 37) + b55 (yq 37)) + (a50 (xq 38) + b50 (yq 38)) + (m4 (q 39) + a4 (xq 39) + a39 (xq 39) + b4 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (a43 (xq 43) + b43 (yq 43)) + (m2 (q 44) + a30 (xq 44) + a36 (xq 44) + b30 (yq 44) + b36 (yq 44)) + (m6 (q 45)) + 0 + 0 + (a16 (xq 48) + a24 (xq 48) + b16 (yq 48) + b24 (yq 48)) + (m8 (q 49) + a41 (xq 49) + b41 (yq 49)) + (a53 (xq 50) + b53 (yq 50)) + (a48 (xq 51) + b48 (yq 51)) + 0 + (m10 (q 53) + a9 (xq 53) + a27 (xq 53) + a33 (xq 53) + b9 (yq 53) + b27 (yq 53) + b33 (yq 53)) + (a46 (xq 54) + b46 (yq 54)) + (m12 (q 55) + a5 (xq 55) + a11 (xq 55) + a25 (xq 55) + b5 (yq 55) + b11 (yq 55) + b25 (yq 55)) + (a56 (xq 56) + b56 (yq 56)) + (m14 (q 57)) + 0 + 0 + 0 + (m16 (q 61)) + (a17 (xq 62) + a19 (xq 62) + a31 (xq 62) + a37 (xq 62) + b17 (yq 62) + b19 (yq 62) + b31 (yq 62) + b37 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (16 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 31 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 80 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 2 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 18 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 112 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 120 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 64 * Sx q 32 ^ 2 + 32 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 6 ^ 2 + 29 * Sx q 28 ^ 2 + 24 * Sx q 14 ^ 2 + 48 * Sx q 21 ^ 2 + 24 * Sx q 7 ^ 2 + 24 * Sx q 18 ^ 2 + 69 * Sx q 27 ^ 2 + 24 * Sx q 9 ^ 2 + 16 * Sx q 10 ^ 2 + 39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 48 * Sx q 26 ^ 2 + 48 * Sx q 13 ^ 2 + 64 * Sx q 17 ^ 2 + 72 * Sx q 19 ^ 2 + 64 * Sy q 32 ^ 2 + 32 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 6 ^ 2 + 29 * Sy q 28 ^ 2 + 24 * Sy q 14 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 24 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2 + 69 * Sy q 27 ^ 2 + 16 * Sy q 10 ^ 2 + 39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 48 * Sy q 26 ^ 2 + 48 * Sy q 13 ^ 2 + 64 * Sy q 17 ^ 2 + 72 * Sy q 19 ^ 2) + 144 ≤ 4 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_27, h2d_28, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L6

namespace L7
private def U := f64 (f8 (-52478) (-47358) (-45758) (-38910) (-44798) 1 0 (-29306)) (f8 1 44269 0 175124 0 0 (-1061) 1) (f8 0 1 (-43070) 35948 0 (-9035) (-47742) 305472) (f8 (-28926) (-15920) 672 1 (-44030) 435904 (-44030) 31239) (f8 (-94626) (-77308) (-1) 1 (-52478) (-28990) 0 1) (f8 (-52478) 426496 (-52478) 0 (-9516) 0 (-52478) 454720) (f8 0 14999 (-26814) 9189 (-52478) 2 1 2) (f8 (-23974) (-27134) (-52478) 555072 (-52478) (-23806) 43554 38012)
private def V := f64 (f8 0 233837 176102 151398 151398 176102 233837 0) (f8 233663 151402 110590 92158 92158 110590 152550 234376) (f8 176102 110590 77054 62718 62718 77054 110590 176102) (f8 151398 92158 62718 54526 54526 62718 92158 151398) (f8 151398 92158 62718 54526 54526 62718 92158 151398) (f8 176383 110590 77054 62718 62718 77054 110590 176102) (f8 233586 152397 110590 92158 92158 110590 152084 234465) (f8 0 0 176102 151398 151398 176102 234453 0)
private def okI (i : Fin 64) : Bool := i.val != 23 && i.val != 29 && i.val != 41 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 57 && s.val != 63
private def okP (i s : Fin 64) : Bool := !(i.val == 35 && s.val == 15) && !(i.val == 35 && s.val == 48) && !(i.val == 35 && s.val == 62)
private def m0 := f64 (f8 0 3369 2937 2937 3369 4233 4665 0) (f8 2505 1641 1209 1209 1641 2505 1975 3023) (f8 1209 346 (-86) (-86) (-45768) (-33305) (-10062) 2159) (f8 346 (-518) (-950) (-64776) (-64693) (-46085) (-18747) 1577) (f8 (-86) (-950) (-46506) (-1382) (-65028) (-86) 713 1145) (f8 (-86) (-950) (-1382) (-46866) (-46783) (-86) 713 1145) (f8 346 (-2913) (-950) (-950) (-518) 0 713 (-3935)) (f8 0 0 (-86) (-432) (-432) 0 (-1014) 0)
private def m1 := f64 (f8 0 5183 (-6319) 3305 2873 2873 3305 0) (f8 4751 3455 2591 2009 1577 1577 2009 0) (f8 3023 2159 1296 (-90084) (-81098) 713 1145 800) (f8 1728 (-57737) (-97534) 0 (-114392) (-97448) 713 368) (f8 864 0 (-432) (-432) (-432) (-97891) 713 368) (f8 432 (-43251) (-864) (-864) (-432) 0 (-45129) 800) (f8 0 (-17263) (-864) (-864) (-432) 0 800 1664) (f8 0 0 (-1446) (-1792) (-1792) (-1360) 0 0)
private def m2 := f64 (f8 0 (-2052) (-2048) (-1536) (-1536) (-2048) (-1920) 0) (f8 (-2052) (-1540) (-1536) (-13721) (-1536) (-8345) (-2432) (-2944)) (f8 (-2048) (-1536) (-22425) (-31897) (-1024) (-22425) (-8345) (-2432)) (f8 (-1536) (-1024) (-31897) (-1024) (-47513) (-31897) (-13721) (-1536)) (f8 (-1536) (-1024) 0 512 (-47513) 512 (-1024) (-1536)) (f8 (-2432) (-1920) (-22425) (-31897) (-31897) (-22425) (-8345) (-2432)) (f8 (-2944) (-2432) (-8345) (-13721) (-1927) (-8345) (-2222) (-13180)) (f8 0 0 (-2432) (-1536) (-1415) (-2432) (-2734) 0)
private def m3 := f64 (f8 0 2734 1927 1415 1536 2048 2944 0) (f8 2734 2048 1536 1927 1536 2048 2432 2944) (f8 2048 (-19993) 0 (-59673) 0 512 (-20005) 2048) (f8 1536 0 (-59673) (-80665) (-80665) 0 (-30757) 1536) (f8 1536 512 0 (-80652) 0 512 1024 1536) (f8 2048 2048 1536 1024 1536 (-44812) 1536 2048) (f8 2944 2432 2048 (-30732) 2048 1536 (-3118) 2052) (f8 0 0 2048 1536 1536 2048 2052 0)
private def m4 := f64 (f8 0 1221 1661 997 665 665 997 0) (f8 2658 1661 (-19809) 0 (-332) (-19809) 0 665) (f8 1661 665 (-42233) (-55621) (-997) (-997) (-19373) 0) (f8 997 0 (-665) (-72466) (-1329) (-52933) (-997) (-332)) (f8 665 (-332) (-55621) (-1329) (-75154) (-55621) (-997) (-332)) (f8 665 (-332) (-42233) (-1329) (-1329) (-997) (-665) 0) (f8 997 0 (-17073) (-997) (-997) (-665) 0 332) (f8 0 0 0 (-3020) (-3020) 0 332 0)
private def m5 := f64 (f8 0 2326 1329 665 332 332 665 0) (f8 498 1329 332 (-332) (-39195) (-37723) (-332) 0) (f8 1329 332 (-332) (-997) (-73805) (-1329) (-37625) (-665)) (f8 665 (-48611) (-80593) (-1329) (-1661) (-85726) (-1329) (-997)) (f8 332 (-48615) (-1329) (-108211) (-1661) (-85730) (-1329) (-997)) (f8 332 (-665) (-1329) (-1661) (-1661) (-1329) (-997) (-665)) (f8 665 (-332) (-997) (-1329) (-39105) (-997) (-14979) 0) (f8 0 0 (-665) (-997) (-997) (-665) 0 0)
private def m6 := f64 (f8 0 1408 (-28135) (-17255) (-17255) (-28135) (-58223) 0) (f8 (-58049) (-17260) 1408 896 896 (-4096) (-18407) (-58762)) (f8 2816 1408 2816 2304 2304 2816 (-4096) (-2304)) (f8 2304 896 2304 6528 (-3328) 2304 512 (-17255)) (f8 2304 896 2304 6528 (-3328) 2304 896 (-17255)) (f8 (-28417) 1408 2816 2304 2304 2816 (-4096) 0) (f8 (-57972) (-2816) (-4096) 512 512 1408 2816 (-58851)) (f8 0 0 (-28135) 1408 (-17255) (-28135) (-58838) 0)
private def m7 := f64 (f8 0 (-34430) (-46182) (-39398) (-39398) (-33022) (-28798) 0) (f8 (-67903) (-35838) (-34430) (-33918) (-33918) (-34430) (-40550) (-31614)) (f8 (-33022) (-34430) (-35838) (-36734) (-40318) (-36734) (-34430) (-46182)) (f8 (-32510) (-33918) (-40318) (-38142) (-50046) (-40318) (-33918) (-39398)) (f8 (-32126) (-33918) (-40318) (-50046) (-50046) (-40318) (-33918) (-35326)) (f8 (-30718) (-34430) (-36734) (-40318) (-38142) (-36734) (-34430) (-46182)) (f8 (-67826) (-40397) (-34430) (-33918) (-33918) (-34430) (-33022) (-68705)) (f8 0 0 (-46182) (-39398) (-32510) (-33022) (-68693) 0)
private def m8 := f64 (f8 0 (-24943) (-6119) (-871) 409 (-6119) (-24943) 0) (f8 (-24769) (-876) 1024 409 0 1024 (-2023) (-25482)) (f8 (-256) 1024 (-4352) (-9472) (-9472) (-4352) 1024 (-6119)) (f8 (-871) 1024 (-9472) (-20736) (-20736) (-9472) 742 (-538)) (f8 1024 2304 (-9472) (-20736) 8704 4249 409 (-871)) (f8 (-256) 1024 4864 6144 4864 2304 1024 (-6119)) (f8 (-24692) (-1871) 1024 0 1024 1024 (-256) (-25571)) (f8 0 0 (-6119) (-871) (-256) (-256) (-25558) 0)
private def m9 := f64 (f8 0 (-2563) 256 256 (-1024) 256 (-3975) 0) (f8 (-4058) 256 (-13849) (-3584) (-4864) (-13849) (-2304) 1536) (f8 256 (-12180) (-33561) (-7424) (-6144) (-4864) (-13593) 256) (f8 871 (-20091) (-45567) (-8704) (-63359) (-3584) (-2304) (-1664)) (f8 538 (-2304) (-43647) (-7424) (-61439) (-43647) (-19583) 256) (f8 256 (-11899) (-33279) (-45823) (-2304) 256 (-13311) 256) (f8 1536 256 (-1024) 0 (-409) (-1024) (-843) (-4146)) (f8 0 0 256 (-1920) 871 256 (-4591) 0)
private def m10 := f64 (f8 0 633 487 341 292 146 0 0) (f8 633 682 536 390 244 97 (-49) (-97)) (f8 487 536 487 438 292 146 0 (-49)) (f8 341 390 438 390 341 292 146 97) (f8 195 244 390 438 390 438 390 341) (f8 49 97 146 292 438 487 536 487) (f8 0 (-49) 0 146 390 536 682 633) (f8 0 0 (-49) 97 341 487 633 0)
private def m11 := f64 (f8 0 (-731) (-682) (-536) (-390) (-244) 0 0) (f8 (-731) (-779) (-731) (-585) (-438) (-292) (-244) (-97)) (f8 (-682) (-731) (-682) (-76781) (-487) (-59669) (-390) (-244)) (f8 (-536) (-585) (-536) (-487) (-92347) (-487) (-438) (-390)) (f8 (-390) (-438) (-487) (-438) (-487) (-536) (-585) (-536)) (f8 (-244) (-292) (-341) (-76929) (-76127) (-682) (-731) (-682)) (f8 0 (-146) (-292) (-438) (-585) (-731) (-779) (-731)) (f8 0 0 (-341) (-390) (-536) (-682) (-731) 0)
private def m12 := f64 (f8 0 0 (-20711) 2663 2663 1792 (-47727) 0) (f8 (-47553) (-11372) 0 1792 1792 0 (-12519) 0) (f8 (-1792) 0 1792 3584 3584 1536 0 (-20711)) (f8 0 1792 512 5376 3584 512 1792 0) (f8 1792 1792 512 7168 (-6656) 512 1792 0) (f8 1792 0 1792 512 3584 1536 768 (-1024)) (f8 (-921) (-12367) (-921) 1792 1792 0 (-1792) 0) (f8 0 0 (-20711) 2663 0 (-1792) (-48342) 0)
private def m13 := f64 (f8 0 3584 1792 (-2663) (-2663) (-7911) 4505 0) (f8 (-26561) (-2668) 0 (-1792) (-1792) 0 (-3815) (-27274)) (f8 1024 (-768) (-6144) (-3584) (-11264) (-6144) 0 (-7911)) (f8 0 (-1792) (-11264) (-22528) (-22528) (-5376) (-1792) (-1792)) (f8 (-2663) (-1792) (-11264) (-3584) (-5376) (-11264) (-1792) 0) (f8 1792 0 (-6144) (-11264) (-3584) (-6144) 0 1792) (f8 (-26484) (-3663) 0 (-1792) (-1792) 0 1792 (-27363)) (f8 0 0 (-7911) (-2663) (-2663) (-7911) (-27350) 0)
private def m14 := f64 (f8 0 (-42991) (-16999) (-8167) 2791 (-16999) (-42991) 0) (f8 (-42817) 3456 1536 3456 3456 1536 (-9319) 5711) (f8 (-16999) 1920 3456 1152 1152 2688 896 (-16999)) (f8 1920 3456 5376 11136 (-6528) 1152 3456 (-8167)) (f8 2791 3456 1152 (-6528) (-6528) 5376 3456 (-8167)) (f8 (-17281) 896 2688 5376 3456 2688 896 (-16999)) (f8 (-42740) (-1024) 896 3456 3456 896 2796 (-43619)) (f8 0 0 (-16999) 2791 (-8167) 2796 (-43606) 0)
private def m15 := f64 (f8 0 (-876) (-7527) (-2791) (-2791) (-7527) (-25327) 0) (f8 (-876) (-2796) (-1536) (-3456) (-3456) (-1536) (-3943) 2944) (f8 (-7527) (-1536) (-8320) (-3456) (-13952) (-8320) (-1536) (-871)) (f8 (-1536) (-3456) (-13952) (-3456) (-25728) (-7296) (-3456) (-2791)) (f8 (-2791) (-3456) (-13952) (-25728) (-11136) (-9216) (-3456) (-2791)) (f8 (-3791) (-1920) (-2688) (-13952) (-13952) (-7296) (-1920) 0) (f8 (-25076) (-3791) (-1536) (-3456) (-3456) (-1536) (-3456) (-1536)) (f8 0 0 (-7527) (-2791) (-2791) 384 (-25942) 0)
private def a0 := f8 141 0 141 0 (-141) 141 0 141
private def a1 := f8 (-10209) (-10350) (-10209) (-10350) (-10068) (-10209) (-10350) (-10209)
private def a2 := f8 11527 10362 11233 10068 10938 9658 8494 7986
private def a3 := f8 2159 2163 2167 2423 2423 2325 2242 2159
private def a4 := f8 (-162) 94 (-9) (-4) 0 4 260 265
private def a5 := f8 (-341) (-337) (-593) (-435) (-431) (-175) (-171) (-166)
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,256,a1⟩,⟨15,(-7),128,a2⟩,⟨7,7,0,a3⟩,⟨39,0,0,a4⟩,⟨55,0,64,a5⟩]
private def a6 := f8 (-159020) (-158543) (-158306) (-158070) (-157735) (-157292) (-156815) (-156258)
private def a7 := f8 155530 155687 148565 156258 156701 157178 157735 157972
private def a8 := f8 (-2859) (-2417) (-2020) (-1623) (-1226) (-829) (-433) 10
private def a9 := f8 (-2887) (-3924) (-2048) (-2368) (-1953) (-812) (-397) 0
private def a10 := f8 3750 4147 656 4743 5383 1358 6195 6638
private def sx1 : List ChainStep := [⟨11,(-7),0,a6⟩,⟨35,0,10,a7⟩,⟨5,14,0,a8⟩,⟨17,0,0,a9⟩,⟨53,0,32,a10⟩]
private def a11 := f8 5605 5342 4736 4473 0 5515 5252 4989
private def a12 := f8 (-8345) (-8608) (-17150) (-26140) (-7829) (-8435) (-8698) (-9135)
private def a13 := f8 1436 1820 2204 3356 3740 4124 4508 5660
private def a14 := f8 (-39170) (-39170) (-39170) (-39170) (-39170) (-39170) (-39170) (-39170)
private def a15 := f8 0 0 0 0 0 0 0 0
private def a16 := f8 41090 41090 41090 41090 41090 41090 41090 41090
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a11⟩,⟨55,0,161,a12⟩,⟨13,7,96,a13⟩,⟨6,0,0,a14⟩,⟨20,0,0,a15⟩,⟨34,0,0,a16⟩,⟨48,0,0,a17⟩,⟨62,0,0,a18⟩]
private def a19 := f8 4190 1536 0 (-802) (-802) 734 3806 4190
private def a20 := f8 802 0 (-2654) (-4190) (-4190) (-2654) 418 1056
private def a21 := f8 192 192 192 192 192 192 192 (-13735)
private def a22 := f8 (-14894) (-14894) (-14894) (-14894) (-14894) (-14894) (-14894) (-14894)
private def a23 := f8 14894 14894 14894 14894 14894 14894 14894 14894
private def a24 := f8 0 0 0 0 0 0 0 0
private def a25 := f8 0 0 0 0 0 0 0 0
private def a26 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,7,0,a19⟩,⟨62,0,192,a20⟩,⟨6,0,0,a21⟩,⟨13,0,0,a22⟩,⟨27,0,0,a23⟩,⟨34,0,0,a24⟩,⟨48,0,0,a25⟩,⟨55,0,96,a26⟩]
private def a27 := f8 2767 1218 166 (-602) (-1231) (-1231) (-463) 0
private def a28 := f8 7073 5524 4473 3705 3705 4427 5195 0
private def a29 := f8 (-20105) (-20897) (-22446) (-23334) (-24102) (-24102) (-23334) (-22612)
private def a30 := f8 (-26727) (-26727) (-26727) (-27239) (-26740) (-26727) (-26727) (-26740)
private def a31 := f8 0 0 0 (-13) (-13) (-13) 0 (-13)
private def a32 := f8 42951 42951 42951 42951 42938 42938 42938 42951
private def a33 := f8 94 81 81 81 81 81 81 81
private def sx4 : List ChainStep := [⟨17,0,0,a27⟩,⟨35,0,0,a28⟩,⟨53,0,96,a29⟩,⟨8,0,0,a30⟩,⟨26,0,0,a31⟩,⟨44,0,0,a32⟩,⟨62,0,80,a33⟩]
private def a34 := f8 (-4595) (-3310) (-2207) (-1103) 0 (-2471) (-3574) (-4678)
private def a35 := f8 3574 2471 0 (-11151) 0 1103 2207 3310
private def a36 := f8 1103 1103 1103 1103 604 1103 1103 983
private def a37 := f8 0 0 0 (-121) (-121) (-121) (-2699) (-121)
private def a38 := f8 (-121) (-241) (-241) (-241) (-241) (-241) (-241) (-362)
private def a39 := f8 121 121 0 0 0 0 0 0
private def a40 := f8 241 121 121 121 121 121 0 0
private def sx5 : List ChainStep := [⟨26,0,0,a34⟩,⟨53,0,275,a35⟩,⟨8,0,0,a36⟩,⟨17,0,0,a37⟩,⟨35,0,0,a38⟩,⟨44,0,0,a39⟩,⟨62,0,15,a40⟩]
private def a41 := f8 (-4841) (-4873) (-6256) (-9892) (-7204) (-6256) (-7608) (-4177)
private def a42 := f8 8327 6508 5124 4177 4177 0 6252 7204
private def a43 := f8 86 86 (-170) 86 86 (-170) (-170) 86
private def a44 := f8 0 (-256) (-256) (-538) (-2458) (-538) (-1251) 0
private def sx6 : List ChainStep := [⟨19,(-7),0,a41⟩,⟨39,0,86,a42⟩,⟨9,7,0,a43⟩,⟨49,0,64,a44⟩]
private def a45 := f8 (-1280) (-644) (-2329) 0 0 (-640) (-640) (-1280)
private def a46 := f8 640 0 0 (-640) (-640) 0 4 640
private def a47 := f8 (-62118) (-46142) (-46142) (-46142) (-46142) (-46142) (-46142) (-46142)
private def a48 := f8 68900 68900 68900 68900 68900 68900 68900 68900
private def a49 := f8 (-21958) (-21958) (-21958) (-21958) (-21958) (-21958) (-21958) (-21958)
private def sx7 : List ChainStep := [⟨21,0,0,a45⟩,⟨43,0,160,a46⟩,⟨10,0,0,a47⟩,⟨32,0,0,a48⟩,⟨54,0,160,a49⟩]
private def a50 := f8 (-768) 0 (-768) 0 0 (-768) (-995) (-768)
private def a51 := f8 0 0 0 (-768) (-896) 0 (-1586) 0
private def a52 := f8 2304 2304 2304 2304 2304 2304 2304 0
private def a53 := f8 (-2151) (-1536) (-1536) (-2816) (-2816) (-1536) (-1536) (-2151)
private def sx8 : List ChainStep := [⟨25,0,0,a50⟩,⟨51,0,192,a51⟩,⟨12,0,0,a52⟩,⟨38,0,192,a53⟩]
private def a54 := f8 256 256 256 256 256 256 (-512) (-16743)
private def a55 := f8 0 0 0 0 0 0 0 0
private def a56 := f8 (-103) 0 0 0 0 0 0 0
private def sx9 : List ChainStep := [⟨16,0,0,a54⟩,⟨33,0,0,a55⟩,⟨50,0,256,a56⟩]
private def a57 := f8 (-13927) 0 0 0 0 0 0 (-13927)
private def a58 := f8 0 0 0 0 0 0 0 0
private def a59 := f8 288 284 288 288 288 288 288 288
private def sx10 : List ChainStep := [⟨18,0,0,a57⟩,⟨37,0,0,a58⟩,⟨56,0,288,a59⟩]
private def b0 := f8 391 0 391 0 0 391 0 391
private def b1 := f8 3968 3577 3968 3968 0 3968 3577 3968
private def b2 := f8 (-7866) (-7291) (-5911) (-5783) (-4359) (-2980) (-2003) (-1026)
private def b3 := f8 3486 3742 3618 3750 3750 3594 3589 3585
private def b4 := f8 (-171) (-327) (-5389) (-1403) (-319) (-256) 0 (-4)
private def b5 := f8 165 9 (-8177) (-16733) 0 (-8124) 76 332
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,246,b1⟩,⟨15,7,128,b2⟩,⟨7,(-5),0,b3⟩,⟨39,0,0,b4⟩,⟨55,0,64,b5⟩]
private def b6 := f8 752 208 0 (-83) (-166) (-86) (-3105) (-198)
private def b7 := f8 1033 489 281 198 169 86 166 83
private def b8 := f8 (-21498) (-21767) (-22010) (-22138) (-22138) (-22222) (-22606) (-22734)
private def b9 := f8 20952 20568 20440 20312 17791 20100 19844 19716
private def b10 := f8 0 (-128) (-5881) (-640) (-851) (-979) (-851) (-1235)
private def sy1 : List ChainStep := [⟨11,(-5),0,b6⟩,⟨35,0,10,b7⟩,⟨5,0,0,b8⟩,⟨17,0,0,b9⟩,⟨53,0,32,b10⟩]
private def b11 := f8 (-84170) (-84706) (-84982) (-85518) (-84996) (-84475) (-84773) (-85049)
private def b12 := f8 85324 85049 84513 84237 67504 84460 84982 84446
private def b13 := f8 3158 2774 2390 1260 1260 (-1172) (-276) (-660)
private def b14 := f8 384 384 384 384 384 384 384 384
private def b15 := f8 0 0 0 0 0 0 0 0
private def b16 := f8 0 0 0 0 0 0 0 0
private def b17 := f8 0 0 0 0 0 0 0 0
private def b18 := f8 96 96 96 96 96 96 96 96
private def sy2 : List ChainStep := [⟨27,0,0,b11⟩,⟨55,0,45,b12⟩,⟨13,(-7),96,b13⟩,⟨6,0,0,b14⟩,⟨20,0,0,b15⟩,⟨34,0,0,b16⟩,⟨48,0,0,b17⟩,⟨62,0,96,b18⟩]
private def b19 := f8 6204 5082 1596 1212 1212 1596 3132 6204
private def b20 := f8 4194 3072 (-121) (-1536) (-1536) 0 3072 3456
private def b21 := f8 (-18404) (-4476) (-4476) (-4476) (-4476) (-4476) (-4476) (-4476)
private def b22 := f8 0 0 0 0 0 0 0 0
private def b23 := f8 102757 102757 102757 102757 102757 102757 102757 102757
private def b24 := f8 (-59687) (-59687) (-59687) (-59687) (-59687) (-59687) (-59687) (-59687)
private def b25 := f8 (-43070) (-43070) (-43070) (-43070) (-43070) (-43070) (-43070) (-43070)
private def b26 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,(-7),0,b19⟩,⟨62,0,192,b20⟩,⟨6,0,0,b21⟩,⟨13,0,0,b22⟩,⟨27,0,0,b23⟩,⟨34,0,0,b24⟩,⟨48,0,0,b25⟩,⟨55,0,0,b26⟩]
private def b27 := f8 1574 0 325 (-116) (-226) 665 473 3091
private def b28 := f8 (-80737) (-82312) (-81987) (-82428) (-82538) (-81878) (-80111) (-79221)
private def b29 := f8 79446 79004 78523 77755 77645 78536 79427 80963
private def b30 := f8 (-13) 0 0 0 0 0 0 0
private def b31 := f8 (-38) (-38) (-38) (-38) (-38) (-38) (-26) (-26)
private def b32 := f8 0 0 0 0 0 0 13 13
private def b33 := f8 (-11) 2 2 2 2 2 2 14
private def sy4 : List ChainStep := [⟨17,0,0,b27⟩,⟨35,0,0,b28⟩,⟨53,0,96,b29⟩,⟨8,0,0,b30⟩,⟨26,0,0,b31⟩,⟨44,0,0,b32⟩,⟨62,0,1,b33⟩]
private def b34 := f8 (-3829) (-2207) (-1103) 0 (-481) (-1533) (-2636) (-3740)
private def b35 := f8 2636 1533 430 (-623) (-1103) 0 1103 2207
private def b36 := f8 (-6661) (-4455) (-4455) (-4967) (-4455) (-4455) (-4455) (-4455)
private def b37 := f8 5558 5137 5558 5558 5558 5558 5558 5558
private def b38 := f8 0 0 0 0 (-8847) 0 0 0
private def b39 := f8 0 0 0 0 0 0 0 0
private def b40 := f8 94 94 94 94 94 94 94 94
private def sy5 : List ChainStep := [⟨26,0,0,b34⟩,⟨53,0,275,b35⟩,⟨8,0,0,b36⟩,⟨17,0,0,b37⟩,⟨35,0,0,b38⟩,⟨44,0,0,b39⟩,⟨62,0,94,b40⟩]
private def b41 := f8 2294 (-948) 0 (-948) (-948) 0 948 2079
private def b42 := f8 62512 59104 60051 59104 47250 60051 61183 62131
private def b43 := f8 (-61353) (-61357) (-61609) (-61353) (-61353) (-61609) (-61353) (-61348)
private def b44 := f8 1924 0 1668 1924 1028 1668 1412 2206
private def sy6 : List ChainStep := [⟨19,(-7),0,b41⟩,⟨39,0,86,b42⟩,⟨9,7,0,b43⟩,⟨49,0,64,b44⟩]
private def b45 := f8 (-9562) (-8922) (-8922) (-8282) (-8282) (-8922) (-8922) (-9562)
private def b46 := f8 7642 6998 7002 6362 6362 7002 7002 7642
private def b47 := f8 0 1920 1920 1920 1920 1920 1920 1920
private def b48 := f8 0 0 0 0 0 0 0 0
private def b49 := f8 160 156 160 160 160 (-505) (-505) 160
private def sy7 : List ChainStep := [⟨21,0,0,b45⟩,⟨43,0,160,b46⟩,⟨10,0,0,b47⟩,⟨32,0,0,b48⟩,⟨54,0,160,b49⟩]
private def b50 := f8 (-1077) (-1082) (-2283) (-309) (-309) (-2283) (-768) (-1077)
private def b51 := f8 309 0 309 (-587) (-459) 309 314 309
private def b52 := f8 (-64102) (-47870) (-47102) (-47102) (-47102) (-47102) (-47102) (-64102)
private def b53 := f8 (-25278) (-25278) (-25278) (-26046) (-26046) (-25278) (-25278) (-25382)
private def sy8 : List ChainStep := [⟨25,0,0,b50⟩,⟨51,0,192,b51⟩,⟨12,0,0,b52⟩,⟨38,0,192,b53⟩]
private def b54 := f8 (-45054) (-45054) (-45054) (-45054) (-45054) (-45054) (-45822) (-62054)
private def b55 := f8 45054 45054 45054 45054 45054 45054 45054 41111
private def b56 := f8 0 0 0 (-1280) 0 0 0 (-1383)
private def sy9 : List ChainStep := [⟨16,0,0,b54⟩,⟨33,0,0,b55⟩,⟨50,0,256,b56⟩]
private def b57 := f8 (-13927) 0 0 0 0 0 0 (-13927)
private def b58 := f8 (-2407) 0 0 (-768) 0 0 0 (-2407)
private def b59 := f8 288 288 288 288 288 288 288 288
private def sy10 : List ChainStep := [⟨18,0,0,b57⟩,⟨37,0,0,b58⟩,⟨56,0,288,b59⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a8 (xIdx s) + b8 (yIdx s)
  | 6 => a14 (xIdx s) + a21 (xIdx s) + b14 (yIdx s) + b21 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a30 (xIdx s) + a36 (xIdx s) + b30 (yIdx s) + b36 (yIdx s)
  | 9 => a43 (xIdx s) + b43 (yIdx s)
  | 10 => a47 (xIdx s) + b47 (yIdx s)
  | 11 => m0 s + a6 (xIdx s) + b6 (yIdx s)
  | 12 => a52 (xIdx s) + b52 (yIdx s)
  | 13 => a13 (xIdx s) + a22 (xIdx s) + b13 (yIdx s) + b22 (yIdx s)
  | 14 => m2 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a54 (xIdx s) + b54 (yIdx s)
  | 17 => a9 (xIdx s) + a27 (xIdx s) + a37 (xIdx s) + b9 (yIdx s) + b27 (yIdx s) + b37 (yIdx s)
  | 18 => a57 (xIdx s) + b57 (yIdx s)
  | 19 => m4 s + a41 (xIdx s) + b41 (yIdx s)
  | 20 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 21 => a45 (xIdx s) + b45 (yIdx s)
  | 22 => m6 s
  | 24 => m8 s
  | 25 => a50 (xIdx s) + b50 (yIdx s)
  | 26 => m10 s + a31 (xIdx s) + a34 (xIdx s) + b31 (yIdx s) + b34 (yIdx s)
  | 27 => a11 (xIdx s) + a23 (xIdx s) + b11 (yIdx s) + b23 (yIdx s)
  | 28 => m12 s
  | 30 => m14 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a48 (xIdx s) + b48 (yIdx s)
  | 33 => a55 (xIdx s) + b55 (yIdx s)
  | 34 => a16 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 35 => m1 s + a7 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b7 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => a58 (xIdx s) + b58 (yIdx s)
  | 38 => a53 (xIdx s) + b53 (yIdx s)
  | 39 => m5 s + a4 (xIdx s) + a42 (xIdx s) + b4 (yIdx s) + b42 (yIdx s)
  | 43 => a46 (xIdx s) + b46 (yIdx s)
  | 44 => m3 s + a32 (xIdx s) + a39 (xIdx s) + b32 (yIdx s) + b39 (yIdx s)
  | 45 => m7 s
  | 48 => a17 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b25 (yIdx s)
  | 49 => m9 s + a44 (xIdx s) + b44 (yIdx s)
  | 50 => a56 (xIdx s) + b56 (yIdx s)
  | 51 => a51 (xIdx s) + b51 (yIdx s)
  | 53 => m11 s + a10 (xIdx s) + a29 (xIdx s) + a35 (xIdx s) + b10 (yIdx s) + b29 (yIdx s) + b35 (yIdx s)
  | 54 => a49 (xIdx s) + b49 (yIdx s)
  | 55 => a5 (xIdx s) + a12 (xIdx s) + a26 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b26 (yIdx s)
  | 56 => a59 (xIdx s) + b59 (yIdx s)
  | 57 => m13 s
  | 61 => m15 s
  | 62 => a18 (xIdx s) + a20 (xIdx s) + a33 (xIdx s) + a40 (xIdx s) + b18 (yIdx s) + b20 (yIdx s) + b33 (yIdx s) + b40 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 8915724 := by decide +kernel
private lemma b2_12_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 11 s1 = true → okP 35 s2 = true → m0 s1 + m1 s2 - 53 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-5)) ^ 2) ≤ 279 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m2 s1 + m3 s2 - 128 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 19 s1 = true → okP 39 s2 = true → m4 s1 + m5 s2 - 41 * ((X s1 + X s2 + (-7)) ^ 2 + (Y s1 + Y s2 + (-7)) ^ 2) ≤ -1360 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m6 s1 + m7 s2 - 352 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -33022 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m8 s1 + m9 s2 - 320 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_27_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 26 s1 = true → okP 53 s2 = true → m10 s1 + m11 s2 - 12 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -90 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m12 s1 + m13 s2 - 448 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m14 s1 + m15 s2 - 480 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ -96 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ -11 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 22 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ 316 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -2047 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 17 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 7 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 1679 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -73148 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ -256 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq23 : q 23 = 57) (hq29 : q 29 = 63) (hq41 : q 41 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) (hne_35_15 : q 35 ≠ 15) (hne_35_48 : q 35 ≠ 48) (hne_35_62 : q 35 ≠ 62) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_23 : i ≠ 23 := fun e => by subst e; simp at hi
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_41 : i ≠ 41 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_41 (q.injective (Fin.ext e |>.trans hq41.symm))), (fun e => hi_23 (q.injective (Fin.ext e |>.trans hq23.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro i; unfold okP
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, and_assoc]
    exact ⟨(if h : i = 35 then Or.inr (fun e => hne_35_15 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 35 then Or.inr (fun e => hne_35_48 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e))), (if h : i = 35 then Or.inr (fun e => hne_35_62 (h ▸ Fin.ext e)) else Or.inl (fun e => h (Fin.ext e)))⟩
  have hlink : ∀ i : Fin 64, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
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
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 64, W i * R (q i)) ≤ 8915724 + ∑ i : Fin 64, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 64))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 64, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) + ∑ i : Fin 64, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp q V]
    have h3 : (∑ i : Fin 64, 16 * W i * R (q i)) = 16 * ∑ i : Fin 64, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_UV]
  have h2d_12 : m0 (q 11) + m1 (q 35) - 53 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 279 := by
    have hb := b2_12_ok (q 11) (q 35) (fun e => (by decide : (11 : Fin 64) ≠ 35) (q.injective e)) (hokS 11 (by decide)) (hokS 35 (by decide)) (hokP 11) (hokP 35)
    have hsx : Sx q 12 = X (q 11) + X (q 35) + (-7) := by rw [Sx_12, hq23, hq47, hq59, Xf_57, Xf_7, Xf_0]; try ring
    have hsy : Sy q 12 = Y (q 11) + Y (q 35) + (-5) := by rw [Sy_12, hq23, hq47, hq59, Yf_57, Yf_7, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_15 : m2 (q 14) + m3 (q 44) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (q 44) (fun e => (by decide : (14 : Fin 64) ≠ 44) (q.injective e)) (hokS 14 (by decide)) (hokS 44 (by decide)) (hokP 14) (hokP 44)
    have hsx : Sx q 15 = X (q 14) + X (q 44) + 0 := by rw [Sx_15, hq29, hq59, Xf_63, Xf_0]; try ring
    have hsy : Sy q 15 = Y (q 14) + Y (q 44) + 0 := by rw [Sy_15, hq29, hq59, Yf_63, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_20 : m4 (q 19) + m5 (q 39) - 41 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ -1360 := by
    have hb := b2_20_ok (q 19) (q 39) (fun e => (by decide : (19 : Fin 64) ≠ 39) (q.injective e)) (hokS 19 (by decide)) (hokS 39 (by decide)) (hokP 19) (hokP 39)
    have hsx : Sx q 20 = X (q 19) + X (q 39) + (-7) := by rw [Sx_20, hq59, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + Y (q 39) + (-7) := by rw [Sy_20, hq59, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m6 (q 22) + m7 (q 45) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -33022 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m8 (q 24) + m9 (q 49) - 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m10 (q 26) + m11 (q 53) - 12 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ -90 := by
    have hb := b2_27_ok (q 26) (q 53) (fun e => (by decide : (26 : Fin 64) ≠ 53) (q.injective e)) (hokS 26 (by decide)) (hokS 53 (by decide)) (hokP 26) (hokP 53)
    have hsx : Sx q 27 = X (q 26) + X (q 53) + 0 := by rw [Sx_27]; try ring
    have hsy : Sy q 27 = Y (q 26) + Y (q 53) + 0 := by rw [Sy_27]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m12 (q 28) + m13 (q 57) - 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m14 (q 30) + m15 (q 61) - 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) - (256 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx0 1 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq23, hq47, Xf_57, Xf_7]; ring
  have hcx_1 : (a6 (xq 11) + a7 (xq 35) + a8 (xq 5) + a9 (xq 17) + a10 (xq 53)) - (10 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq41, hq47, hq59, Xf_57, Xf_63, Xf_56, Xf_7, Xf_0]; ring
  have hcx_2 : (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) - (161 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx2 3 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, hq41, Xf_56]; ring
  have hcx_3 : (a19 (xq 20) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48) + a26 (xq 55)) - (192 * Sx q 21 ^ 2 + 96 * Sx q 7 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList xq sx3 (-96) dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_56]; ring
  have hcx_4 : (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) - (96 * Sx q 18 ^ 2 + 80 * Sx q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_5 : (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) - (275 * Sx q 27 ^ 2 + 15 * Sx q 9 ^ 2) ≤ -11 := by
    convert chainVal_zero_le_dpList xq sx5 (-11) dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) - (86 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ 22 := by
    convert chainVal_zero_le_dpList xq sx6 22 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) - (192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) - (256 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) - (288 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) - (246 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 316 := by
    convert chainVal_zero_le_dpList yq sy0 316 dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq23, hq47, Yf_57, Yf_7]; ring
  have hcy_1 : (b6 (yq 11) + b7 (yq 35) + b8 (yq 5) + b9 (yq 17) + b10 (yq 53)) - (10 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2) ≤ -2047 := by
    convert chainVal_zero_le_dpList yq sy1 (-2047) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq41, hq47, hq59, Yf_57, Yf_63, Yf_56, Yf_7, Yf_0]; ring
  have hcy_2 : (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) - (45 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList yq sy2 17 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7, hq41, Yf_56]; ring
  have hcy_3 : (b19 (yq 20) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48) + b26 (yq 55)) - (192 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, hq41, Yf_56]; ring
  have hcy_4 : (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) - (96 * Sy q 18 ^ 2 + 1 * Sy q 9 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy4 7 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_5 : (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) - (275 * Sy q 27 ^ 2 + 94 * Sy q 9 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy5 3 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) - (86 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ 1679 := by
    convert chainVal_zero_le_dpList yq sy6 1679 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) - (160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) - (192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2) ≤ -73148 := by
    convert chainVal_zero_le_dpList yq sy8 (-73148) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) - (256 * Sy q 17 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList yq sy9 (-256) dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) - (288 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 32 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_57, Xf_7, Yf_57, Yf_7]; decide +kernel
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 14) + m3 (q 44)) + (m4 (q 19) + m5 (q 39)) + (m6 (q 22) + m7 (q 45)) + (m8 (q 24) + m9 (q 49)) + (m10 (q 26) + m11 (q 53)) + (m12 (q 28) + m13 (q 57)) + (m14 (q 30) + m15 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 39) + a5 (xq 55)) + (a6 (xq 11) + a7 (xq 35) + a8 (xq 5) + a9 (xq 17) + a10 (xq 53)) + (a11 (xq 27) + a12 (xq 55) + a13 (xq 13) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48) + a18 (xq 62)) + (a19 (xq 20) + a20 (xq 62) + a21 (xq 6) + a22 (xq 13) + a23 (xq 27) + a24 (xq 34) + a25 (xq 48) + a26 (xq 55)) + (a27 (xq 17) + a28 (xq 35) + a29 (xq 53) + a30 (xq 8) + a31 (xq 26) + a32 (xq 44) + a33 (xq 62)) + (a34 (xq 26) + a35 (xq 53) + a36 (xq 8) + a37 (xq 17) + a38 (xq 35) + a39 (xq 44) + a40 (xq 62)) + (a41 (xq 19) + a42 (xq 39) + a43 (xq 9) + a44 (xq 49)) + (a45 (xq 21) + a46 (xq 43) + a47 (xq 10) + a48 (xq 32) + a49 (xq 54)) + (a50 (xq 25) + a51 (xq 51) + a52 (xq 12) + a53 (xq 38)) + (a54 (xq 16) + a55 (xq 33) + a56 (xq 50)) + (a57 (xq 18) + a58 (xq 37) + a59 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 39) + b5 (yq 55)) + (b6 (yq 11) + b7 (yq 35) + b8 (yq 5) + b9 (yq 17) + b10 (yq 53)) + (b11 (yq 27) + b12 (yq 55) + b13 (yq 13) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48) + b18 (yq 62)) + (b19 (yq 20) + b20 (yq 62) + b21 (yq 6) + b22 (yq 13) + b23 (yq 27) + b24 (yq 34) + b25 (yq 48) + b26 (yq 55)) + (b27 (yq 17) + b28 (yq 35) + b29 (yq 53) + b30 (yq 8) + b31 (yq 26) + b32 (yq 44) + b33 (yq 62)) + (b34 (yq 26) + b35 (yq 53) + b36 (yq 8) + b37 (yq 17) + b38 (yq 35) + b39 (yq 44) + b40 (yq 62)) + (b41 (yq 19) + b42 (yq 39) + b43 (yq 9) + b44 (yq 49)) + (b45 (yq 21) + b46 (yq 43) + b47 (yq 10) + b48 (yq 32) + b49 (yq 54)) + (b50 (yq 25) + b51 (yq 51) + b52 (yq 12) + b53 (yq 38)) + (b54 (yq 16) + b55 (yq 33) + b56 (yq 50)) + (b57 (yq 18) + b58 (yq 37) + b59 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a8 (xq 5) + b8 (yq 5)) + (a14 (xq 6) + a21 (xq 6) + b14 (yq 6) + b21 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a30 (xq 8) + a36 (xq 8) + b30 (yq 8) + b36 (yq 8)) + (a43 (xq 9) + b43 (yq 9)) + (a47 (xq 10) + b47 (yq 10)) + (m0 (q 11) + a6 (xq 11) + b6 (yq 11)) + (a52 (xq 12) + b52 (yq 12)) + (a13 (xq 13) + a22 (xq 13) + b13 (yq 13) + b22 (yq 13)) + (m2 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a54 (xq 16) + b54 (yq 16)) + (a9 (xq 17) + a27 (xq 17) + a37 (xq 17) + b9 (yq 17) + b27 (yq 17) + b37 (yq 17)) + (a57 (xq 18) + b57 (yq 18)) + (m4 (q 19) + a41 (xq 19) + b41 (yq 19)) + (a15 (xq 20) + a19 (xq 20) + b15 (yq 20) + b19 (yq 20)) + (a45 (xq 21) + b45 (yq 21)) + (m6 (q 22)) + 0 + (m8 (q 24)) + (a50 (xq 25) + b50 (yq 25)) + (m10 (q 26) + a31 (xq 26) + a34 (xq 26) + b31 (yq 26) + b34 (yq 26)) + (a11 (xq 27) + a23 (xq 27) + b11 (yq 27) + b23 (yq 27)) + (m12 (q 28)) + 0 + (m14 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a48 (xq 32) + b48 (yq 32)) + (a55 (xq 33) + b55 (yq 33)) + (a16 (xq 34) + a24 (xq 34) + b16 (yq 34) + b24 (yq 34)) + (m1 (q 35) + a7 (xq 35) + a28 (xq 35) + a38 (xq 35) + b7 (yq 35) + b28 (yq 35) + b38 (yq 35)) + 0 + (a58 (xq 37) + b58 (yq 37)) + (a53 (xq 38) + b53 (yq 38)) + (m5 (q 39) + a4 (xq 39) + a42 (xq 39) + b4 (yq 39) + b42 (yq 39)) + 0 + 0 + 0 + (a46 (xq 43) + b46 (yq 43)) + (m3 (q 44) + a32 (xq 44) + a39 (xq 44) + b32 (yq 44) + b39 (yq 44)) + (m7 (q 45)) + 0 + 0 + (a17 (xq 48) + a25 (xq 48) + b17 (yq 48) + b25 (yq 48)) + (m9 (q 49) + a44 (xq 49) + b44 (yq 49)) + (a56 (xq 50) + b56 (yq 50)) + (a51 (xq 51) + b51 (yq 51)) + 0 + (m11 (q 53) + a10 (xq 53) + a29 (xq 53) + a35 (xq 53) + b10 (yq 53) + b29 (yq 53) + b35 (yq 53)) + (a49 (xq 54) + b49 (yq 54)) + (a5 (xq 55) + a12 (xq 55) + a26 (xq 55) + b5 (yq 55) + b12 (yq 55) + b26 (yq 55)) + (a59 (xq 56) + b59 (yq 56)) + (m13 (q 57)) + 0 + 0 + 0 + (m15 (q 61)) + (a18 (xq 62) + a20 (xq 62) + a33 (xq 62) + a40 (xq 62) + b18 (yq 62) + b20 (yq 62) + b33 (yq 62) + b40 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (53 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 41 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 320 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 12 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 448 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 480 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 256 * Sx q 32 ^ 2 + 128 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 10 * Sx q 12 ^ 2 + 32 * Sx q 6 ^ 2 + 161 * Sx q 28 ^ 2 + 96 * Sx q 14 ^ 2 + 192 * Sx q 21 ^ 2 + 96 * Sx q 7 ^ 2 + 96 * Sx q 18 ^ 2 + 80 * Sx q 9 ^ 2 + 275 * Sx q 27 ^ 2 + 15 * Sx q 9 ^ 2 + 86 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 192 * Sx q 26 ^ 2 + 192 * Sx q 13 ^ 2 + 256 * Sx q 17 ^ 2 + 288 * Sx q 19 ^ 2 + 246 * Sy q 32 ^ 2 + 128 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 10 * Sy q 12 ^ 2 + 32 * Sy q 6 ^ 2 + 45 * Sy q 28 ^ 2 + 96 * Sy q 14 ^ 2 + 96 * Sy q 7 ^ 2 + 192 * Sy q 21 ^ 2 + 96 * Sy q 18 ^ 2 + 1 * Sy q 9 ^ 2 + 275 * Sy q 27 ^ 2 + 94 * Sy q 9 ^ 2 + 86 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 160 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 192 * Sy q 26 ^ 2 + 192 * Sy q 13 ^ 2 + 256 * Sy q 17 ^ 2 + 288 * Sy q 19 ^ 2) + 576 ≤ 16 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_24, hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 12), sq_nonneg (Sy q 12), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_20, h2d_23, h2d_25, h2d_27, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L7

theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro q h59 h29 h47 h41 h23
  dsimp only
  rw [obj_eq_target q]
  by_cases hb_35_48 : q 35 = 48
  ·
    by_cases hb_55_1 : q 55 = 1
    ·
      by_cases hb_53_55 : q 53 = 55
      ·
        exact L0.bound q h23 h29 hb_35_48 h41 h47 hb_53_55 hb_55_1 h59
      by_cases hb_53_6 : q 53 = 6
      ·
        exact L1.bound q h23 h29 hb_35_48 h41 h47 hb_53_6 hb_55_1 h59
      exact L2.bound q h23 h29 hb_35_48 h41 h47 hb_55_1 h59 hb_53_6 hb_53_55
    by_cases hb_55_8 : q 55 = 8
    ·
      exact L3.bound q h23 h29 hb_35_48 h41 h47 hb_55_8 h59
    exact L4.bound q h23 h29 hb_35_48 h41 h47 h59 hb_55_1 hb_55_8
  by_cases hb_35_15 : q 35 = 15
  ·
    exact L5.bound q h23 h29 hb_35_15 h41 h47 h59
  by_cases hb_35_62 : q 35 = 62
  ·
    exact L6.bound q h23 h29 hb_35_62 h41 h47 h59
  exact L7.bound q h23 h29 h41 h47 h59 hb_35_15 hb_35_48 hb_35_62

end OMA.P_h1_r1_h1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := OMA.P_h1_r1_h1.solve
