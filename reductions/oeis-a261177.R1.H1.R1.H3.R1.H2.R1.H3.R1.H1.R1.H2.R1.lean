import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Fourth-corner reduction eliminating labels 40 (index 39) and 54 (index 53) from H2 of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1 via exact integer coupled divisor-chain LP dual certificates, leaving H1 (q 23 = 56), H2 (q 55 = 56), and H3 (q 35 = 56). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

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
private def U := f64 (f8 (-2585) (-2265) (-2165) (-1737) (-2105) (-1091) 0 991) (f8 0 (-332) (-2280) 6891 (-3683) 0 615 936) (f8 0 1 (-1997) 0 0 (-430) (-2025) 0) (f8 (-1049) 1133 (-1) 3841 (-1833) 27244 (-449) 5650) (f8 (-913) (-3426) 1 8530 (-2585) (-1117) 0 25088) (f8 (-2585) 5389 (-2585) 1301 3424 (-1633) (-2585) 28420) (f8 0 1 (-1013) 1314 (-2585) 3255 0 1) (f8 (-806) (-1225) (-2585) 34692 (-2585) (-2401) 3342 15)
private def V := f64 (f8 0 13911 10314 8770 8770 10314 13910 0) (f8 13922 8798 6217 5065 5065 6217 8790 13917) (f8 10314 6217 4121 3225 3225 4121 6217 10325) (f8 8770 5065 3225 2713 2713 3225 5065 8781) (f8 8770 5065 3225 2713 2713 3225 5065 8770) (f8 10304 6217 4121 3225 3225 4121 6217 10314) (f8 13995 8835 6217 5065 5065 6217 8822 13935) (f8 0 13998 10314 8770 8770 10314 13935 0)
private def okI (i : Fin 64) : Bool := i.val != 29 && i.val != 39 && i.val != 47 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 (-145) (-117) (-85) (-85) (-141) (-85) 0) (f8 (-773) (-113) (-85) (-53) (-53) (-508) (-64) (-96)) (f8 (-117) (-128) (-1388) (-64) (-32) 0 (-96) (-152)) (f8 (-85) (-96) (-64) (-32) 0 32 (-64) (-96)) (f8 (-85) (-844) (-1980) (-128) (-2956) (-64) (-53) (-85)) (f8 (-131) (-160) (-1388) (-1980) (-1980) (-117) (-105) (-137)) (f8 (-163) (-138) (-160) (-128) (-117) (-149) (-137) (-169)) (f8 0 (-170) (-138) (-85) (-85) (-137) (-169) 0)
private def m1 := f64 (f8 0 169 117 85 85 117 170 0) (f8 169 137 149 117 117 149 138 163) (f8 117 85 96 128 160 192 149 117) (f8 85 32 (-3738) 32 (-5050) 96 117 85) (f8 96 0 (-3738) 0 32 64 96 85) (f8 128 32 0 32 64 96 128 117) (f8 96 64 (-1258) 53 53 85 (-214) 145) (f8 0 81 117 85 85 117 145 0)
private def m2 := f64 (f8 0 5451 4875 4363 3915 3531 3211 0) (f8 5899 5259 4683 4171 3723 3339 3019 2763) (f8 5771 5131 4555 4043 3595 3211 2891 2635) (f8 5707 5067 4491 3979 3531 3147 2827 2571) (f8 5707 5067 4491 3979 3531 3147 2827 2571) (f8 5771 5131 4555 4043 3595 3211 2891 2635) (f8 5899 5259 4683 4171 3723 3339 3019 2763) (f8 0 5451 4875 4363 3915 3531 3211 0)
private def m3 := f64 (f8 0 (-560) (-2025) (-208) (-296) (-384) (-3893) 0) (f8 (-560) (-472) (-384) (-208) (-208) (-296) (-1364) (-296)) (f8 (-2025) (-384) (-120) (-120) (-120) (-144) (-232) (-320)) (f8 (-1345) (-208) (-120) 0 (-88) (-120) (-232) (-232)) (f8 (-296) (-208) (-120) (-32) (-472) (-120) (-232) (-320)) (f8 (-2014) (-240) (-152) (-120) (-120) (-88) (-176) (-232)) (f8 (-3977) (-152) (-240) (-208) (-232) (-176) (-1396) (-3917)) (f8 0 (-3981) (-208) (-296) (-1345) (-2025) 0 0)
private def m4 := f64 (f8 0 0 (-561) 320 296 (-561) (-1917) 0) (f8 176 88 176 208 208 240 152 240) (f8 (-561) 176 32 120 120 152 240 328) (f8 320 208 120 120 (-800) 120 208 296) (f8 232 208 120 88 (-800) (-192) 208 296) (f8 320 232 144 120 88 32 208 384) (f8 (-2001) 320 232 208 208 208 296 560) (f8 0 472 384 296 (-137) (-561) 560 0)
private def m5 := f64 (f8 0 (-160) (-80) (-11) 69 (-11) 69 0) (f8 (-1624) (-148) 0 69 149 69 (-140) (-1620)) (f8 (-80) 0 80 (-656) (-656) 149 0 (-80)) (f8 0 80 149 0 469 229 (-11) (-91)) (f8 (-80) 0 80 0 80 309 69 (-11)) (f8 (-80) 0 0 69 119 199 0 (-449)) (f8 0 38 0 (-41) 39 0 39 0) (f8 0 0 (-80) (-121) (-41) (-80) 0 0)
private def m6 := f64 (f8 0 (-80) 0 (-39) 41 0 (-262) 0) (f8 (-269) (-119) (-879) (-119) (-69) (-80) (-118) (-80)) (f8 0 (-879) (-309) (-229) (-149) (-80) (-80) 0) (f8 (-69) (-1402) (-389) (-469) (-80) (-160) (-80) 0) (f8 11 (-229) (-469) (-549) (-4020) (-229) (-1391) (-80)) (f8 0 (-149) (-2132) (-469) (-389) (-2132) (-80) 0) (f8 (-379) (-69) (-149) (-229) (-1412) (-80) 0 80) (f8 0 (-415) (-69) (-149) (-69) 0 80 0)
private def m7 := f64 (f8 0 (-304) (-1521) (-112) (-937) (-1521) (-224) 0) (f8 (-528) (-416) (-240) (-112) (-112) (-224) (-288) (-176)) (f8 (-1521) (-304) (-128) (-192) 0 (-112) (-176) (-288)) (f8 (-80) (-112) 0 256 112 0 (-112) (-176)) (f8 (-192) (-112) 0 (-80) (-640) 0 (-112) (-937)) (f8 (-304) (-304) (-80) (-192) (-192) (-112) (-176) (-112)) (f8 (-3281) (-80) (-192) (-112) (-112) (-176) (-288) (-176)) (f8 0 (-3285) (-112) (-224) (-112) (-1521) (-400) 0)
private def m8 := f64 (f8 0 400 (-273) 112 224 112 192 0) (f8 176 288 176 112 112 192 36 192) (f8 (-273) 176 112 192 192 (-160) 192 304) (f8 224 112 (-480) (-1184) (-144) (-32) 112 192) (f8 176 112 0 (-144) (-1184) (-144) 112 80) (f8 288 176 (-160) (-32) (-144) (-160) 224 192) (f8 (-1521) 288 224 112 112 224 352 528) (f8 0 (-1525) 336 224 112 (-273) (-1461) 0)
private def m9 := f64 (f8 0 (-1512) (-1632) (-1512) (-2121) (-1608) (-1488) 0) (f8 (-1752) (-1632) (-1512) (-1392) (-1392) (-1488) (-2140) (-4292)) (f8 (-1632) (-1512) (-1440) (-1272) (-1392) (-1368) (-1488) (-1608)) (f8 (-1512) (-1392) (-1272) (-1152) (-1272) (-1272) (-1392) (-1512)) (f8 (-1512) (-1392) (-1536) (-1032) (-912) (-1272) (-1392) (-2121)) (f8 (-1392) (-1552) (-1392) (-1272) (-1272) (-1392) (-1552) (-1392)) (f8 (-4369) (-1412) (-1512) (-1392) (-1392) (-1512) (-2172) (-1284)) (f8 0 (-4373) (-2673) (-2121) (-1512) (-2673) (-1284) 0)
private def m10 := f64 (f8 0 35 1135 1512 1512 1632 35 0) (f8 1284 1404 1512 1392 1392 1512 1412 1512) (f8 1392 1512 1152 736 736 1088 1512 1124) (f8 1512 1392 1032 912 1032 736 1392 1512) (f8 1512 1392 1152 0 1152 736 1392 1512) (f8 1608 1488 1368 1392 736 1392 1512 1632) (f8 1728 1608 1488 1392 1392 1512 1632 1752) (f8 0 (-53) 1608 1512 1512 1632 11 0)
private def a0 := f8 6 (-34) (-22) (-62) (-31) 0 (-40) (-28)
private def a1 := f8 (-228) (-268) (-256) (-296) (-265) (-234) (-274) (-262)
private def a2 := f8 202 118 99 0 (-84) (-103) (-187) (-206)
private def a3 := f8 (-1776) (-1764) (-1752) (-1739) (-1727) (-1714) (-1702) (-1689)
private def a4 := f8 (-87) (-75) (-62) (-50) (-37) (-492) (-12) 0
private def a5 := f8 2239 2251 2264 1127 2288 1717 2309 2304
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,10,a1⟩,⟨15,(-7),8,a2⟩,⟨7,7,0,a3⟩,⟨23,0,0,a4⟩,⟨55,0,4,a5⟩]
private def a6 := f8 6720 5245 5814 5472 5280 5152 5110 5110
private def a7 := f8 (-4983) (-5056) (-5120) (-5174) (-5142) (-5110) (-5078) (-5024)
private def a8 := f8 167 94 30 0 8 40 72 125
private def a9 := f8 (-97) (-89) (-89) (-89) (-89) (-81) (-79) (-79)
private def a10 := f8 21 21 21 21 29 31 31 39
private def a11 := f8 (-75) (-75) (-75) (-75) (-67) (-65) (-65) (-57)
private def a12 := f8 36 36 36 44 38 46 54 54
private def sx1 : List ChainStep := [⟨23,(-7),8,a6⟩,⟨11,(-7),0,a7⟩,⟨35,0,4,a8⟩,⟨5,7,0,a9⟩,⟨17,0,0,a10⟩,⟨41,0,0,a11⟩,⟨53,0,2,a12⟩]
private def a13 := f8 (-3185) (-3192) (-3212) (-3220) (-3240) (-3248) (-3268) (-3275)
private def a14 := f8 3303 3295 2683 3268 3248 3240 3220 3212
private def a15 := f8 (-76) (-52) (-28) (-4) (-8) (-60) (-84) (-100)
private def a16 := f8 48 32 (-20) (-44) (-48) (-24) 0 24
private def a17 := f8 0 0 0 0 0 0 0 0
private def a18 := f8 24 24 24 24 24 24 24 24
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 0 0 0 0 0 0 0 0
private def a21 := f8 0 0 0 0 0 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a13⟩,⟨55,0,11,a14⟩,⟨13,0,0,a15⟩,⟨41,0,6,a16⟩,⟨6,0,0,a17⟩,⟨20,0,0,a18⟩,⟨34,0,0,a19⟩,⟨48,0,0,a20⟩,⟨62,0,6,a21⟩]
private def a22 := f8 1006 901 853 829 829 864 946 1006
private def a23 := f8 (-1582) (-1646) (-2339) (-2947) (-1783) (-2333) (-1641) (-1607)
private def a24 := f8 202 160 64 0 0 60 142 177
private def a25 := f8 588 588 588 588 588 588 588 588
private def a26 := f8 0 0 0 0 0 0 0 0
private def a27 := f8 2468 2468 2468 2468 2468 2468 2468 2468
private def a28 := f8 (-2468) (-2468) (-2468) (-2468) (-2468) (-2468) (-2468) (-2468)
private def a29 := f8 0 0 0 0 0 0 0 0
private def a30 := f8 0 0 0 0 0 0 0 0
private def sx3 : List ChainStep := [⟨20,0,0,a22⟩,⟨41,0,0,a23⟩,⟨62,0,12,a24⟩,⟨6,0,0,a25⟩,⟨13,0,0,a26⟩,⟨27,0,0,a27⟩,⟨34,0,0,a28⟩,⟨48,0,0,a29⟩,⟨55,0,0,a30⟩]
private def a31 := f8 2383 2311 2253 2053 2055 2253 2301 2365
private def a32 := f8 (-2349) (-2407) (-2479) (-3642) (-3650) (-2479) (-2403) (-2355)
private def a33 := f8 (-1578) (-1637) (-1708) (-1756) (-1756) (-1708) (-1660) (-1584)
private def a34 := f8 1734 1734 1734 1734 1734 1734 1734 1734
private def a35 := f8 631 631 631 631 631 631 631 631
private def a36 := f8 (-631) (-631) (-631) (-631) (-631) (-631) (-631) (-631)
private def a37 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,0,0,a31⟩,⟨35,0,0,a32⟩,⟨53,0,6,a33⟩,⟨8,0,0,a34⟩,⟨26,0,0,a35⟩,⟨44,0,0,a36⟩,⟨62,0,0,a37⟩]
private def a38 := f8 (-213) (-142) (-71) 0 71 (-109) (-180) (-252)
private def a39 := f8 109 38 (-142) (-213) (-142) (-71) 0 71
private def a40 := f8 142 142 142 142 142 142 142 142
private def a41 := f8 0 0 0 0 0 0 0 0
private def a42 := f8 0 0 0 0 0 0 0 0
private def a43 := f8 0 0 0 0 0 0 0 0
private def a44 := f8 6 6 6 6 6 6 6 6
private def sx5 : List ChainStep := [⟨26,0,0,a38⟩,⟨53,0,17,a39⟩,⟨8,0,0,a40⟩,⟨17,0,0,a41⟩,⟨35,0,0,a42⟩,⟨44,0,0,a43⟩,⟨62,0,6,a44⟩]
private def a45 := f8 (-545) (-120) 16 0 11 27 11 (-570)
private def a46 := f8 (-32) (-21) (-37) (-21) (-11) (-27) (-11) 0
private def a47 := f8 1744 1728 1739 1750 1734 1750 1766 1814
private def sx6 : List ChainStep := [⟨19,0,0,a45⟩,⟨9,7,0,a46⟩,⟨49,0,4,a47⟩]
private def a48 := f8 (-40) (-60) (-51) (-11) 0 (-40) (-92) (-40)
private def a49 := f8 (-11) 29 (-11) (-51) (-40) 0 9 (-11)
private def a50 := f8 51 51 51 51 51 51 51 (-59)
private def a51 := f8 0 0 0 0 0 0 0 0
private def a52 := f8 0 0 (-39) 0 0 0 0 0
private def sx7 : List ChainStep := [⟨21,0,0,a48⟩,⟨43,0,10,a49⟩,⟨10,0,0,a50⟩,⟨32,0,0,a51⟩,⟨54,0,10,a52⟩]
private def a53 := f8 (-1503) (-1482) (-1530) (-1482) (-1472) (-1590) (-1472) (-1503)
private def a54 := f8 (-28) (-59) (-11) (-59) (-48) 0 (-96) (-28)
private def a55 := f8 1530 1530 1530 1530 1530 1530 1530 1530
private def a56 := f8 0 0 0 0 0 0 0 0
private def sx8 : List ChainStep := [⟨25,0,0,a53⟩,⟨51,0,12,a54⟩,⟨12,0,0,a55⟩,⟨38,0,12,a56⟩]
private def a57 := f8 (-2105) (-2105) (-2105) (-2105) (-2105) (-2105) (-2105) (-3170)
private def a58 := f8 2105 2105 2105 2105 2105 2105 2105 2105
private def a59 := f8 7 16 16 16 (-64) 16 16 7
private def sx9 : List ChainStep := [⟨16,0,0,a57⟩,⟨33,0,0,a58⟩,⟨50,0,16,a59⟩]
private def a60 := f8 0 0 0 0 0 0 0 0
private def a61 := f8 (-153) 0 0 0 (-48) 0 0 (-153)
private def a62 := f8 18 18 11 18 18 11 11 18
private def sx10 : List ChainStep := [⟨18,0,0,a60⟩,⟨37,0,0,a61⟩,⟨56,0,18,a62⟩]
private def b0 := f8 (-2943) (-2957) (-2941) (-2864) (-2961) (-2944) (-2958) (-2942)
private def b1 := f8 2926 2912 2928 2832 2848 2925 2911 2927
private def b2 := f8 0 16 92 108 185 201 277 324
private def b3 := f8 87 68 (-4) 32 16 0 (-16) (-32)
private def b4 := f8 0 (-16) (-39) (-55) (-71) (-87) (-103) (-123)
private def b5 := f8 15 11 20 0 (-1167) (-619) (-52) (-68)
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,15,b1⟩,⟨15,7,8,b2⟩,⟨7,(-7),0,b3⟩,⟨23,0,0,b4⟩,⟨55,0,4,b5⟩]
private def b6 := f8 0 0 (-421) 107 352 704 151 183
private def b7 := f8 96 32 0 (-32) (-64) 0 (-32) 85
private def b8 := f8 (-288) (-352) (-384) (-416) (-1522) (-384) (-331) (-299)
private def b9 := f8 335 335 335 335 335 335 335 335
private def b10 := f8 0 0 0 (-144) 0 0 0 0
private def b11 := f8 0 0 0 0 0 0 0 0
private def b12 := f8 0 0 0 (-514) (-560) (-259) 0 0
private def sy1 : List ChainStep := [⟨23,7,8,b6⟩,⟨11,(-7),0,b7⟩,⟨35,0,4,b8⟩,⟨5,7,0,b9⟩,⟨17,0,0,b10⟩,⟨41,0,0,b11⟩,⟨53,0,2,b12⟩]
private def b13 := f8 (-16) (-12) (-8) (-4) 0 26 51 55
private def b14 := f8 (-85) (-81) (-77) (-51) (-26) (-22) (-18) (-14)
private def b15 := f8 (-62) (-46) (-22) 30 30 (-14) (-38) (-62)
private def b16 := f8 2689 2665 2621 2597 2597 2621 2673 2689
private def b17 := f8 (-2597) (-2597) (-2597) (-2597) (-2597) (-2597) (-2597) (-2597)
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 0 0 0 0
private def b20 := f8 0 0 0 0 0 0 0 0
private def b21 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b13⟩,⟨55,0,12,b14⟩,⟨13,0,0,b15⟩,⟨41,0,6,b16⟩,⟨6,0,0,b17⟩,⟨20,0,0,b18⟩,⟨34,0,0,b19⟩,⟨48,0,0,b20⟩,⟨62,0,0,b21⟩]
private def b22 := f8 177 78 31 0 0 24 86 177
private def b23 := f8 (-182) (-227) (-323) (-358) (-1515) (-324) (-228) (-177)
private def b24 := f8 177 146 50 0 0 (-41) 147 182
private def b25 := f8 12 12 12 12 12 12 12 (-241)
private def b26 := f8 0 0 0 0 0 0 0 0
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 1997 1997 1997 1997 1997 1997 1997 1997
private def b29 := f8 (-1997) (-1997) (-1997) (-1997) (-1997) (-1997) (-1997) (-1997)
private def b30 := f8 6 6 6 6 6 6 6 6
private def sy3 : List ChainStep := [⟨20,0,0,b22⟩,⟨41,0,0,b23⟩,⟨62,0,12,b24⟩,⟨6,0,0,b25⟩,⟨13,0,0,b26⟩,⟨27,0,0,b27⟩,⟨34,0,0,b28⟩,⟨48,0,0,b29⟩,⟨55,0,6,b30⟩]
private def b31 := f8 56 (-26) (-74) (-130) (-122) (-74) (-5) 45
private def b32 := f8 130 74 0 (-1154) (-48) 0 76 145
private def b33 := f8 3014 2966 2884 2836 2810 2884 2954 3029
private def b34 := f8 (-3031) (-3031) (-3031) (-3031) (-3031) (-3031) (-3031) (-3031)
private def b35 := f8 0 0 0 0 0 0 0 0
private def b36 := f8 0 0 0 0 0 0 0 0
private def b37 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,0,0,b31⟩,⟨35,0,0,b32⟩,⟨53,0,6,b33⟩,⟨8,0,0,b34⟩,⟨26,0,0,b35⟩,⟨44,0,0,b36⟩,⟨62,0,0,b37⟩]
private def b38 := f8 (-153) (-82) (-11) 101 213 0 (-71) (-142)
private def b39 := f8 172 101 (-112) (-183) (-112) 0 112 183
private def b40 := f8 (-30) (-30) (-30) (-30) (-30) (-30) (-30) (-30)
private def b41 := f8 0 0 0 0 0 0 0 0
private def b42 := f8 0 0 0 0 0 0 0 0
private def b43 := f8 0 0 0 0 0 0 0 0
private def b44 := f8 6 6 6 (-42) (-42) 6 6 6
private def sy5 : List ChainStep := [⟨26,0,0,b38⟩,⟨53,0,17,b39⟩,⟨8,0,0,b40⟩,⟨17,0,0,b41⟩,⟨35,0,0,b42⟩,⟨44,0,0,b43⟩,⟨62,0,6,b44⟩]
private def b45 := f8 (-3109) (-2241) (-1627) (-1363) 5 0 0 16
private def b46 := f8 (-16) (-44) (-21) (-5) (-5) (-21) (-36) (-27)
private def b47 := f8 11 (-5) 5 (-35) (-11) 5 0 0
private def sy6 : List ChainStep := [⟨19,(-14),0,b45⟩,⟨9,7,0,b46⟩,⟨49,0,4,b47⟩]
private def b48 := f8 (-29) 0 (-40) 0 0 (-40) 0 (-40)
private def b49 := f8 (-120) (-160) (-120) (-160) (-160) (-120) (-160) (-131)
private def b50 := f8 160 160 160 160 160 160 160 160
private def b51 := f8 0 0 0 0 0 0 0 0
private def b52 := f8 (-670) (-670) (-670) (-670) (-670) (-709) (-670) (-670)
private def sy7 : List ChainStep := [⟨21,0,0,b48⟩,⟨43,0,10,b49⟩,⟨10,0,0,b50⟩,⟨32,0,0,b51⟩,⟨54,0,10,b52⟩]
private def b53 := f8 (-20) (-48) (-48) 0 0 (-48) 0 (-31)
private def b54 := f8 (-17) (-52) 0 (-48) (-48) 0 0 (-28)
private def b55 := f8 48 48 48 48 48 48 48 (-96)
private def b56 := f8 (-1070) (-981) (-981) (-981) (-981) (-981) (-981) (-981)
private def sy8 : List ChainStep := [⟨25,0,0,b53⟩,⟨51,0,12,b54⟩,⟨12,0,0,b55⟩,⟨38,0,12,b56⟩]
private def b57 := f8 (-1065) 0 0 0 0 0 0 0
private def b58 := f8 0 0 0 0 0 0 0 (-249)
private def b59 := f8 7 16 16 (-64) (-64) 16 16 16
private def sy9 : List ChainStep := [⟨16,0,0,b57⟩,⟨33,0,0,b58⟩,⟨50,0,16,b59⟩]
private def b60 := f8 (-873) 0 0 0 0 0 0 0
private def b61 := f8 0 0 0 0 0 0 0 0
private def b62 := f8 18 18 18 18 18 18 18 18
private def sy10 : List ChainStep := [⟨18,0,0,b60⟩,⟨37,0,0,b61⟩,⟨56,0,18,b62⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a9 (xIdx s) + b9 (yIdx s)
  | 6 => a17 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b25 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a34 (xIdx s) + a40 (xIdx s) + b34 (yIdx s) + b40 (yIdx s)
  | 9 => a46 (xIdx s) + b46 (yIdx s)
  | 10 => a50 (xIdx s) + b50 (yIdx s)
  | 11 => a7 (xIdx s) + b7 (yIdx s)
  | 12 => a55 (xIdx s) + b55 (yIdx s)
  | 13 => a15 (xIdx s) + a26 (xIdx s) + b15 (yIdx s) + b26 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a57 (xIdx s) + b57 (yIdx s)
  | 17 => a10 (xIdx s) + a31 (xIdx s) + a41 (xIdx s) + b10 (yIdx s) + b31 (yIdx s) + b41 (yIdx s)
  | 18 => a60 (xIdx s) + b60 (yIdx s)
  | 19 => m2 s + a45 (xIdx s) + b45 (yIdx s)
  | 20 => a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 21 => a48 (xIdx s) + b48 (yIdx s)
  | 22 => m3 s
  | 23 => a4 (xIdx s) + a6 (xIdx s) + b4 (yIdx s) + b6 (yIdx s)
  | 24 => m5 s
  | 25 => a53 (xIdx s) + b53 (yIdx s)
  | 26 => a35 (xIdx s) + a38 (xIdx s) + b35 (yIdx s) + b38 (yIdx s)
  | 27 => a13 (xIdx s) + a27 (xIdx s) + b13 (yIdx s) + b27 (yIdx s)
  | 28 => m7 s
  | 30 => m9 s
  | 31 => a0 (xIdx s) + b0 (yIdx s)
  | 32 => a51 (xIdx s) + b51 (yIdx s)
  | 33 => a58 (xIdx s) + b58 (yIdx s)
  | 34 => a19 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b28 (yIdx s)
  | 35 => a8 (xIdx s) + a32 (xIdx s) + a42 (xIdx s) + b8 (yIdx s) + b32 (yIdx s) + b42 (yIdx s)
  | 37 => a61 (xIdx s) + b61 (yIdx s)
  | 38 => a56 (xIdx s) + b56 (yIdx s)
  | 41 => a11 (xIdx s) + a16 (xIdx s) + a23 (xIdx s) + b11 (yIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 43 => a49 (xIdx s) + b49 (yIdx s)
  | 44 => m1 s + a36 (xIdx s) + a43 (xIdx s) + b36 (yIdx s) + b43 (yIdx s)
  | 45 => m4 s
  | 48 => a20 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b29 (yIdx s)
  | 49 => m6 s + a47 (xIdx s) + b47 (yIdx s)
  | 50 => a59 (xIdx s) + b59 (yIdx s)
  | 51 => a54 (xIdx s) + b54 (yIdx s)
  | 53 => a12 (xIdx s) + a33 (xIdx s) + a39 (xIdx s) + b12 (yIdx s) + b33 (yIdx s) + b39 (yIdx s)
  | 54 => a52 (xIdx s) + b52 (yIdx s)
  | 55 => a5 (xIdx s) + a14 (xIdx s) + a30 (xIdx s) + b5 (yIdx s) + b14 (yIdx s) + b30 (yIdx s)
  | 56 => a62 (xIdx s) + b62 (yIdx s)
  | 57 => m8 s
  | 61 => m10 s
  | 62 => a21 (xIdx s) + a24 (xIdx s) + a37 (xIdx s) + a44 (xIdx s) + b21 (yIdx s) + b24 (yIdx s) + b37 (yIdx s) + b44 (yIdx s)
  | 63 => a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 548263 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s : Fin 64, okS s = true → okP 19 s = true → m2 s - 8 * ((X s + 0) ^ 2 + (Y s + (-14)) ^ 2) ≤ 2171 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m3 s1 + m4 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m5 s1 + m6 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -80 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m7 s1 + m8 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m9 s1 + m10 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 5 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 3 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 1734 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ -10 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -114 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ 12 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -680 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -981 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq29 : q 29 = 63) (hq39 : q 39 = 56) (hq47 : q 47 = 7) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_39 : i ≠ 39 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_39 (q.injective (Fin.ext e |>.trans hq39.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk29 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 548263 + ∑ i : Fin 64, Mtot i (q i) := by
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
  have h2d_20 : m2 (q 19) - 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 2171 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide)) (hokP 19)
    have hsx : Sx q 20 = X (q 19) + 0 := by rw [Sx_20, hq39, hq59, Xf_56, Xf_0]; try ring
    have hsy : Sy q 20 = Y (q 19) + (-14) := by rw [Sy_20, hq39, hq59, Yf_56, Yf_0]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_23 : m3 (q 22) + m4 (q 45) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hb := b2_23_ok (q 22) (q 45) (fun e => (by decide : (22 : Fin 64) ≠ 45) (q.injective e)) (hokS 22 (by decide)) (hokS 45 (by decide)) (hokP 22) (hokP 45)
    have hsx : Sx q 23 = X (q 22) + X (q 45) + 0 := by rw [Sx_23]; try ring
    have hsy : Sy q 23 = Y (q 22) + Y (q 45) + 0 := by rw [Sy_23]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_25 : m5 (q 24) + m6 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ -80 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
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
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 55)) - (10 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx0 5 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq39, hq47, Xf_56, Xf_7]; ring
  have hcx_1 : (a6 (xq 23) + a7 (xq 11) + a8 (xq 35) + a9 (xq 5) + a10 (xq 17) + a11 (xq 41) + a12 (xq 53)) - (8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_24, Sx_12, Sx_6, hq29, hq47, hq59, Xf_63, Xf_7, Xf_0]; ring
  have hcx_2 : (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 41) + a17 (xq 6) + a18 (xq 20) + a19 (xq 34) + a20 (xq 48) + a21 (xq 62)) - (11 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList xq sx2 (-6) dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 41) + a24 (xq 62) + a25 (xq 6) + a26 (xq 13) + a27 (xq 27) + a28 (xq 34) + a29 (xq 48) + a30 (xq 55)) - (12 * Sx q 21 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_4 : (a31 (xq 17) + a32 (xq 35) + a33 (xq 53) + a34 (xq 8) + a35 (xq 26) + a36 (xq 44) + a37 (xq 62)) - (6 * Sx q 18 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18]; ring
  have hcx_5 : (a38 (xq 26) + a39 (xq 53) + a40 (xq 8) + a41 (xq 17) + a42 (xq 35) + a43 (xq 44) + a44 (xq 62)) - (17 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx5 3 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_27, Sx_9]; ring
  have hcx_6 : (a45 (xq 19) + a46 (xq 9) + a47 (xq 49)) - (4 * Sx q 10 ^ 2) ≤ 1734 := by
    convert chainVal_zero_le_dpList xq sx6 1734 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_10, hq29, hq39, hq59, Xf_63, Xf_56, Xf_0]; ring
  have hcx_7 : (a48 (xq 21) + a49 (xq 43) + a50 (xq 10) + a51 (xq 32) + a52 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList xq sx7 (-10) dpX_7_ok using 1
    simp only [sx7, chainVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_8 : (a53 (xq 25) + a54 (xq 51) + a55 (xq 12) + a56 (xq 38)) - (12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, xq, xIdx_coord, Sx_26, Sx_13]; ring
  have hcx_9 : (a57 (xq 16) + a58 (xq 33) + a59 (xq 50)) - (16 * Sx q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx9 0 dpX_9_ok using 1
    simp only [sx9, chainVal, xq, xIdx_coord, Sx_17]; ring
  have hcx_10 : (a60 (xq 18) + a61 (xq 37) + a62 (xq 56)) - (18 * Sx q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx10 0 dpX_10_ok using 1
    simp only [sx10, chainVal, xq, xIdx_coord, Sx_19]; ring
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 55)) - (15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -114 := by
    convert chainVal_zero_le_dpList yq sy0 (-114) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq39, hq47, Yf_56, Yf_7]; ring
  have hcy_1 : (b6 (yq 23) + b7 (yq 11) + b8 (yq 35) + b9 (yq 5) + b10 (yq 17) + b11 (yq 41) + b12 (yq 53)) - (8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_24, Sy_12, Sy_6, hq29, hq47, hq59, Yf_63, Yf_7, Yf_0]; ring
  have hcy_2 : (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 41) + b17 (yq 6) + b18 (yq 20) + b19 (yq 34) + b20 (yq 48) + b21 (yq 62)) - (12 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 41) + b24 (yq 62) + b25 (yq 6) + b26 (yq 13) + b27 (yq 27) + b28 (yq 34) + b29 (yq 48) + b30 (yq 55)) - (12 * Sy q 21 ^ 2 + 6 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21, Sy_7]; ring
  have hcy_4 : (b31 (yq 17) + b32 (yq 35) + b33 (yq 53) + b34 (yq 8) + b35 (yq 26) + b36 (yq 44) + b37 (yq 62)) - (6 * Sy q 18 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18]; ring
  have hcy_5 : (b38 (yq 26) + b39 (yq 53) + b40 (yq 8) + b41 (yq 17) + b42 (yq 35) + b43 (yq 44) + b44 (yq 62)) - (17 * Sy q 27 ^ 2 + 6 * Sy q 9 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy5 12 dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_27, Sy_9]; ring
  have hcy_6 : (b45 (yq 19) + b46 (yq 9) + b47 (yq 49)) - (4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_10, hq29, hq39, hq59, Yf_63, Yf_56, Yf_0]; ring
  have hcy_7 : (b48 (yq 21) + b49 (yq 43) + b50 (yq 10) + b51 (yq 32) + b52 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -680 := by
    convert chainVal_zero_le_dpList yq sy7 (-680) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b53 (yq 25) + b54 (yq 51) + b55 (yq 12) + b56 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ -981 := by
    convert chainVal_zero_le_dpList yq sy8 (-981) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b57 (yq 16) + b58 (yq 33) + b59 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b60 (yq 18) + b61 (yq 37) + b62 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 19)) + (m3 (q 22) + m4 (q 45)) + (m5 (q 24) + m6 (q 49)) + (m7 (q 28) + m8 (q 57)) + (m9 (q 30) + m10 (q 61)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 55)) + (a6 (xq 23) + a7 (xq 11) + a8 (xq 35) + a9 (xq 5) + a10 (xq 17) + a11 (xq 41) + a12 (xq 53)) + (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 41) + a17 (xq 6) + a18 (xq 20) + a19 (xq 34) + a20 (xq 48) + a21 (xq 62)) + (a22 (xq 20) + a23 (xq 41) + a24 (xq 62) + a25 (xq 6) + a26 (xq 13) + a27 (xq 27) + a28 (xq 34) + a29 (xq 48) + a30 (xq 55)) + (a31 (xq 17) + a32 (xq 35) + a33 (xq 53) + a34 (xq 8) + a35 (xq 26) + a36 (xq 44) + a37 (xq 62)) + (a38 (xq 26) + a39 (xq 53) + a40 (xq 8) + a41 (xq 17) + a42 (xq 35) + a43 (xq 44) + a44 (xq 62)) + (a45 (xq 19) + a46 (xq 9) + a47 (xq 49)) + (a48 (xq 21) + a49 (xq 43) + a50 (xq 10) + a51 (xq 32) + a52 (xq 54)) + (a53 (xq 25) + a54 (xq 51) + a55 (xq 12) + a56 (xq 38)) + (a57 (xq 16) + a58 (xq 33) + a59 (xq 50)) + (a60 (xq 18) + a61 (xq 37) + a62 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 55)) + (b6 (yq 23) + b7 (yq 11) + b8 (yq 35) + b9 (yq 5) + b10 (yq 17) + b11 (yq 41) + b12 (yq 53)) + (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 41) + b17 (yq 6) + b18 (yq 20) + b19 (yq 34) + b20 (yq 48) + b21 (yq 62)) + (b22 (yq 20) + b23 (yq 41) + b24 (yq 62) + b25 (yq 6) + b26 (yq 13) + b27 (yq 27) + b28 (yq 34) + b29 (yq 48) + b30 (yq 55)) + (b31 (yq 17) + b32 (yq 35) + b33 (yq 53) + b34 (yq 8) + b35 (yq 26) + b36 (yq 44) + b37 (yq 62)) + (b38 (yq 26) + b39 (yq 53) + b40 (yq 8) + b41 (yq 17) + b42 (yq 35) + b43 (yq 44) + b44 (yq 62)) + (b45 (yq 19) + b46 (yq 9) + b47 (yq 49)) + (b48 (yq 21) + b49 (yq 43) + b50 (yq 10) + b51 (yq 32) + b52 (yq 54)) + (b53 (yq 25) + b54 (yq 51) + b55 (yq 12) + b56 (yq 38)) + (b57 (yq 16) + b58 (yq 33) + b59 (yq 50)) + (b60 (yq 18) + b61 (yq 37) + b62 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a9 (xq 5) + b9 (yq 5)) + (a17 (xq 6) + a25 (xq 6) + b17 (yq 6) + b25 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a34 (xq 8) + a40 (xq 8) + b34 (yq 8) + b40 (yq 8)) + (a46 (xq 9) + b46 (yq 9)) + (a50 (xq 10) + b50 (yq 10)) + (a7 (xq 11) + b7 (yq 11)) + (a55 (xq 12) + b55 (yq 12)) + (a15 (xq 13) + a26 (xq 13) + b15 (yq 13) + b26 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a57 (xq 16) + b57 (yq 16)) + (a10 (xq 17) + a31 (xq 17) + a41 (xq 17) + b10 (yq 17) + b31 (yq 17) + b41 (yq 17)) + (a60 (xq 18) + b60 (yq 18)) + (m2 (q 19) + a45 (xq 19) + b45 (yq 19)) + (a18 (xq 20) + a22 (xq 20) + b18 (yq 20) + b22 (yq 20)) + (a48 (xq 21) + b48 (yq 21)) + (m3 (q 22)) + (a4 (xq 23) + a6 (xq 23) + b4 (yq 23) + b6 (yq 23)) + (m5 (q 24)) + (a53 (xq 25) + b53 (yq 25)) + (a35 (xq 26) + a38 (xq 26) + b35 (yq 26) + b38 (yq 26)) + (a13 (xq 27) + a27 (xq 27) + b13 (yq 27) + b27 (yq 27)) + (m7 (q 28)) + 0 + (m9 (q 30)) + (a0 (xq 31) + b0 (yq 31)) + (a51 (xq 32) + b51 (yq 32)) + (a58 (xq 33) + b58 (yq 33)) + (a19 (xq 34) + a28 (xq 34) + b19 (yq 34) + b28 (yq 34)) + (a8 (xq 35) + a32 (xq 35) + a42 (xq 35) + b8 (yq 35) + b32 (yq 35) + b42 (yq 35)) + 0 + (a61 (xq 37) + b61 (yq 37)) + (a56 (xq 38) + b56 (yq 38)) + 0 + 0 + (a11 (xq 41) + a16 (xq 41) + a23 (xq 41) + b11 (yq 41) + b16 (yq 41) + b23 (yq 41)) + 0 + (a49 (xq 43) + b49 (yq 43)) + (m1 (q 44) + a36 (xq 44) + a43 (xq 44) + b36 (yq 44) + b43 (yq 44)) + (m4 (q 45)) + 0 + 0 + (a20 (xq 48) + a29 (xq 48) + b20 (yq 48) + b29 (yq 48)) + (m6 (q 49) + a47 (xq 49) + b47 (yq 49)) + (a59 (xq 50) + b59 (yq 50)) + (a54 (xq 51) + b54 (yq 51)) + 0 + (a12 (xq 53) + a33 (xq 53) + a39 (xq 53) + b12 (yq 53) + b33 (yq 53) + b39 (yq 53)) + (a52 (xq 54) + b52 (yq 54)) + (a5 (xq 55) + a14 (xq 55) + a30 (xq 55) + b5 (yq 55) + b14 (yq 55) + b30 (yq 55)) + (a62 (xq 56) + b62 (yq 56)) + (m8 (q 57)) + 0 + 0 + 0 + (m10 (q 61)) + (a21 (xq 62) + a24 (xq 62) + a37 (xq 62) + a44 (xq 62) + b21 (yq 62) + b24 (yq 62) + b37 (yq 62) + b44 (yq 62)) + (a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 10 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 11 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 17 * Sx q 27 ^ 2 + 6 * Sx q 9 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 15 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 12 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 7 ^ 2 + 6 * Sy q 18 ^ 2 + 17 * Sy q 27 ^ 2 + 6 * Sy q 9 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 4 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 27), sq_nonneg (Sy q 27), sq_nonneg (Sx q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_20, h2d_23, h2d_25, h2d_29, h2d_31, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L0

namespace L1
private def U := f64 (f8 (-4179) (-3859) (-3759) (-3331) (-3699) 0 803 (-2331)) (f8 0 (-1923) (-3863) 899 0 1 (-1094) (-716)) (f8 (-6598) 0 (-3591) 1219 0 (-2262) (-4210) 4256) (f8 (-2706) (-1731) 0 (-4360) (-3090) 27244 (-3554) 1080) (f8 (-2491) 0 0 1 (-4179) (-2695) 0 3016) (f8 (-4179) 2 (-4179) 0 0 (-2634) (-4179) 28420) (f8 0 182 (-2591) (-283) (-4179) 24892 0 1) (f8 (-2367) (-3154) (-4179) 34692 (-4179) (-2482) 1 1110)
private def V := f64 (f8 0 15418 11875 10331 10331 11875 15423 0) (f8 15432 10331 7795 6659 6659 7795 10371 15470) (f8 11875 7795 5715 4819 4819 5715 7795 11875) (f8 10331 6659 4819 4307 4307 4819 6659 10331) (f8 10331 6659 4819 4307 4307 4819 6659 10331) (f8 11875 7795 5715 4819 4819 5715 7795 11875) (f8 15477 10375 7795 6659 6659 7795 10386 15510) (f8 0 15517 11897 10331 10331 11897 15523 0)
private def okI (i : Fin 64) : Bool := i.val != 29 && i.val != 47 && i.val != 53 && i.val != 59
private def okS (s : Fin 64) : Bool := s.val != 0 && s.val != 7 && s.val != 56 && s.val != 63
private def okP (_i _s : Fin 64) : Bool := true
private def m0 := f64 (f8 0 32 53 85 64 32 25 0) (f8 32 64 64 96 64 56 24 (-612)) (f8 32 64 32 0 (-1864) (-1272) 56 24) (f8 64 96 0 (-2840) (-64) (-1864) 32 64) (f8 64 (-728) 32 (-2840) (-2840) 0 32 64) (f8 20 32 64 96 (-1864) (-32) 0 9) (f8 (-12) 20 52 96 32 0 9 (-23)) (f8 0 (-12) 20 64 64 13 (-19) 0)
private def m1 := f64 (f8 0 19 (-32) (-64) (-64) (-32) 12 0) (f8 23 (-346) 0 (-2146) (-2146) (-64) (-20) 12) (f8 (-32) 0 32 (-64) (-3934) (-64) (-32) (-32)) (f8 (-64) (-2110) 0 (-5230) (-5230) (-32) (-2111) (-64)) (f8 (-64) (-32) 0 64 32 (-3918) (-96) (-64)) (f8 (-32) (-56) (-24) (-3919) (-3919) (-2991) (-64) (-32)) (f8 8 (-24) (-56) (-64) (-96) (-64) (-380) (-32)) (f8 0 (-25) (-32) (-64) (-85) (-53) (-32) 0)
private def m2 := f64 (f8 0 0 88 296 472 (-1400) (-3221) 0) (f8 (-3230) (-720) 176 384 384 296 208 296) (f8 (-1400) 352 440 472 472 440 400 (-1400)) (f8 360 384 472 616 528 472 384 296) (f8 272 360 472 560 560 472 384 296) (f8 360 88 440 472 472 488 400 (-1400)) (f8 (-3274) (-764) 88 360 384 296 312 400) (f8 0 576 360 272 296 (-1423) (-3320) 0)
private def m3 := f64 (f8 0 (-2423) (-208) (-296) (-272) (-488) (-2429) 0) (f8 (-400) (-312) (-400) (-384) (-384) (-400) (-736) (-400)) (f8 (-312) (-400) (-488) (-472) (-472) (-440) (-352) (-1120)) (f8 (-296) (-384) (-472) (-560) (-560) (-472) (-384) (-272)) (f8 (-296) (-384) (-784) (-528) (-616) (-784) (-384) (-696)) (f8 (-312) (-400) (-440) (-784) (-528) (-440) (-352) (-1120)) (f8 (-2482) (-312) (-352) (-384) (-384) (-352) (-751) (-176)) (f8 0 (-120) (-384) (-696) (-384) (-208) 0 0)
private def m4 := f64 (f8 0 80 0 23 103 23 103 0) (f8 80 160 80 0 23 103 23 (-1516)) (f8 (-352) 80 160 (-592) 103 160 80 0) (f8 80 0 (-592) 160 343 (-592) 23 0) (f8 0 80 160 (-1296) (-1296) (-592) 103 80) (f8 0 80 160 (-592) 240 160 80 0) (f8 (-80) 0 80 160 160 80 0 (-80)) (f8 0 (-1563) 0 80 80 0 (-1568) 0)
private def m5 := f64 (f8 0 80 0 (-80) (-80) 0 80 0) (f8 80 0 (-80) (-160) (-160) (-80) 0 80) (f8 0 (-80) (-160) (-2926) (-160) (-2144) (-80) 0) (f8 (-80) (-103) (-183) (-4078) (-80) (-160) (-80) 0) (f8 0 (-23) (-263) (-4078) (-4064) (-2912) 0 (-80)) (f8 0 (-80) (-183) (-2926) (-183) (-2144) (-80) 0) (f8 (-261) (-23) (-103) (-23) 0 (-80) (-160) (-80)) (f8 0 (-315) (-23) (-103) (-23) 0 (-334) 0)
private def m6 := f64 (f8 0 2592 1800 1152 648 288 72 0) (f8 3600 2664 1872 1224 720 360 144 72) (f8 3816 2880 2088 1440 936 576 360 288) (f8 4176 3240 2448 1800 1296 936 720 648) (f8 4680 3744 2952 2304 1800 1440 1224 1152) (f8 5328 4392 3600 2952 2448 2088 1872 1800) (f8 6120 5184 4392 3744 3240 2880 2664 2592) (f8 0 6120 5328 4680 4176 3816 3600 0)
private def m7 := f64 (f8 0 (-9) (-4) 0 (-4) 0 (-4) 0) (f8 0 (-4) 0 4 0 4 (-9) (-13)) (f8 (-4) 0 (-4) 0 4 0 (-4) (-9)) (f8 0 4 0 (-5431) 0 (-4) 0 (-4)) (f8 (-4) 0 (-4) (-5538) (-4) (-4199) (-4) (-9)) (f8 (-9) (-4) 0 (-4) 0 (-4) (-9) (-13)) (f8 (-4) (-9) (-4) (-9) (-4) (-9) (-13) (-17)) (f8 0 (-13) (-9) (-13) (-9) (-13) (-9) 0)
private def m8 := f64 (f8 0 0 4 0 4 0 4 0) (f8 9 4 (-2781) (-4) 0 (-4) (-1199) (-4)) (f8 4 0 (-4751) (-9) (-4) (-9) (-4) 0) (f8 0 (-3594) 0 (-7471) 0 (-5876) (-3584) (-4)) (f8 (-4) (-2636) (-4) (-9) (-4) (-9) (-13) (-9)) (f8 0 (-4) (-9) (-13) (-9) (-4) (-9) (-4)) (f8 4 (-1172) (-13) (-9) (-2647) (-2715) (-4) (-9)) (f8 0 (-4) (-9) (-4) (-9) (-4) 0 0)
private def m9 := f64 (f8 0 (-560) (-672) (-560) (-560) (-672) (-560) 0) (f8 (-3462) (-448) (-560) (-448) (-448) (-560) (-1280) (-560)) (f8 (-1824) (-560) (-448) (-528) (-528) (-448) (-560) (-672)) (f8 (-1240) (-448) (-416) (-976) 0 (-528) (-448) (-560)) (f8 (-560) (-448) (-528) (-976) (-528) (-336) (-448) (-560)) (f8 (-1824) (-528) (-416) (-528) (-416) (-448) (-536) (-1824)) (f8 (-3506) (-416) (-528) (-448) (-448) (-560) (-1295) (-312)) (f8 0 (-304) (-416) (-424) (-424) (-448) (-3552) 0)
private def m10 := f64 (f8 0 536 448 424 424 416 (-1021) 0) (f8 (-1030) 424 560 448 448 528 416 0) (f8 96 536 448 416 (-144) 416 528 640) (f8 560 448 224 0 640 528 448 560) (f8 560 448 (-144) 0 112 416 448 560) (f8 672 560 224 112 224 448 560 672) (f8 (-1074) 672 560 448 448 560 448 560) (f8 0 0 672 560 560 672 560 0)
private def m11 := f64 (f8 0 223 120 48 (-576) (-1128) (-2693) 0) (f8 (-17) 103 0 120 120 0 (-616) 212) (f8 (-1128) 0 120 240 240 120 0 (-1128)) (f8 0 120 240 360 240 (-24) 120 0) (f8 48 120 240 (-504) (-504) 240 120 0) (f8 120 (-24) 120 240 240 120 0 120) (f8 (-2746) (-620) 0 120 120 0 (-120) 0) (f8 0 0 (-120) (-576) 0 (-120) (-240) 0)
private def m12 := f64 (f8 0 240 120 0 0 120 0 0) (f8 (-1406) 120 0 (-120) (-120) 0 120 0) (f8 (-344) 0 (-120) (-776) (-776) (-120) 0 (-120)) (f8 0 (-120) (-776) (-120) (-1512) (-776) (-120) (-48)) (f8 0 (-120) (-776) (-240) (-1512) (-776) (-120) 0) (f8 (-92) 0 (-120) (-776) (-776) (-120) 0 120) (f8 (-1450) (-92) 0 (-120) (-120) 0 (-103) 17) (f8 0 (-1491) 120 0 (-48) (-120) (-223) 0)
private def m13 := f64 (f8 0 47 31 16 0 (-16) 0 0) (f8 78 62 47 31 16 0 16 0) (f8 62 47 31 (-3734) 31 16 0 16) (f8 78 62 47 (-4980) 47 31 16 0) (f8 62 78 62 78 62 47 31 16) (f8 78 93 78 93 78 (-2774) 47 31) (f8 93 109 93 86 71 55 40 24) (f8 0 102 117 102 86 71 55 0)
private def m14 := f64 (f8 0 23 7 (-8) (-24) (-40) (-24) 0) (f8 54 38 23 7 (-8) (-24) (-31) (-16)) (f8 47 31 16 0 (-16) 0 (-16) 0) (f8 62 47 31 16 (-4843) 16 0 16) (f8 78 62 47 31 16 31 16 0) (f8 62 78 62 (-3584) 62 47 31 16) (f8 78 62 78 62 47 31 16 0) (f8 0 78 93 78 62 47 31 0)
private def a0 := f8 73 39 25 (-9) 0 9 (-25) (-58)
private def a1 := f8 (-22) (-56) (-90) (-123) (-114) (-105) (-139) (-153)
private def a2 := f8 655 623 541 381 171 163 80 48
private def a3 := f8 (-14) (-14) (-14) 0 0 (-14) (-14) (-14)
private def a4 := f8 (-14) (-14) (-14) (-14) (-14) (-14) 0 0
private def a5 := f8 32 46 32 (-354) (-340) (-327) 32 46
private def a6 := f8 0 0 (-32) (-48) (-64) (-48) 0 0
private def sx0 : List ChainStep := [⟨31,0,0,a0⟩,⟨63,0,12,a1⟩,⟨15,(-7),8,a2⟩,⟨7,0,0,a3⟩,⟨23,0,0,a4⟩,⟨39,0,0,a5⟩,⟨55,0,4,a6⟩]
private def a7 := f8 95 58 688 413 24 56 0 (-19)
private def a8 := f8 (-365) (-531) (-517) (-552) (-539) (-526) (-512) (-472)
private def a9 := f8 160 64 8 (-19) (-13) 0 40 53
private def a10 := f8 (-2999) (-2999) (-2991) (-2986) (-2980) (-2975) (-2972) (-2967)
private def a11 := f8 3099 3099 3107 3112 3118 3126 3125 3092
private def a12 := f8 392 400 378 370 378 402 426 426
private def sx1 : List ChainStep := [⟨23,(-7),8,a7⟩,⟨11,(-7),0,a8⟩,⟨35,0,4,a9⟩,⟨5,14,0,a10⟩,⟨17,0,0,a11⟩,⟨41,0,2,a12⟩]
private def a13 := f8 (-120) (-143) (-151) (-147) (-40) (-150) (-183) (-215)
private def a14 := f8 73 40 (-70) (-102) (-1044) (-4) 0 (-22)
private def a15 := f8 100 111 122 143 143 90 66 42
private def a16 := f8 76 52 0 (-24) (-24) (-13) 8 19
private def a17 := f8 24 24 24 24 24 24 24 24
private def a18 := f8 0 0 0 0 0 0 0 0
private def a19 := f8 0 0 0 0 0 0 0 0
private def a20 := f8 0 0 0 0 0 0 0 0
private def a21 := f8 0 0 0 (-48) (-48) 0 0 0
private def sx2 : List ChainStep := [⟨27,0,0,a13⟩,⟨55,0,10,a14⟩,⟨13,0,0,a15⟩,⟨41,0,6,a16⟩,⟨6,0,0,a17⟩,⟨20,0,0,a18⟩,⟨34,0,0,a19⟩,⟨48,0,0,a20⟩,⟨62,0,6,a21⟩]
private def a22 := f8 101 56 (-40) (-119) (-119) (-95) 0 95
private def a23 := f8 95 16 (-117) (-195) (-195) (-101) (-6) 18
private def a24 := f8 2176 2060 1964 1885 1811 1980 2075 2099
private def a25 := f8 (-1777) (-1777) (-1777) (-1777) (-1777) (-1777) (-1777) (-1777)
private def a26 := f8 (-286) (-286) (-286) (-286) (-286) (-286) (-286) (-286)
private def a27 := f8 5621 5621 5621 5621 5621 5621 5621 5621
private def a28 := f8 (-2031) (-2031) (-2031) (-2031) (-2031) (-2031) (-2031) (-2031)
private def a29 := f8 (-3591) (-3591) (-3591) (-3591) (-3591) (-3591) (-3591) (-3591)
private def a30 := f8 3876 3876 3876 3876 3876 3876 3876 3876
private def sx3 : List ChainStep := [⟨20,0,0,a22⟩,⟨41,0,0,a23⟩,⟨62,0,12,a24⟩,⟨6,0,0,a25⟩,⟨13,0,0,a26⟩,⟨27,0,0,a27⟩,⟨34,0,0,a28⟩,⟨48,0,0,a29⟩,⟨55,0,0,a30⟩]
private def a31 := f8 (-1847) (-1943) (-1991) (-2039) (-2039) (-1991) (-1895) (-1784)
private def a32 := f8 2039 1991 1895 1847 1847 1895 1991 2101
private def a33 := f8 6 6 6 6 6 6 6 6
private def a34 := f8 0 0 0 0 0 0 0 0
private def a35 := f8 0 0 0 0 0 0 0 0
private def a36 := f8 0 0 0 0 0 0 0 0
private def sx4 : List ChainStep := [⟨17,7,0,a31⟩,⟨35,0,6,a32⟩,⟨8,0,0,a33⟩,⟨26,0,0,a34⟩,⟨44,0,0,a35⟩,⟨62,0,0,a36⟩]
private def a37 := f8 0 175 155 135 118 118 99 100
private def a38 := f8 (-2737) (-2756) (-2773) (-2793) (-2793) (-2773) (-2772) (-2792)
private def a39 := f8 56 37 20 0 0 1 14 1
private def a40 := f8 56 37 20 0 0 1 21 1
private def a41 := f8 2557 2537 2517 2500 2500 2502 2514 2502
private def a42 := f8 13 26 6 (-31) (-31) (-31) (-29) (-10)
private def sx5 : List ChainStep := [⟨26,7,0,a37⟩,⟨8,0,0,a38⟩,⟨17,0,0,a39⟩,⟨35,0,0,a40⟩,⟨44,0,0,a41⟩,⟨62,0,6,a42⟩]
private def a43 := f8 180 26 (-102) (-182) (-182) (-102) (-22) 80
private def a44 := f8 304 128 0 (-80) (-80) 0 102 182
private def a45 := f8 (-8) (-8) (-24) (-8) (-8) (-24) (-24) (-8)
private def a46 := f8 16 0 0 0 0 0 (-13) 16
private def sx6 : List ChainStep := [⟨19,(-7),0,a43⟩,⟨39,0,8,a44⟩,⟨9,7,0,a45⟩,⟨49,0,4,a46⟩]
private def a47 := f8 231 271 271 311 311 271 231 231
private def a48 := f8 (-391) (-391) (-431) (-471) (-471) (-431) (-431) (-391)
private def a49 := f8 160 160 160 160 160 160 160 160
private def a50 := f8 (-40) 0 0 0 0 0 0 0
private def a51 := f8 44 44 44 44 44 (-12) 0 44
private def sx7 : List ChainStep := [⟨21,0,0,a47⟩,⟨43,0,10,a48⟩,⟨10,0,0,a49⟩,⟨32,0,0,a50⟩,⟨54,0,10,a51⟩]
private def a52 := f8 (-192) (-144) (-192) (-144) (-144) (-192) (-144) (-192)
private def a53 := f8 0 (-48) 0 (-48) (-48) 0 (-48) 0
private def a54 := f8 192 192 192 192 192 192 192 192
private def a55 := f8 (-24) 0 0 0 0 0 0 (-24)
private def sx8 : List ChainStep := [⟨25,0,0,a52⟩,⟨51,0,12,a53⟩,⟨12,0,0,a54⟩,⟨38,0,12,a55⟩]
private def a56 := f8 2899 2899 2899 2899 2899 2899 2899 2899
private def a57 := f8 (-2899) (-2899) (-2899) (-2899) (-2899) (-2899) (-2899) (-2899)
private def a58 := f8 16 16 16 (-56) 16 16 16 (-56)
private def sx9 : List ChainStep := [⟨16,0,0,a56⟩,⟨33,0,0,a57⟩,⟨50,0,16,a58⟩]
private def a59 := f8 0 0 0 0 0 0 0 (-840)
private def a60 := f8 0 0 0 0 0 0 0 (-136)
private def a61 := f8 18 18 18 18 18 18 18 18
private def sx10 : List ChainStep := [⟨18,0,0,a59⟩,⟨37,0,0,a60⟩,⟨56,0,18,a61⟩]
private def b0 := f8 (-49) (-41) (-44) 50 5 3 0 (-3)
private def b1 := f8 50 48 45 0 (-3) 92 89 97
private def b2 := f8 (-185) (-139) (-93) (-48) (-2) 44 90 136
private def b3 := f8 0 14 0 14 14 0 (-10) 0
private def b4 := f8 (-640) (-654) (-664) (-664) (-670) (-669) (-678) (-678)
private def b5 := f8 0 (-10) (-24) (-24) (-774) (-372) (-14) 0
private def b6 := f8 10 0 (-32) (-48) (-64) (-48) 0 10
private def sy0 : List ChainStep := [⟨31,0,0,b0⟩,⟨63,0,12,b1⟩,⟨15,7,8,b2⟩,⟨7,0,0,b3⟩,⟨23,0,0,b4⟩,⟨39,0,0,b5⟩,⟨55,0,4,b6⟩]
private def b7 := f8 0 (-8) 32 152 (-997) 704 11 4
private def b8 := f8 (-48) (-104) (-144) (-184) (-224) (-144) (-108) (-68)
private def b9 := f8 (-392) (-448) (-488) (-528) (-528) (-488) (-452) (-412)
private def b10 := f8 560 568 576 568 568 576 568 576
private def b11 := f8 (-376) (-519) (-368) (-376) (-520) (-368) (-376) (-368)
private def b12 := f8 0 8 0 0 (-8) 0 8 8
private def sy1 : List ChainStep := [⟨23,7,8,b7⟩,⟨11,(-7),0,b8⟩,⟨35,0,4,b9⟩,⟨5,0,0,b10⟩,⟨17,0,0,b11⟩,⟨41,0,2,b12⟩]
private def b13 := f8 470 471 460 471 472 461 461 450
private def b14 := f8 21 21 10 11 (-1012) 0 12 0
private def b15 := f8 (-507) (-483) (-459) (-414) (-414) (-469) (-493) (-515)
private def b16 := f8 3754 3732 3677 3653 3632 3656 3722 3746
private def b17 := f8 (-3722) (-3722) (-3722) (-3722) (-3722) (-3722) (-3722) (-3722)
private def b18 := f8 0 0 0 0 0 0 0 0
private def b19 := f8 0 0 0 0 0 0 0 0
private def b20 := f8 0 0 0 0 0 0 0 0
private def b21 := f8 0 0 0 0 0 0 0 0
private def sy2 : List ChainStep := [⟨27,0,0,b13⟩,⟨55,0,10,b14⟩,⟨13,0,0,b15⟩,⟨41,0,6,b16⟩,⟨6,0,0,b17⟩,⟨20,0,0,b18⟩,⟨34,0,0,b19⟩,⟨48,0,0,b20⟩,⟨62,0,6,b21⟩]
private def b22 := f8 (-412) (-479) (-559) (-625) (-625) (-602) (-578) (-412)
private def b23 := f8 473 406 289 222 222 245 412 435
private def b24 := f8 94 5 (-91) (-158) (-158) (-96) 0 56
private def b25 := f8 757 1081 1081 1081 1081 1081 1081 483
private def b26 := f8 (-973) (-973) (-973) (-973) (-973) (-973) (-973) (-973)
private def b27 := f8 0 0 0 0 0 0 0 0
private def b28 := f8 0 0 0 0 0 0 0 0
private def b29 := f8 0 0 0 0 0 0 0 0
private def b30 := f8 0 0 0 0 0 0 0 0
private def sy3 : List ChainStep := [⟨20,0,0,b22⟩,⟨41,0,0,b23⟩,⟨62,0,12,b24⟩,⟨6,0,0,b25⟩,⟨13,0,0,b26⟩,⟨27,0,0,b27⟩,⟨34,0,0,b28⟩,⟨48,0,0,b29⟩,⟨55,0,0,b30⟩]
private def b31 := f8 9 (-75) (-171) (-219) (-219) (-171) (-96) 0
private def b32 := f8 249 144 48 0 0 48 144 219
private def b33 := f8 6 6 6 6 6 6 6 6
private def b34 := f8 (-1491) (-1491) (-1491) (-1491) (-1491) (-1491) (-1491) (-1491)
private def b35 := f8 1491 1491 1491 1491 1491 1491 1491 1491
private def b36 := f8 0 0 0 0 0 0 0 0
private def sy4 : List ChainStep := [⟨17,(-7),0,b31⟩,⟨35,0,6,b32⟩,⟨8,0,0,b33⟩,⟨26,0,0,b34⟩,⟨44,0,0,b35⟩,⟨62,0,0,b36⟩]
private def b37 := f8 (-1) (-2479) (-1512) (-792) (-1) 0 1 0
private def b38 := f8 (-3) (-1) (-3) (-3) (-3) (-3) (-1) (-1)
private def b39 := f8 0 0 0 0 0 0 0 1
private def b40 := f8 2610 2611 2610 2610 2610 2610 2610 2611
private def b41 := f8 (-2611) (-2612) (-2612) (-2612) (-2612) (-2612) (-2611) (-2611)
private def b42 := f8 0 0 (-1) (-1) (-1) (-1) 0 0
private def sy5 : List ChainStep := [⟨26,(-7),0,b37⟩,⟨8,0,0,b38⟩,⟨17,0,0,b39⟩,⟨35,0,0,b40⟩,⟨44,0,0,b41⟩,⟨62,0,6,b42⟩]
private def b43 := f8 0 (-91) (-204) (-284) (-284) (-204) (-246) 0
private def b44 := f8 322 194 80 0 0 80 192 284
private def b45 := f8 0 0 (-16) 0 0 (-16) (-2) 0
private def b46 := f8 8 (-8) (-8) 6 (-8) (-8) 6 22
private def sy6 : List ChainStep := [⟨19,(-7),0,b43⟩,⟨39,0,8,b44⟩,⟨9,7,0,b45⟩,⟨49,0,4,b46⟩]
private def b47 := f8 (-80) (-40) (-40) 0 0 (-40) (-40) (-80)
private def b48 := f8 40 0 0 (-40) (-40) 0 0 40
private def b49 := f8 40 40 40 40 40 40 40 40
private def b50 := f8 0 0 0 0 0 0 0 0
private def b51 := f8 (-2275) (-2275) (-2287) (-2275) (-2275) (-2275) (-2275) (-2275)
private def sy7 : List ChainStep := [⟨21,0,0,b47⟩,⟨43,0,10,b48⟩,⟨10,0,0,b49⟩,⟨32,0,0,b50⟩,⟨54,0,10,b51⟩]
private def b52 := f8 (-56) (-8) (-56) (-8) (-8) (-56) (-48) (-56)
private def b53 := f8 8 0 8 (-40) (-40) 8 (-40) 8
private def b54 := f8 (-3891) (-3891) (-3891) (-3891) (-3891) (-3891) (-3891) (-3891)
private def b55 := f8 (-2631) (-2559) (-2559) (-2559) (-2607) (-2559) (-2559) (-2631)
private def sy8 : List ChainStep := [⟨25,0,0,b52⟩,⟨51,0,12,b53⟩,⟨12,0,0,b54⟩,⟨38,0,12,b55⟩]
private def b56 := f8 0 0 0 0 0 0 0 0
private def b57 := f8 0 0 0 0 0 0 0 0
private def b58 := f8 16 16 16 16 16 16 16 16
private def sy9 : List ChainStep := [⟨16,0,0,b56⟩,⟨33,0,0,b57⟩,⟨50,0,16,b58⟩]
private def b59 := f8 (-840) 0 0 0 0 0 0 0
private def b60 := f8 0 0 0 0 0 0 0 0
private def b61 := f8 18 18 18 18 18 18 18 18
private def sy10 : List ChainStep := [⟨18,0,0,b59⟩,⟨37,0,0,b60⟩,⟨56,0,18,b61⟩]
private def Mtot (i s : Fin 64) : ℤ := match i.val with
  | 5 => a10 (xIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b25 (yIdx s)
  | 7 => a3 (xIdx s) + b3 (yIdx s)
  | 8 => a33 (xIdx s) + a38 (xIdx s) + b33 (yIdx s) + b38 (yIdx s)
  | 9 => a45 (xIdx s) + b45 (yIdx s)
  | 10 => a49 (xIdx s) + b49 (yIdx s)
  | 11 => a8 (xIdx s) + b8 (yIdx s)
  | 12 => a54 (xIdx s) + b54 (yIdx s)
  | 13 => a15 (xIdx s) + a26 (xIdx s) + b15 (yIdx s) + b26 (yIdx s)
  | 14 => m0 s
  | 15 => a2 (xIdx s) + b2 (yIdx s)
  | 16 => a56 (xIdx s) + b56 (yIdx s)
  | 17 => a11 (xIdx s) + a31 (xIdx s) + a39 (xIdx s) + b11 (yIdx s) + b31 (yIdx s) + b39 (yIdx s)
  | 18 => a59 (xIdx s) + b59 (yIdx s)
  | 19 => a43 (xIdx s) + b43 (yIdx s)
  | 20 => a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 21 => a47 (xIdx s) + b47 (yIdx s)
  | 22 => m2 s
  | 23 => a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 24 => m4 s
  | 25 => a52 (xIdx s) + b52 (yIdx s)
  | 26 => m6 s + a34 (xIdx s) + a37 (xIdx s) + b34 (yIdx s) + b37 (yIdx s)
  | 27 => m7 s + a13 (xIdx s) + a27 (xIdx s) + b13 (yIdx s) + b27 (yIdx s)
  | 28 => m9 s
  | 30 => m11 s
  | 31 => m13 s + a0 (xIdx s) + b0 (yIdx s)
  | 32 => a50 (xIdx s) + b50 (yIdx s)
  | 33 => a57 (xIdx s) + b57 (yIdx s)
  | 34 => a19 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b28 (yIdx s)
  | 35 => a9 (xIdx s) + a32 (xIdx s) + a40 (xIdx s) + b9 (yIdx s) + b32 (yIdx s) + b40 (yIdx s)
  | 37 => a60 (xIdx s) + b60 (yIdx s)
  | 38 => a55 (xIdx s) + b55 (yIdx s)
  | 39 => a5 (xIdx s) + a44 (xIdx s) + b5 (yIdx s) + b44 (yIdx s)
  | 41 => a12 (xIdx s) + a16 (xIdx s) + a23 (xIdx s) + b12 (yIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 43 => a48 (xIdx s) + b48 (yIdx s)
  | 44 => m1 s + a35 (xIdx s) + a41 (xIdx s) + b35 (yIdx s) + b41 (yIdx s)
  | 45 => m3 s
  | 48 => a20 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b29 (yIdx s)
  | 49 => m5 s + a46 (xIdx s) + b46 (yIdx s)
  | 50 => a58 (xIdx s) + b58 (yIdx s)
  | 51 => a53 (xIdx s) + b53 (yIdx s)
  | 54 => a51 (xIdx s) + b51 (yIdx s)
  | 55 => m8 s + a6 (xIdx s) + a14 (xIdx s) + a30 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b30 (yIdx s)
  | 56 => a61 (xIdx s) + b61 (yIdx s)
  | 57 => m10 s
  | 61 => m12 s
  | 62 => a21 (xIdx s) + a24 (xIdx s) + a36 (xIdx s) + a42 (xIdx s) + b21 (yIdx s) + b24 (yIdx s) + b36 (yIdx s) + b42 (yIdx s)
  | 63 => m14 s + a1 (xIdx s) + b1 (yIdx s)
  | _ => 0
private lemma link_ok : ∀ i s : Fin 64, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 556210 := by decide +kernel
private lemma b2_15_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 14 s1 = true → okP 44 s2 = true → m0 s1 + m1 s2 - 8 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 22 s1 = true → okP 45 s2 = true → m2 s1 + m3 s2 - 22 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_25_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 24 s1 = true → okP 49 s2 = true → m4 s1 + m5 s2 - 20 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_27_ok : ∀ s : Fin 64, okS s = true → okP 26 s = true → m6 s - 18 * ((X s + 7) ^ 2 + (Y s + (-7)) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_28_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 27 s1 = true → okP 55 s2 = true → m7 s1 + m8 s2 - 1 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ -8 := by decide +kernel
private lemma b2_29_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 28 s1 = true → okP 57 s2 = true → m9 s1 + m10 s2 - 28 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_31_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 30 s1 = true → okP 61 s2 = true → m11 s1 + m12 s2 - 30 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_32_ok : ∀ s1 s2 : Fin 64, s1 ≠ s2 → okS s1 = true → okS s2 = true → okP 31 s1 = true → okP 63 s2 = true → m13 s1 + m14 s2 - 3 * ((X s1 + X s2 + 0) ^ 2 + (Y s1 + Y s2 + 0) ^ 2) ≤ 92 := by decide +kernel
private lemma dpX_0_ok : (dpList sx0 0 1).getD 0 0 ≤ 2 := by decide +kernel
private lemma dpX_1_ok : (dpList sx1 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_2_ok : (dpList sx2 0 1).getD 0 0 ≤ 9 := by decide +kernel
private lemma dpX_3_ok : (dpList sx3 0 1).getD 0 0 ≤ 3876 := by decide +kernel
private lemma dpX_4_ok : (dpList sx4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_5_ok : (dpList sx5 0 1).getD 0 0 ≤ 1 := by decide +kernel
private lemma dpX_6_ok : (dpList sx6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_7_ok : (dpList sx7 0 1).getD 0 0 ≤ 34 := by decide +kernel
private lemma dpX_8_ok : (dpList sx8 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_9_ok : (dpList sx9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpX_10_ok : (dpList sx10 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_0_ok : (dpList sy0 0 1).getD 0 0 ≤ -762 := by decide +kernel
private lemma dpY_1_ok : (dpList sy1 0 1).getD 0 0 ≤ -384 := by decide +kernel
private lemma dpY_2_ok : (dpList sy2 0 1).getD 0 0 ≤ -2 := by decide +kernel
private lemma dpY_3_ok : (dpList sy3 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_4_ok : (dpList sy4 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_5_ok : (dpList sy5 0 1).getD 0 0 ≤ -6 := by decide +kernel
private lemma dpY_6_ok : (dpList sy6 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_7_ok : (dpList sy7 0 1).getD 0 0 ≤ -2285 := by decide +kernel
private lemma dpY_8_ok : (dpList sy8 0 1).getD 0 0 ≤ -6498 := by decide +kernel
private lemma dpY_9_ok : (dpList sy9 0 1).getD 0 0 ≤ 0 := by decide +kernel
private lemma dpY_10_ok : (dpList sy10 0 1).getD 0 0 ≤ 0 := by decide +kernel
set_option maxHeartbeats 800000 in
private theorem bound (q : Equiv.Perm (Fin 64)) (hq29 : q 29 = 63) (hq47 : q 47 = 7) (hq53 : q 53 = 56) (hq59 : q 59 = 0) : obj q ≤ 550468 := by
  let xq : Fin 64 → Fin 8 := fun i => xIdx (q i)
  let yq : Fin 64 → Fin 8 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 64, okI i = true → okS (q i) = true := by
    intro i hi; unfold okI at hi; unfold okS
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hi ⊢
    have hi_29 : i ≠ 29 := fun e => by subst e; simp at hi
    have hi_47 : i ≠ 47 := fun e => by subst e; simp at hi
    have hi_53 : i ≠ 53 := fun e => by subst e; simp at hi
    have hi_59 : i ≠ 59 := fun e => by subst e; simp at hi
    exact ⟨(fun e => hi_59 (q.injective (Fin.ext e |>.trans hq59.symm))), (fun e => hi_47 (q.injective (Fin.ext e |>.trans hq47.symm))), (fun e => hi_53 (q.injective (Fin.ext e |>.trans hq53.symm))), (fun e => hi_29 (q.injective (Fin.ext e |>.trans hq29.symm)))⟩
  have hokP : ∀ i : Fin 64, okP i (q i) = true := by
    intro _; rfl
  have hlink : ∀ i : Fin 64, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    by_cases hk53 : i = 53
    · subst hk53; rw [hq53]; decide +kernel
    by_cases hk59 : i = 59
    · subst hk59; rw [hq59]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk29 (Fin.ext e), fun e => hk47 (Fin.ext e), fun e => hk53 (Fin.ext e), fun e => hk59 (Fin.ext e)⟩
    exact link_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 64, W i * R (q i)) ≤ 556210 + ∑ i : Fin 64, Mtot i (q i) := by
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
  have h2d_25 : m4 (q 24) + m5 (q 49) - 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) ≤ 0 := by
    have hb := b2_25_ok (q 24) (q 49) (fun e => (by decide : (24 : Fin 64) ≠ 49) (q.injective e)) (hokS 24 (by decide)) (hokS 49 (by decide)) (hokP 24) (hokP 49)
    have hsx : Sx q 25 = X (q 24) + X (q 49) + 0 := by rw [Sx_25]; try ring
    have hsy : Sy q 25 = Y (q 24) + Y (q 49) + 0 := by rw [Sy_25]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_27 : m6 (q 26) - 18 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) ≤ 0 := by
    have hb := b2_27_ok (q 26) (hokS 26 (by decide)) (hokP 26)
    have hsx : Sx q 27 = X (q 26) + 7 := by rw [Sx_27, hq53, Xf_56]; try ring
    have hsy : Sy q 27 = Y (q 26) + (-7) := by rw [Sy_27, hq53, Yf_56]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_28 : m7 (q 27) + m8 (q 55) - 1 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) ≤ -8 := by
    have hb := b2_28_ok (q 27) (q 55) (fun e => (by decide : (27 : Fin 64) ≠ 55) (q.injective e)) (hokS 27 (by decide)) (hokS 55 (by decide)) (hokP 27) (hokP 55)
    have hsx : Sx q 28 = X (q 27) + X (q 55) + 0 := by rw [Sx_28]; try ring
    have hsy : Sy q 28 = Y (q 27) + Y (q 55) + 0 := by rw [Sy_28]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_29 : m9 (q 28) + m10 (q 57) - 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) ≤ 0 := by
    have hb := b2_29_ok (q 28) (q 57) (fun e => (by decide : (28 : Fin 64) ≠ 57) (q.injective e)) (hokS 28 (by decide)) (hokS 57 (by decide)) (hokP 28) (hokP 57)
    have hsx : Sx q 29 = X (q 28) + X (q 57) + 0 := by rw [Sx_29]; try ring
    have hsy : Sy q 29 = Y (q 28) + Y (q 57) + 0 := by rw [Sy_29]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_31 : m11 (q 30) + m12 (q 61) - 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) ≤ 0 := by
    have hb := b2_31_ok (q 30) (q 61) (fun e => (by decide : (30 : Fin 64) ≠ 61) (q.injective e)) (hokS 30 (by decide)) (hokS 61 (by decide)) (hokP 30) (hokP 61)
    have hsx : Sx q 31 = X (q 30) + X (q 61) + 0 := by rw [Sx_31]; try ring
    have hsy : Sy q 31 = Y (q 30) + Y (q 61) + 0 := by rw [Sy_31]; try ring
    rw [hsx, hsy]; exact hb
  have h2d_32 : m13 (q 31) + m14 (q 63) - 3 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) ≤ 92 := by
    have hb := b2_32_ok (q 31) (q 63) (fun e => (by decide : (31 : Fin 64) ≠ 63) (q.injective e)) (hokS 31 (by decide)) (hokS 63 (by decide)) (hokP 31) (hokP 63)
    have hsx : Sx q 32 = X (q 31) + X (q 63) + 0 := by rw [Sx_32]; try ring
    have hsy : Sy q 32 = Y (q 31) + Y (q 63) + 0 := by rw [Sy_32]; try ring
    rw [hsx, hsy]; exact hb
  have hcx_0 : (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39) + a6 (xq 55)) - (12 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx0 2 dpX_0_ok using 1
    simp only [sx0, chainVal, xq, xIdx_coord, Sx_32, Sx_16, Sx_8, hq47, Xf_7]; ring
  have hcx_1 : (a7 (xq 23) + a8 (xq 11) + a9 (xq 35) + a10 (xq 5) + a11 (xq 17) + a12 (xq 41)) - (8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, xq, xIdx_coord, Sx_24, Sx_12, Sx_6, hq29, hq47, hq53, hq59, Xf_63, Xf_7, Xf_56, Xf_0]; ring
  have hcx_2 : (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 41) + a17 (xq 6) + a18 (xq 20) + a19 (xq 34) + a20 (xq 48) + a21 (xq 62)) - (10 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList xq sx2 9 dpX_2_ok using 1
    simp only [sx2, chainVal, xq, xIdx_coord, Sx_28, Sx_14, Sx_7]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 41) + a24 (xq 62) + a25 (xq 6) + a26 (xq 13) + a27 (xq 27) + a28 (xq 34) + a29 (xq 48) + a30 (xq 55)) - (12 * Sx q 21 ^ 2) ≤ 3876 := by
    convert chainVal_zero_le_dpList xq sx3 3876 dpX_3_ok using 1
    simp only [sx3, chainVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_4 : (a31 (xq 17) + a32 (xq 35) + a33 (xq 8) + a34 (xq 26) + a35 (xq 44) + a36 (xq 62)) - (6 * Sx q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, xq, xIdx_coord, Sx_18, hq53, Xf_56]; ring
  have hcx_5 : (a37 (xq 26) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) - (6 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, xq, xIdx_coord, Sx_9, hq53, Xf_56]; ring
  have hcx_6 : (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, hq59, Xf_63, Xf_0]; ring
  have hcx_7 : (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList xq sx7 34 dpX_7_ok using 1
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
  have hcy_0 : (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39) + b6 (yq 55)) - (12 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -762 := by
    convert chainVal_zero_le_dpList yq sy0 (-762) dpY_0_ok using 1
    simp only [sy0, chainVal, yq, yIdx_coord, Sy_32, Sy_16, Sy_8, hq47, Yf_7]; ring
  have hcy_1 : (b7 (yq 23) + b8 (yq 11) + b9 (yq 35) + b10 (yq 5) + b11 (yq 17) + b12 (yq 41)) - (8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2) ≤ -384 := by
    convert chainVal_zero_le_dpList yq sy1 (-384) dpY_1_ok using 1
    simp only [sy1, chainVal, yq, yIdx_coord, Sy_24, Sy_12, Sy_6, hq29, hq47, hq53, hq59, Yf_63, Yf_7, Yf_56, Yf_0]; ring
  have hcy_2 : (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 41) + b17 (yq 6) + b18 (yq 20) + b19 (yq 34) + b20 (yq 48) + b21 (yq 62)) - (10 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2) ≤ -2 := by
    convert chainVal_zero_le_dpList yq sy2 (-2) dpY_2_ok using 1
    simp only [sy2, chainVal, yq, yIdx_coord, Sy_28, Sy_14, Sy_7]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 41) + b24 (yq 62) + b25 (yq 6) + b26 (yq 13) + b27 (yq 27) + b28 (yq 34) + b29 (yq 48) + b30 (yq 55)) - (12 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_4 : (b31 (yq 17) + b32 (yq 35) + b33 (yq 8) + b34 (yq 26) + b35 (yq 44) + b36 (yq 62)) - (6 * Sy q 18 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, yq, yIdx_coord, Sy_18, hq53, Yf_56]; ring
  have hcy_5 : (b37 (yq 26) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) - (6 * Sy q 9 ^ 2) ≤ -6 := by
    convert chainVal_zero_le_dpList yq sy5 (-6) dpY_5_ok using 1
    simp only [sy5, chainVal, yq, yIdx_coord, Sy_9, hq53, Yf_56]; ring
  have hcy_6 : (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, hq59, Yf_63, Yf_0]; ring
  have hcy_7 : (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -2285 := by
    convert chainVal_zero_le_dpList yq sy7 (-2285) dpY_7_ok using 1
    simp only [sy7, chainVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_8 : (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) - (12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2) ≤ -6498 := by
    convert chainVal_zero_le_dpList yq sy8 (-6498) dpY_8_ok using 1
    simp only [sy8, chainVal, yq, yIdx_coord, Sy_26, Sy_13]; ring
  have hcy_9 : (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) - (16 * Sy q 17 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy9 0 dpY_9_ok using 1
    simp only [sy9, chainVal, yq, yIdx_coord, Sy_17]; ring
  have hcy_10 : (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) - (18 * Sy q 19 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy10 0 dpY_10_ok using 1
    simp only [sy10, chainVal, yq, yIdx_coord, Sy_19]; ring
  have hz_30 : 8 * (Sx q 30 ^ 2 + Sy q 30 ^ 2) = 0 := by
    rw [Sx_30, Sy_30, hq29, hq59, Xf_63, Xf_0, Yf_63, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 64, Mtot i (q i)) = (m0 (q 14) + m1 (q 44)) + (m2 (q 22) + m3 (q 45)) + (m4 (q 24) + m5 (q 49)) + (m6 (q 26)) + (m7 (q 27) + m8 (q 55)) + (m9 (q 28) + m10 (q 57)) + (m11 (q 30) + m12 (q 61)) + (m13 (q 31) + m14 (q 63)) + (a0 (xq 31) + a1 (xq 63) + a2 (xq 15) + a3 (xq 7) + a4 (xq 23) + a5 (xq 39) + a6 (xq 55)) + (a7 (xq 23) + a8 (xq 11) + a9 (xq 35) + a10 (xq 5) + a11 (xq 17) + a12 (xq 41)) + (a13 (xq 27) + a14 (xq 55) + a15 (xq 13) + a16 (xq 41) + a17 (xq 6) + a18 (xq 20) + a19 (xq 34) + a20 (xq 48) + a21 (xq 62)) + (a22 (xq 20) + a23 (xq 41) + a24 (xq 62) + a25 (xq 6) + a26 (xq 13) + a27 (xq 27) + a28 (xq 34) + a29 (xq 48) + a30 (xq 55)) + (a31 (xq 17) + a32 (xq 35) + a33 (xq 8) + a34 (xq 26) + a35 (xq 44) + a36 (xq 62)) + (a37 (xq 26) + a38 (xq 8) + a39 (xq 17) + a40 (xq 35) + a41 (xq 44) + a42 (xq 62)) + (a43 (xq 19) + a44 (xq 39) + a45 (xq 9) + a46 (xq 49)) + (a47 (xq 21) + a48 (xq 43) + a49 (xq 10) + a50 (xq 32) + a51 (xq 54)) + (a52 (xq 25) + a53 (xq 51) + a54 (xq 12) + a55 (xq 38)) + (a56 (xq 16) + a57 (xq 33) + a58 (xq 50)) + (a59 (xq 18) + a60 (xq 37) + a61 (xq 56)) + (b0 (yq 31) + b1 (yq 63) + b2 (yq 15) + b3 (yq 7) + b4 (yq 23) + b5 (yq 39) + b6 (yq 55)) + (b7 (yq 23) + b8 (yq 11) + b9 (yq 35) + b10 (yq 5) + b11 (yq 17) + b12 (yq 41)) + (b13 (yq 27) + b14 (yq 55) + b15 (yq 13) + b16 (yq 41) + b17 (yq 6) + b18 (yq 20) + b19 (yq 34) + b20 (yq 48) + b21 (yq 62)) + (b22 (yq 20) + b23 (yq 41) + b24 (yq 62) + b25 (yq 6) + b26 (yq 13) + b27 (yq 27) + b28 (yq 34) + b29 (yq 48) + b30 (yq 55)) + (b31 (yq 17) + b32 (yq 35) + b33 (yq 8) + b34 (yq 26) + b35 (yq 44) + b36 (yq 62)) + (b37 (yq 26) + b38 (yq 8) + b39 (yq 17) + b40 (yq 35) + b41 (yq 44) + b42 (yq 62)) + (b43 (yq 19) + b44 (yq 39) + b45 (yq 9) + b46 (yq 49)) + (b47 (yq 21) + b48 (yq 43) + b49 (yq 10) + b50 (yq 32) + b51 (yq 54)) + (b52 (yq 25) + b53 (yq 51) + b54 (yq 12) + b55 (yq 38)) + (b56 (yq 16) + b57 (yq 33) + b58 (yq 50)) + (b59 (yq 18) + b60 (yq 37) + b61 (yq 56)) := by
    rw [sum_fin64]; change 0 + 0 + 0 + 0 + 0 + (a10 (xq 5) + b10 (yq 5)) + (a17 (xq 6) + a25 (xq 6) + b17 (yq 6) + b25 (yq 6)) + (a3 (xq 7) + b3 (yq 7)) + (a33 (xq 8) + a38 (xq 8) + b33 (yq 8) + b38 (yq 8)) + (a45 (xq 9) + b45 (yq 9)) + (a49 (xq 10) + b49 (yq 10)) + (a8 (xq 11) + b8 (yq 11)) + (a54 (xq 12) + b54 (yq 12)) + (a15 (xq 13) + a26 (xq 13) + b15 (yq 13) + b26 (yq 13)) + (m0 (q 14)) + (a2 (xq 15) + b2 (yq 15)) + (a56 (xq 16) + b56 (yq 16)) + (a11 (xq 17) + a31 (xq 17) + a39 (xq 17) + b11 (yq 17) + b31 (yq 17) + b39 (yq 17)) + (a59 (xq 18) + b59 (yq 18)) + (a43 (xq 19) + b43 (yq 19)) + (a18 (xq 20) + a22 (xq 20) + b18 (yq 20) + b22 (yq 20)) + (a47 (xq 21) + b47 (yq 21)) + (m2 (q 22)) + (a4 (xq 23) + a7 (xq 23) + b4 (yq 23) + b7 (yq 23)) + (m4 (q 24)) + (a52 (xq 25) + b52 (yq 25)) + (m6 (q 26) + a34 (xq 26) + a37 (xq 26) + b34 (yq 26) + b37 (yq 26)) + (m7 (q 27) + a13 (xq 27) + a27 (xq 27) + b13 (yq 27) + b27 (yq 27)) + (m9 (q 28)) + 0 + (m11 (q 30)) + (m13 (q 31) + a0 (xq 31) + b0 (yq 31)) + (a50 (xq 32) + b50 (yq 32)) + (a57 (xq 33) + b57 (yq 33)) + (a19 (xq 34) + a28 (xq 34) + b19 (yq 34) + b28 (yq 34)) + (a9 (xq 35) + a32 (xq 35) + a40 (xq 35) + b9 (yq 35) + b32 (yq 35) + b40 (yq 35)) + 0 + (a60 (xq 37) + b60 (yq 37)) + (a55 (xq 38) + b55 (yq 38)) + (a5 (xq 39) + a44 (xq 39) + b5 (yq 39) + b44 (yq 39)) + 0 + (a12 (xq 41) + a16 (xq 41) + a23 (xq 41) + b12 (yq 41) + b16 (yq 41) + b23 (yq 41)) + 0 + (a48 (xq 43) + b48 (yq 43)) + (m1 (q 44) + a35 (xq 44) + a41 (xq 44) + b35 (yq 44) + b41 (yq 44)) + (m3 (q 45)) + 0 + 0 + (a20 (xq 48) + a29 (xq 48) + b20 (yq 48) + b29 (yq 48)) + (m5 (q 49) + a46 (xq 49) + b46 (yq 49)) + (a58 (xq 50) + b58 (yq 50)) + (a53 (xq 51) + b53 (yq 51)) + 0 + 0 + (a51 (xq 54) + b51 (yq 54)) + (m8 (q 55) + a6 (xq 55) + a14 (xq 55) + a30 (xq 55) + b6 (yq 55) + b14 (yq 55) + b30 (yq 55)) + (a61 (xq 56) + b61 (yq 56)) + (m10 (q 57)) + 0 + 0 + 0 + (m12 (q 61)) + (a21 (xq 62) + a24 (xq 62) + a36 (xq 62) + a42 (xq 62) + b21 (yq 62) + b24 (yq 62) + b36 (yq 62) + b42 (yq 62)) + (m14 (q 63) + a1 (xq 63) + b1 (yq 63)) = _; abel
  have hd3 := d3_bound q
  have hbud : (8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * (Sx q 25 ^ 2 + Sy q 25 ^ 2) + 18 * (Sx q 27 ^ 2 + Sy q 27 ^ 2) + 1 * (Sx q 28 ^ 2 + Sy q 28 ^ 2) + 28 * (Sx q 29 ^ 2 + Sy q 29 ^ 2) + 30 * (Sx q 31 ^ 2 + Sy q 31 ^ 2) + 3 * (Sx q 32 ^ 2 + Sy q 32 ^ 2) + 12 * Sx q 32 ^ 2 + 8 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 8 * Sx q 24 ^ 2 + 4 * Sx q 12 ^ 2 + 2 * Sx q 6 ^ 2 + 10 * Sx q 28 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 18 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 12 * Sx q 26 ^ 2 + 12 * Sx q 13 ^ 2 + 16 * Sx q 17 ^ 2 + 18 * Sx q 19 ^ 2 + 12 * Sy q 32 ^ 2 + 8 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 8 * Sy q 24 ^ 2 + 4 * Sy q 12 ^ 2 + 2 * Sy q 6 ^ 2 + 10 * Sy q 28 ^ 2 + 6 * Sy q 14 ^ 2 + 6 * Sy q 7 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 18 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 12 * Sy q 26 ^ 2 + 12 * Sy q 13 ^ 2 + 16 * Sy q 17 ^ 2 + 18 * Sy q 19 ^ 2) + 4 ≤ 1 * ∑ d ∈ Icc 1 32, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc32_phi]
    rw [hz_30]
    linarith only [hd3, sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 5), sq_nonneg (Sy q 5), sq_nonneg (Sx q 28), sq_nonneg (Sy q 28), sq_nonneg (Sx q 32), sq_nonneg (Sy q 32)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_15, h2d_23, h2d_25, h2d_27, h2d_28, h2d_29, h2d_31, h2d_32, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcx_9, hcx_10, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8, hcy_9, hcy_10]
end L1

/-- Fourth corner carries label 24 (index 23). -/
def H1 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 23 = 56 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

/-- Fourth corner carries label 56 (index 55). -/
def H2 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 55 = 56 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

/-- Fourth corner carries label 36 (index 35). -/
def H3 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 35 = 56 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 q h59 h29 h47 hrest
  rcases hrest with h23 | h35 | h39 | h53 | h55
  · exact h1 q h59 h29 h47 h23
  · exact h3 q h59 h29 h47 h35
  · dsimp only; rw [obj_eq_target q]; exact L0.bound q h29 h39 h47 h59
  · dsimp only; rw [obj_eq_target q]; exact L1.bound q h29 h47 h53 h59
  · exact h2 q h59 h29 h47 h55

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
