import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: closes g 27 = (0, 4) via 4 coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

private def X (s : Fin 49) : ℤ := 2 * ((s.val / 7 : ℕ) : ℤ) - 6
private def Y (s : Fin 49) : ℤ := 2 * ((s.val % 7 : ℕ) : ℤ) - 6
private def R (s : Fin 49) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def xIdx (s : Fin 49) : Fin 7 := ⟨s.val / 7, by omega⟩
private def yIdx (s : Fin 49) : Fin 7 := ⟨s.val % 7, by omega⟩

private lemma xIdx_coord (s : Fin 49) : 2 * ((xIdx s).val : ℤ) - 6 = X s := rfl
private lemma yIdx_coord (s : Fin 49) : 2 * ((yIdx s).val : ℤ) - 6 = Y s := rfl

private def f7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7) : ℤ := match xi.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

private def f49 (r0 r1 r2 r3 r4 r5 r6 : Fin 7 → ℤ) (s : Fin 49) : ℤ :=
  match s.val / 7 with
  | 0 => r0 (yIdx s) | 1 => r1 (yIdx s) | 2 => r2 (yIdx s) | 3 => r3 (yIdx s)
  | 4 => r4 (yIdx s) | 5 => r5 (yIdx s) | _ => r6 (yIdx s)

private def W (i : Fin 49) : ℤ := match i.val with
  | 0 => 49 | 1 => 73 | 2 => 81 | 3 => 97 | 4 => 85 | 5 => 121 | 6 => 91 | 7 => 121 | 8 => 111 | 9 => 125 | 10 => 89 | 11 => 161 | 12 => 85 | 13 => 133 | 14 => 141 | 15 => 145 | 16 => 81 | 17 => 163 | 18 => 85 | 19 => 165 | 20 => 147 | 21 => 133 | 22 => 93 | 23 => 201 | 24 => 85 | 25 => 109 | 26 => 111 | 27 => 157 | 28 => 49 | 29 => 197 | 30 => 49 | 31 => 145 | 32 => 121 | 33 => 105 | 34 => 127 | 35 => 203 | 36 => 49 | 37 => 109 | 38 => 117 | 39 => 189 | 40 => 49 | 41 => 205 | 42 => 49 | 43 => 157 | 44 => 171 | 45 => 117 | 46 => 49 | 47 => 225
  | _ => 91

private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 24, phiFast d = (d.totient : ℤ) := by decide +kernel

private def Sx (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), X (q i)

private def Sy (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), Y (q i)

private def obj (q : Equiv.Perm (Fin 49)) : ℤ :=
  (∑ i : Fin 49, W i * R (q i)) - ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)

private lemma W_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  revert i; decide +kernel

set_option maxRecDepth 4000 in
private lemma sum_fin49 (f : Fin 49 → ℤ) : (∑ i : Fin 49, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  have hu : (univ : Finset (Fin 49)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_Icc24_phi (q : Equiv.Perm (Fin 49)) :
    (∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)) = 1 * (Sx q 1 ^ 2 + Sy q 1 ^ 2) + 1 * (Sx q 2 ^ 2 + Sy q 2 ^ 2) + 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) + 2 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) := by
  have hu : Icc 1 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_perm_eq (q : Equiv.Perm (Fin 49)) (V : Fin 49 → ℤ) :
    (∑ i : Fin 49, V (q i)) = ∑ s : Fin 49, V s :=
  Equiv.sum_comp q V

private lemma obj_eq_grid (g : Fin 49 → Fin 7 × Fin 7) (q : Equiv.Perm (Fin 49))
    (hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = obj q := by
  have hx : ∀ i : Fin 49, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) = X (q i) := by
    intro i; unfold X; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : (q i).val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) = Y (q i) := by
    intro i; unfold Y; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : (q i).val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have h1 : ∀ d ∈ Icc 1 24,
      (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
          ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
      (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * R (q i)) -
      phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    intro d hd
    simp only [hx, hy]
    rw [phiFast_eq d hd]
    unfold Sx Sy R
    have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
        (X (q i) ^ 2 + Y (q i) ^ 2)) =
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), (X (q i) ^ 2 + Y (q i) ^ 2)) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hsum]; ring
  change (∑ d ∈ Icc 1 24, _) = obj q
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  unfold obj
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, W_eq i]

private def stepVal (M : Fin 7 → ℤ) (xi : Fin 7) (pen : ℤ → ℤ) (s : ℤ) : ℤ :=
  M xi - pen s

private def chainVal (x : Fin 49 → Fin 7) : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℤ
  | [], _ => 0
  | (i, M, fd, pen) :: rest, s =>
    let s' := s + fd + (2 * ((x i).val : ℤ) - 6)
    stepVal M (x i) pen s' + chainVal x rest s'

private def max7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  max a0 (max a1 (max a2 (max a3 (max a4 (max a5 a6)))))

private lemma le_max7 (x a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7)
    (h : x ≤ match xi.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6) :
    x ≤ max7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold max7
  fin_cases xi <;> simp at h <;> omega

private def getL (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

private def stepCell (M : Fin 7 → ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (s' : ℤ) (off : ℤ) : ℤ :=
  let v (xi : Fin 7) := M xi - pen (s' + (2 * (xi.val : ℤ) - 6)) + getL nxt ((s' + (2 * (xi.val : ℤ) - 6) - off) / 2).toNat
  max7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

private def stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => stepCell M pen nxt (lo + fd) off :: stepList M fd pen nxt off (lo + 2) n

private lemma getL_stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) :
    ∀ n k, k < n → getL (stepList M fd pen nxt off lo n) k = stepCell M pen nxt (lo + 2 * (k : ℤ) + fd) off
  | 0, _, hk => by omega
  | n + 1, 0, _ => by simp [stepList, getL]
  | n + 1, k + 1, hk => by
    simp only [stepList, getL, List.getD_cons_succ]
    have ih := getL_stepList M fd pen nxt off (lo + 2) n k (by omega)
    unfold getL at ih; rw [ih]; congr 1; push_cast; ring

private def dpList : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℕ → List ℤ
  | [], _, cnt => List.replicate cnt 0
  | (_, M, fd, pen) :: rest, lo, cnt =>
    let off' := lo + fd - 6
    let nxt := dpList rest off' (cnt + 6)
    stepList M fd pen nxt off' lo cnt

private lemma dpList_bound (x : Fin 49 → Fin 7) :
    ∀ (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (lo : ℤ) (cnt : ℕ) (k : ℕ),
      k < cnt → chainVal x steps (lo + 2 * (k : ℤ)) ≤ getL (dpList steps lo cnt) k
  | [], lo, cnt, k, hk => by
    simp [chainVal, dpList, getL, List.getD_eq_getElem?_getD, hk]
  | (i, M, fd, pen) :: rest, lo, cnt, k, hk => by
    unfold dpList chainVal stepVal
    rw [getL_stepList M fd pen _ (lo + fd - 6) lo cnt k hk]
    set s' := lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6)
    have hk' : k + (x i).val < cnt + 6 := by have := (x i).isLt; omega
    have hs' : lo + fd - 6 + 2 * ((k + (x i).val : ℕ) : ℤ) = s' := by push_cast; ring
    have ih := dpList_bound x rest (lo + fd - 6) (cnt + 6) (k + (x i).val) hk'
    rw [hs'] at ih
    have hidx : ((lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat = k + (x i).val := by omega
    unfold stepCell
    refine le_max7 _ _ _ _ _ _ _ _ (x i) ?_
    have hstep : M (x i) - pen s' + chainVal x rest s' ≤
        M (x i) - pen s' + getL (dpList rest (lo + fd - 6) (cnt + 6)) (k + (x i).val) := by linarith
    have hxi : ∀ (c : Fin 7), x i = c →
        M (x i) - pen s' + chainVal x rest s' ≤
        M c - pen (lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6)) +
          getL (dpList rest (lo + fd - 6) (cnt + 6))
            ((lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat := by
      intro c hc; rw [← hc, hidx]; exact hstep
    have hcases : x i = 0 ∨ x i = 1 ∨ x i = 2 ∨ x i = 3 ∨ x i = 4 ∨ x i = 5 ∨ x i = 6 := by
      generalize x i = v; fin_cases v <;> simp
    rcases hcases with h | h | h | h | h | h | h <;> (have hr := hxi _ h; rw [h] at hr ⊢; exact hr)

private lemma chainVal_zero_le_dpList (x : Fin 49 → Fin 7)
    (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (B : ℤ)
    (hok : getL (dpList steps 0 1) 0 ≤ B) :
    chainVal x steps 0 ≤ B := by
  have h := dpList_bound x steps 0 1 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact le_trans h hok

private lemma labels_5 : univ.filter (fun j : Fin 49 => 5 ∣ j.val + 1) = {4, 9, 14, 19, 24, 29, 34, 39, 44} := by decide +kernel
private lemma Sx_5 (q : Equiv.Perm (Fin 49)) : Sx q 5 = X (q 4) + X (q 9) + X (q 14) + X (q 19) + X (q 24) + X (q 29) + X (q 34) + X (q 39) + X (q 44) := by
  unfold Sx; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_5 (q : Equiv.Perm (Fin 49)) : Sy q 5 = Y (q 4) + Y (q 9) + Y (q 14) + Y (q 19) + Y (q 24) + Y (q 29) + Y (q 34) + Y (q 39) + Y (q 44) := by
  unfold Sy; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_6 : univ.filter (fun j : Fin 49 => 6 ∣ j.val + 1) = {5, 11, 17, 23, 29, 35, 41, 47} := by decide +kernel
private lemma Sx_6 (q : Equiv.Perm (Fin 49)) : Sx q 6 = X (q 5) + X (q 11) + X (q 17) + X (q 23) + X (q 29) + X (q 35) + X (q 41) + X (q 47) := by
  unfold Sx; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_6 (q : Equiv.Perm (Fin 49)) : Sy q 6 = Y (q 5) + Y (q 11) + Y (q 17) + Y (q 23) + Y (q 29) + Y (q 35) + Y (q 41) + Y (q 47) := by
  unfold Sy; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_7 : univ.filter (fun j : Fin 49 => 7 ∣ j.val + 1) = {6, 13, 20, 27, 34, 41, 48} := by decide +kernel
private lemma Sx_7 (q : Equiv.Perm (Fin 49)) : Sx q 7 = X (q 6) + X (q 13) + X (q 20) + X (q 27) + X (q 34) + X (q 41) + X (q 48) := by
  unfold Sx; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_7 (q : Equiv.Perm (Fin 49)) : Sy q 7 = Y (q 6) + Y (q 13) + Y (q 20) + Y (q 27) + Y (q 34) + Y (q 41) + Y (q 48) := by
  unfold Sy; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_8 : univ.filter (fun j : Fin 49 => 8 ∣ j.val + 1) = {7, 15, 23, 31, 39, 47} := by decide +kernel
private lemma Sx_8 (q : Equiv.Perm (Fin 49)) : Sx q 8 = X (q 7) + X (q 15) + X (q 23) + X (q 31) + X (q 39) + X (q 47) := by
  unfold Sx; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_8 (q : Equiv.Perm (Fin 49)) : Sy q 8 = Y (q 7) + Y (q 15) + Y (q 23) + Y (q 31) + Y (q 39) + Y (q 47) := by
  unfold Sy; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_9 : univ.filter (fun j : Fin 49 => 9 ∣ j.val + 1) = {8, 17, 26, 35, 44} := by decide +kernel
private lemma Sx_9 (q : Equiv.Perm (Fin 49)) : Sx q 9 = X (q 8) + X (q 17) + X (q 26) + X (q 35) + X (q 44) := by
  unfold Sx; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_9 (q : Equiv.Perm (Fin 49)) : Sy q 9 = Y (q 8) + Y (q 17) + Y (q 26) + Y (q 35) + Y (q 44) := by
  unfold Sy; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_10 : univ.filter (fun j : Fin 49 => 10 ∣ j.val + 1) = {9, 19, 29, 39} := by decide +kernel
private lemma Sx_10 (q : Equiv.Perm (Fin 49)) : Sx q 10 = X (q 9) + X (q 19) + X (q 29) + X (q 39) := by
  unfold Sx; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_10 (q : Equiv.Perm (Fin 49)) : Sy q 10 = Y (q 9) + Y (q 19) + Y (q 29) + Y (q 39) := by
  unfold Sy; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_11 : univ.filter (fun j : Fin 49 => 11 ∣ j.val + 1) = {10, 21, 32, 43} := by decide +kernel
private lemma Sx_11 (q : Equiv.Perm (Fin 49)) : Sx q 11 = X (q 10) + X (q 21) + X (q 32) + X (q 43) := by
  unfold Sx; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_11 (q : Equiv.Perm (Fin 49)) : Sy q 11 = Y (q 10) + Y (q 21) + Y (q 32) + Y (q 43) := by
  unfold Sy; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_12 : univ.filter (fun j : Fin 49 => 12 ∣ j.val + 1) = {11, 23, 35, 47} := by decide +kernel
private lemma Sx_12 (q : Equiv.Perm (Fin 49)) : Sx q 12 = X (q 11) + X (q 23) + X (q 35) + X (q 47) := by
  unfold Sx; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_12 (q : Equiv.Perm (Fin 49)) : Sy q 12 = Y (q 11) + Y (q 23) + Y (q 35) + Y (q 47) := by
  unfold Sy; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_13 : univ.filter (fun j : Fin 49 => 13 ∣ j.val + 1) = {12, 25, 38} := by decide +kernel
private lemma Sx_13 (q : Equiv.Perm (Fin 49)) : Sx q 13 = X (q 12) + X (q 25) + X (q 38) := by
  unfold Sx; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_13 (q : Equiv.Perm (Fin 49)) : Sy q 13 = Y (q 12) + Y (q 25) + Y (q 38) := by
  unfold Sy; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_14 : univ.filter (fun j : Fin 49 => 14 ∣ j.val + 1) = {13, 27, 41} := by decide +kernel
private lemma Sx_14 (q : Equiv.Perm (Fin 49)) : Sx q 14 = X (q 13) + X (q 27) + X (q 41) := by
  unfold Sx; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_14 (q : Equiv.Perm (Fin 49)) : Sy q 14 = Y (q 13) + Y (q 27) + Y (q 41) := by
  unfold Sy; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_15 : univ.filter (fun j : Fin 49 => 15 ∣ j.val + 1) = {14, 29, 44} := by decide +kernel
private lemma Sx_15 (q : Equiv.Perm (Fin 49)) : Sx q 15 = X (q 14) + X (q 29) + X (q 44) := by
  unfold Sx; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_15 (q : Equiv.Perm (Fin 49)) : Sy q 15 = Y (q 14) + Y (q 29) + Y (q 44) := by
  unfold Sy; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_16 : univ.filter (fun j : Fin 49 => 16 ∣ j.val + 1) = {15, 31, 47} := by decide +kernel
private lemma Sx_16 (q : Equiv.Perm (Fin 49)) : Sx q 16 = X (q 15) + X (q 31) + X (q 47) := by
  unfold Sx; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_16 (q : Equiv.Perm (Fin 49)) : Sy q 16 = Y (q 15) + Y (q 31) + Y (q 47) := by
  unfold Sy; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_17 : univ.filter (fun j : Fin 49 => 17 ∣ j.val + 1) = {16, 33} := by decide +kernel
private lemma Sx_17 (q : Equiv.Perm (Fin 49)) : Sx q 17 = X (q 16) + X (q 33) := by
  unfold Sx; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_17 (q : Equiv.Perm (Fin 49)) : Sy q 17 = Y (q 16) + Y (q 33) := by
  unfold Sy; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_18 : univ.filter (fun j : Fin 49 => 18 ∣ j.val + 1) = {17, 35} := by decide +kernel
private lemma Sx_18 (q : Equiv.Perm (Fin 49)) : Sx q 18 = X (q 17) + X (q 35) := by
  unfold Sx; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_18 (q : Equiv.Perm (Fin 49)) : Sy q 18 = Y (q 17) + Y (q 35) := by
  unfold Sy; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_19 : univ.filter (fun j : Fin 49 => 19 ∣ j.val + 1) = {18, 37} := by decide +kernel
private lemma Sx_19 (q : Equiv.Perm (Fin 49)) : Sx q 19 = X (q 18) + X (q 37) := by
  unfold Sx; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_19 (q : Equiv.Perm (Fin 49)) : Sy q 19 = Y (q 18) + Y (q 37) := by
  unfold Sy; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_20 : univ.filter (fun j : Fin 49 => 20 ∣ j.val + 1) = {19, 39} := by decide +kernel
private lemma Sx_20 (q : Equiv.Perm (Fin 49)) : Sx q 20 = X (q 19) + X (q 39) := by
  unfold Sx; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_20 (q : Equiv.Perm (Fin 49)) : Sy q 20 = Y (q 19) + Y (q 39) := by
  unfold Sy; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_21 : univ.filter (fun j : Fin 49 => 21 ∣ j.val + 1) = {20, 41} := by decide +kernel
private lemma Sx_21 (q : Equiv.Perm (Fin 49)) : Sx q 21 = X (q 20) + X (q 41) := by
  unfold Sx; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_21 (q : Equiv.Perm (Fin 49)) : Sy q 21 = Y (q 20) + Y (q 41) := by
  unfold Sy; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_22 : univ.filter (fun j : Fin 49 => 22 ∣ j.val + 1) = {21, 43} := by decide +kernel
private lemma Sx_22 (q : Equiv.Perm (Fin 49)) : Sx q 22 = X (q 21) + X (q 43) := by
  unfold Sx; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_22 (q : Equiv.Perm (Fin 49)) : Sy q 22 = Y (q 21) + Y (q 43) := by
  unfold Sy; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_23 : univ.filter (fun j : Fin 49 => 23 ∣ j.val + 1) = {22, 45} := by decide +kernel
private lemma Sx_23 (q : Equiv.Perm (Fin 49)) : Sx q 23 = X (q 22) + X (q 45) := by
  unfold Sx; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_23 (q : Equiv.Perm (Fin 49)) : Sy q 23 = Y (q 22) + Y (q 45) := by
  unfold Sy; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_24 : univ.filter (fun j : Fin 49 => 24 ∣ j.val + 1) = {23, 47} := by decide +kernel
private lemma Sx_24 (q : Equiv.Perm (Fin 49)) : Sx q 24 = X (q 23) + X (q 47) := by
  unfold Sx; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_24 (q : Equiv.Perm (Fin 49)) : Sy q 24 = Y (q 23) + Y (q 47) := by
  unfold Sy; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Xf_0 : X 0 = -6 := by decide
private lemma Yf_0 : Y 0 = -6 := by decide
private lemma Xf_1 : X 1 = -6 := by decide
private lemma Yf_1 : Y 1 = -4 := by decide
private lemma Xf_2 : X 2 = -6 := by decide
private lemma Yf_2 : Y 2 = -2 := by decide
private lemma Xf_3 : X 3 = -6 := by decide
private lemma Yf_3 : Y 3 = 0 := by decide
private lemma Xf_4 : X 4 = -6 := by decide
private lemma Yf_4 : Y 4 = 2 := by decide
private lemma Xf_5 : X 5 = -6 := by decide
private lemma Yf_5 : Y 5 = 4 := by decide
private lemma Xf_6 : X 6 = -6 := by decide
private lemma Yf_6 : Y 6 = 6 := by decide
private lemma Xf_7 : X 7 = -4 := by decide
private lemma Yf_7 : Y 7 = -6 := by decide
private lemma Xf_8 : X 8 = -4 := by decide
private lemma Yf_8 : Y 8 = -4 := by decide
private lemma Xf_9 : X 9 = -4 := by decide
private lemma Yf_9 : Y 9 = -2 := by decide
private lemma Xf_10 : X 10 = -4 := by decide
private lemma Yf_10 : Y 10 = 0 := by decide
private lemma Xf_11 : X 11 = -4 := by decide
private lemma Yf_11 : Y 11 = 2 := by decide
private lemma Xf_12 : X 12 = -4 := by decide
private lemma Yf_12 : Y 12 = 4 := by decide
private lemma Xf_13 : X 13 = -4 := by decide
private lemma Yf_13 : Y 13 = 6 := by decide
private lemma Xf_14 : X 14 = -2 := by decide
private lemma Yf_14 : Y 14 = -6 := by decide
private lemma Xf_15 : X 15 = -2 := by decide
private lemma Yf_15 : Y 15 = -4 := by decide
private lemma Xf_16 : X 16 = -2 := by decide
private lemma Yf_16 : Y 16 = -2 := by decide
private lemma Xf_17 : X 17 = -2 := by decide
private lemma Yf_17 : Y 17 = 0 := by decide
private lemma Xf_18 : X 18 = -2 := by decide
private lemma Yf_18 : Y 18 = 2 := by decide
private lemma Xf_19 : X 19 = -2 := by decide
private lemma Yf_19 : Y 19 = 4 := by decide
private lemma Xf_20 : X 20 = -2 := by decide
private lemma Yf_20 : Y 20 = 6 := by decide
private lemma Xf_21 : X 21 = 0 := by decide
private lemma Yf_21 : Y 21 = -6 := by decide
private lemma Xf_22 : X 22 = 0 := by decide
private lemma Yf_22 : Y 22 = -4 := by decide
private lemma Xf_23 : X 23 = 0 := by decide
private lemma Yf_23 : Y 23 = -2 := by decide
private lemma Xf_24 : X 24 = 0 := by decide
private lemma Yf_24 : Y 24 = 0 := by decide
private lemma Xf_25 : X 25 = 0 := by decide
private lemma Yf_25 : Y 25 = 2 := by decide
private lemma Xf_26 : X 26 = 0 := by decide
private lemma Yf_26 : Y 26 = 4 := by decide
private lemma Xf_27 : X 27 = 0 := by decide
private lemma Yf_27 : Y 27 = 6 := by decide
private lemma Xf_28 : X 28 = 2 := by decide
private lemma Yf_28 : Y 28 = -6 := by decide
private lemma Xf_29 : X 29 = 2 := by decide
private lemma Yf_29 : Y 29 = -4 := by decide
private lemma Xf_30 : X 30 = 2 := by decide
private lemma Yf_30 : Y 30 = -2 := by decide
private lemma Xf_31 : X 31 = 2 := by decide
private lemma Yf_31 : Y 31 = 0 := by decide
private lemma Xf_32 : X 32 = 2 := by decide
private lemma Yf_32 : Y 32 = 2 := by decide
private lemma Xf_33 : X 33 = 2 := by decide
private lemma Yf_33 : Y 33 = 4 := by decide
private lemma Xf_34 : X 34 = 2 := by decide
private lemma Yf_34 : Y 34 = 6 := by decide
private lemma Xf_35 : X 35 = 4 := by decide
private lemma Yf_35 : Y 35 = -6 := by decide
private lemma Xf_36 : X 36 = 4 := by decide
private lemma Yf_36 : Y 36 = -4 := by decide
private lemma Xf_37 : X 37 = 4 := by decide
private lemma Yf_37 : Y 37 = -2 := by decide
private lemma Xf_38 : X 38 = 4 := by decide
private lemma Yf_38 : Y 38 = 0 := by decide
private lemma Xf_39 : X 39 = 4 := by decide
private lemma Yf_39 : Y 39 = 2 := by decide
private lemma Xf_40 : X 40 = 4 := by decide
private lemma Yf_40 : Y 40 = 4 := by decide
private lemma Xf_41 : X 41 = 4 := by decide
private lemma Yf_41 : Y 41 = 6 := by decide
private lemma Xf_42 : X 42 = 6 := by decide
private lemma Yf_42 : Y 42 = -6 := by decide
private lemma Xf_43 : X 43 = 6 := by decide
private lemma Yf_43 : Y 43 = -4 := by decide
private lemma Xf_44 : X 44 = 6 := by decide
private lemma Yf_44 : Y 44 = -2 := by decide
private lemma Xf_45 : X 45 = 6 := by decide
private lemma Yf_45 : Y 45 = 0 := by decide
private lemma Xf_46 : X 46 = 6 := by decide
private lemma Yf_46 : Y 46 = 2 := by decide
private lemma Xf_47 : X 47 = 6 := by decide
private lemma Yf_47 : Y 47 = 4 := by decide
private lemma Xf_48 : X 48 = 6 := by decide
private lemma Yf_48 : Y 48 = 6 := by decide

namespace L0
private def U : Fin 49 → ℤ := f49 (f7 (-641578) (-592426) (-576042) (-506182) (-556585) 0 1) (f7 (-344844) (-436095) 1 (-503405) 2143232 1 0) (f7 1 1 (-576041) 2169856 (-571945) 2196480 0) (f7 1 (-553741) 3704832 0 (-440418) (-428813) 1607680) (f7 (-641578) (-741997) (-641578) (-115241) (-340294) (-481606) 1300480) (f7 3741696 (-641578) (-444742) (-382392) 2515968 (-641578) 3778560) (f7 (-641578) 1 2276352 (-372607) (-641578) 4147200 (-541226))
private def V : Fin 49 → ℤ := f49 (f7 0 0 1571597 1451789 0 2099185 0) (f7 2026215 1331981 1002822 919878 1005553 1338998 2075291) (f7 0 1003505 741930 691754 741930 1002822 1592987) (f7 1453155 907818 691754 641578 691754 912141 1457478) (f7 1596477 1007146 741930 691754 741930 1006463 1594353) (f7 0 1339263 1004415 911231 1007146 1335622 0) (f7 0 0 1588209 1452017 1589529 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-332557) (-336653) 0 (-488433) 0) (f7 (-415463) (-340749) (-383302) (-424262) (-386033) (-347766) (-349814)) (f7 0 (-383985) (-494122) (-567850) (-494122) (-383302) (-353947)) (f7 (-338019) (-412202) (-567850) (-641578) (-567850) (-416525) (-342342)) (f7 (-357437) (-387626) (-494122) (-567850) (-494122) (-386943) (-355313)) (f7 0 (-348031) (-384895) (-415615) (-387626) (-344390) 0) (f7 0 0 (-349169) (-336881) (-350489) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 368246 358006 0 349814 0) (f7 403062 384630 370294 360054 353910 351862 344845) (f7 0 390774 376438 366198 360054 357133 346893) (f7 419446 401014 386678 376438 370294 363277 353037) (f7 433782 415350 401014 390774 384630 373517 363277) (f7 0 433782 419446 409206 402189 387853 0) (f7 0 0 441974 431734 420621 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1138 7282 0 36864 0) (f7 (-112488) 13426 7282 6144 12288 30720 61440) (f7 0 12288 6144 0 6144 24576 (-20252)) (f7 12288 6144 (-141995) (-205483) 0 30720 61440) (f7 6144 0 (-6144) 0 0 (-2048) (-21618)) (f7 0 6144 0 6144 24576 55296 0) (f7 0 0 18432 24576 43008 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-6144) 0 0 24576 0) (f7 (-119770) 6144 0 (-6144) 0 18432 (-168846)) (f7 0 0 (-6144) (-12288) (-85788) 12288 (-27534)) (f7 0 (-6144) (-12288) (-212764) 0 18432 49152) (f7 (-6144) (-7282) (-85788) (-149276) 11150 36864 (-28900)) (f7 0 (-1138) (-7282) (-1138) 17294 48014 0) (f7 0 0 11150 17294 35726 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-846704) (-850800) 0 (-670917) 0) (f7 (-916070) (-863543) (-920091) (-961051) (-914629) (-859978) (-675582)) (f7 0 (-921228) (-1045360) (-1119088) (-1037168) (-909964) (-861836)) (f7 (-859333) (-955703) (-1125346) (-1199074) (-1117154) (-949445) (-856489)) (f7 (-876817) (-929193) (-1049683) (-1123411) (-1041491) (-917929) (-867525)) (f7 0 (-879472) (-930331) (-961051) (-924869) (-865250) 0) (f7 0 0 (-876286) (-863998) (-869414) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 794366 814846 0 880382 0) (f7 741118 745214 757502 777982 806654 838853 875717) (f7 0 716542 728830 749310 773317 801989 838853) (f7 691966 696062 708350 724165 744645 773317 810181) (f7 679678 683774 691397 703685 724165 752837 789701) (f7 0 675013 679109 691397 711877 740549 0) (f7 0 0 675013 687301 707781 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-132763) (-163483) 0 (-188059) 0) (f7 (-65179) (-120475) (-163483) (-194203) (-212635) (-218779) (-212635)) (f7 0 (-138907) (-181915) (-212635) (-231067) (-237211) (-231067)) (f7 (-89755) (-145051) (-188059) (-218779) (-237211) (-243355) (-237211)) (f7 (-83611) (-138907) (-181915) (-212635) (-231067) (-237211) (-231067)) (f7 0 (-120475) (-163483) (-194203) (-212635) (-218779) 0) (f7 0 0 (-132763) (-163483) (-181915) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-193862) (-109780) 0 (-74585) 0) (f7 (-140576) (-199627) (-349169) (-301951) (-491353) (-163332) (-74585)) (f7 0 (-140576) (-357702) (-343252) (-497156) (-96582) (-80084)) (f7 (-149375) (-357323) (-619960) (-605510) (-759414) (-318335) (-257009)) (f7 (-150475) (-314429) (-527914) (-513464) (-667367) (-270435) (-251661)) (f7 0 (-215556) (-359409) (-301951) (-501593) (-168603) 0) (f7 0 0 (-223444) (-122979) (-364218) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-45094) (-35195) 0 0 0) (f7 (-65991) (-60492) (-52793) (-42894) (-30796) (-16498) 0) (f7 0 (-65991) (-58292) (-48393) (-36295) (-21997) (-5499)) (f7 (-74790) (-69291) (-61592) (-51693) (-39595) (-25297) (-8799)) (f7 (-75890) (-70391) (-62692) (-52793) (-40695) (-26396) (-9899)) (f7 0 (-69291) (-61592) (-51693) (-39595) (-25297) 0) (f7 0 0 (-58292) (-48393) (-36295) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 107042 (-7418) 0 46831 0) (f7 79098 120422 73591 (-212309) 20070 13380 20070) (f7 0 (-153008) (-337283) (-433857) 0 (-6690) 0) (f7 80600 47150 (-429989) 13380 (-6690) (-204026) (-6690)) (f7 60530 27079 7009 319 0 (-6690) 0) (f7 0 20389 319 (-6372) 319 (-6372) 0) (f7 0 0 7009 319 7009 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 106724 73273 0 18978 0) (f7 160563 120104 (-148821) 39822 (-150232) (-38647) 19752) (f7 0 80282 (-337601) 19752 (-319) (-152144) (-319)) (f7 (-2367) (-199839) 26761 (-526199) (-7009) (-13699) (-7009)) (f7 60211 26761 6690 0 (-319) (-7009) (-319)) (f7 0 (-36682) 0 (-6690) 0 (-6690) 0) (f7 0 0 6690 0 6690 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 4324 (-129252) 0 (-14791) 0) (f7 (-12743) (-92388) (-12060) (-455) (-14791) (-2503) (-420978)) (f7 0 (-12743) 0 (-16384) 0 (-12060) (-187506)) (f7 (-12743) 0 16384 0 (-16384) (-3868) (-20252)) (f7 0 (-16384) 0 16384 0 (-15701) (-188871)) (f7 0 (-30037) (-13653) 0 (-16384) (-9785) 0) (f7 0 0 (-30037) (-129479) (-32768) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 32768 16384 0 46421 0) (f7 (-146849) 9785 16384 0 13653 30037 16384) (f7 0 15701 0 (-16384) 0 16384 0) (f7 20252 3868 16384 (-159972) (-102628) 0 12743) (f7 28444 12060 0 16384 (-45284) 12743 29127) (f7 0 2503 14791 455 12060 28444 0) (f7 0 0 31175 12060 (-4324) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-129252) 1593 0 4324 0) (f7 (-322750) (-14108) 4324 20025 1593 (-14108) (-371826)) (f7 0 3641 4096 36864 20025 4324 (-150642)) (f7 (-97849) 18432 36864 18432 35044 16612 683) (f7 18432 0 18432 0 18432 683 19115) (f7 0 (-15701) 2731 18432 0 (-17749) 0) (f7 0 0 (-145863) 0 (-18432) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 18432 0 0 34133 0) (f7 (-130465) 17749 0 (-18432) (-2731) 15701 0) (f7 0 (-683) (-18432) 0 (-18432) 0 (-18432)) (f7 (-683) (-16612) (-35044) (-18432) (-36864) (-18432) 0) (f7 14108 (-4324) (-20025) (-36864) (-18432) (-3641) 14791) (f7 0 14108 (-1593) (-20025) (-4324) 14108 0) (f7 0 0 14108 (-1593) 14108 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-207095) (-207095) 0 (-207095) 0) (f7 (-207095) (-207095) (-207095) (-207095) (-207095) (-207095) (-207095)) (f7 0 (-207095) (-207095) (-207095) (-207095) (-207095) (-207095)) (f7 (-207095) (-207095) (-207095) (-207095) (-207095) (-207095) (-207095)) (f7 (-207095) (-207095) (-207095) (-207095) (-207095) (-207095) (-207095)) (f7 0 (-207095) (-207095) (-207095) (-207095) (-207095) 0) (f7 0 0 (-207095) (-207095) (-207095) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 14791 (-7737) 0 30720 0) (f7 (-234458) 4551 27079 14791 30720 8192 (-283534)) (f7 0 27079 4551 27079 53248 30720 22528) (f7 6599 29127 27079 0 (-42780) 22528 0) (f7 2958 25486 48014 45966 23438 23438 (-88292)) (f7 0 2958 25486 23438 23438 910 0) (f7 0 0 2958 910 910 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 (-910) (-910) 0 19570 0) (f7 (-96104) (-910) (-23438) (-23438) (-25486) (-2958) 19570) (f7 0 (-23438) (-23438) (-199339) (-48014) (-25486) (-2958)) (f7 0 (-22528) (-199339) (-268971) (-199339) (-29127) (-6599)) (f7 (-22528) (-30720) (-53248) (-199339) (-4551) (-27079) (-23666)) (f7 0 (-8192) (-30720) (-14791) (-27079) (-4551) 0) (f7 0 0 (-8192) 7737 (-14791) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-108051) (-113649) (-109416) (-115014) (-110782) (-116379) (-112147)
private def a1 : Fin 7 → ℤ := f7 (-72681) 2731 6963 683 5598 0 4233
private def a2 : Fin 7 → ℤ := f7 13380 4096 (-24713) 2731 (-1365) 2731 9284
private def b0 : Fin 7 → ℤ := f7 (-61425) 1320 1729 0 410 819 1229
private def b1 : Fin 7 → ℤ := f7 91 501 910 (-819) (-410) 0 410
private def b2 : Fin 7 → ℤ := f7 4096 0 (-1092) (-1320) 2776 (-2276) 15610
private def a3 : Fin 7 → ℤ := f7 (-12288) 0 36864 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-634979) (-541226) (-541226) (-541226) (-541226) (-541226) (-541226)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 (-125937) (-128667) (-128667) (-131398) (-125254) (-119110) (-112966)
private def b4 : Fin 7 → ℤ := f7 (-6144) 0 (-2731) (-2731) (-5461) 683 6827
private def b5 : Fin 7 → ℤ := f7 (-12971) (-6827) (-9557) (-9557) (-12288) (-6144) 0
private def b6 : Fin 7 → ℤ := f7 (-683) 5461 2731 2731 0 6144 0
private def a7 : Fin 7 → ℤ := f7 12288 6144 0 5461 (-683) (-6827) (-12971)
private def a8 : Fin 7 → ℤ := f7 24576 18432 12288 6144 0 5461 (-683)
private def a9 : Fin 7 → ℤ := f7 (-10923) (-5461) (-11605) (-66901) (-109909) (-140629) (-159061)
private def a10 : Fin 7 → ℤ := f7 19115 12971 6827 683 (-5461) 0 (-18432)
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 (-73273) 0 0 0 0 0 (-90567)
private def b9 : Fin 7 → ℤ := f7 (-73273) (-73273) (-73273) (-73273) (-73273) 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 1130 448 (-235) (-18667) (-18667)
private def a12 : Fin 7 → ℤ := f7 40512 40512 22080 21398 20715 20715 21845
private def a13 : Fin 7 → ℤ := f7 (-21845) (-30037) (-25259) (-20708) (-28900) (-21390) (-31630)
private def a14 : Fin 7 → ℤ := f7 9785 (-455) (-19797) (-1138) (-20556) (-4779) 0
private def b11 : Fin 7 → ℤ := f7 5541 3694 1847 0 (-1847) (-20325) (-25103)
private def b12 : Fin 7 → ℤ := f7 23256 4779 0 (-1847) (-3694) (-5541) (-7388)
private def b13 : Fin 7 → ℤ := f7 (-24622) (-19160) (-13699) (-21891) (-16430) (-18478) (-21891)
private def b14 : Fin 7 → ℤ := f7 3413 0 (-2048) 3413 (-10194) 683 6144
private def a15 : Fin 7 → ℤ := f7 (-10809) (-8647) (-172373) (-4324) (-2162) 0 2162
private def a16 : Fin 7 → ℤ := f7 (-2162) 0 2162 4324 6485 8647 10809
private def a17 : Fin 7 → ℤ := f7 (-4324) (-2162) 0 2162 4324 6485 8647
private def a18 : Fin 7 → ℤ := f7 551011 553172 555334 557496 559658 561819 563981
private def a19 : Fin 7 → ℤ := f7 (-588785) (-568305) (-566143) (-563981) (-561819) (-559658) (-665243)
private def b15 : Fin 7 → ℤ := f7 0 31365 76914 (-31744) 216367 (-11947) 103310
private def b16 : Fin 7 → ℤ := f7 (-202107) (-179124) (-147759) (-102210) (-42477) 37243 68608
private def b17 : Fin 7 → ℤ := f7 (-683) (-4779) (-8875) (-12971) (-11264) (-9557) (-13653)
private def b18 : Fin 7 → ℤ := f7 683 2389 4096 0 (-4096) (-8192) (-6485)
private def b19 : Fin 7 → ℤ := f7 (-40732) 4324 683 (-3413) (-1707) 0 (-4096)
private def a20 : Fin 7 → ℤ := f7 (-566484) (-565574) (-566939) (-563299) (-567850) (-562161) (-566712)
private def a21 : Fin 7 → ℤ := f7 (-2276) 1365 0 910 (-3641) 2048 (-2503)
private def a22 : Fin 7 → ℤ := f7 4551 0 910 (-455) (-11605) 683 4324
private def b20 : Fin 7 → ℤ := f7 (-106496) 3641 0 (-910) 0 (-683) (-1593)
private def b21 : Fin 7 → ℤ := f7 (-910) 0 (-3641) (-4551) (-5234) (-4324) (-5234)
private def b22 : Fin 7 → ℤ := f7 7964 8875 5234 4324 3641 4551 3641
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a17 (xIdx s) + b17 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a18 (xIdx s) + b18 (yIdx s)
  | 10 => a13 (xIdx s) + b13 (yIdx s)
  | 12 => a20 (xIdx s) + b20 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a7 (xIdx s) + b5 (yIdx s) + b7 (yIdx s)
  | 14 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => a3 (xIdx s) + a9 (xIdx s) + b3 (yIdx s) + b9 (yIdx s)
  | 21 => m15 s + a11 (xIdx s) + b11 (yIdx s)
  | 22 => m17 s
  | 24 => a19 (xIdx s) + b19 (yIdx s)
  | 25 => a21 (xIdx s) + b21 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a16 (xIdx s) + b16 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a14 (xIdx s) + b14 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a22 (xIdx s) + b22 (yIdx s)
  | 43 => m16 s + a12 (xIdx s) + b12 (yIdx s)
  | 45 => m18 s
  | 48 => a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 14 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 256 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 512 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 1536 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1536 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -243355 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 274 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -154593 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 1672 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -6637 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 4096 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 4608 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -207095 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 5632 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 375 * s ^ 2), (7, a2, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -108034 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 3072 * s ^ 2), (6, a4, (-8), fun _ => 0), (13, a5, 0, fun _ => 0), (48, a6, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -553514 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a7, 0, fun _ => 0), (6, a8, (-2), fun _ => 0), (20, a9, 0, fun _ => 0), (48, a10, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a11, 0, fun _ => 0), (43, a12, 0, fun s => 2560 * s ^ 2), (10, a13, 0, fun _ => 0), (32, a14, 0, fun s => 2560 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a15, 4, fun _ => 0), (29, a16, 0, fun _ => 0), (4, a17, (-2), fun _ => 0), (9, a18, 0, fun _ => 0), (24, a19, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -6484 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a20, 0, fun _ => 0), (25, a21, 0, fun _ => 0), (38, a22, 0, fun s => 3072 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -561250 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 375 * s ^ 2), (7, b2, 2, fun s => 1024 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -666 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-4), fun _ => 0), (13, b5, 0, fun _ => 0), (48, b6, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -112965 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b7, (-4), fun _ => 0), (6, b8, (-6), fun _ => 0), (20, b9, 0, fun _ => 0), (48, b10, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b11, 0, fun _ => 0), (43, b12, 0, fun s => 2560 * s ^ 2), (10, b13, 0, fun _ => 0), (32, b14, 0, fun s => 2560 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -20324 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b15, 6, fun _ => 0), (29, b16, 0, fun s => 1773 * s ^ 2), (4, b17, (-6), fun _ => 0), (9, b18, 0, fun _ => 0), (24, b19, 0, fun s => 1024 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 4 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b20, 0, fun _ => 0), (25, b21, 0, fun _ => 0), (38, b22, 0, fun s => 3072 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 3641 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 15584655 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 44961400 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq34 : q 34 = 14) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 256 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 256 * (∑ i : Fin 49, W i * R (q i)) ≤ 60546055 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 256 * W i * R (q i)) = 256 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 512 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 1536 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 1536 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -243355 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 274 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ -154593 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 1672 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -6637 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -207095 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (375 * Sx q 16 ^ 2 + 1024 * Sx q 8 ^ 2) ≤ -108034 := by
    convert chainVal_zero_le_dpList xq sx0 (-108034) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 48)) - (3072 * Sx q 21 ^ 2) ≤ -553514 := by
    convert chainVal_zero_le_dpList xq sx1 (-553514) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a7 (xq 13) + a8 (xq 6) + a9 (xq 20) + a10 (xq 48)) - (1536 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq34, hq41, Xf_4, Xf_14, Xf_42]; ring
  have hcx_3 : (a11 (xq 21) + a12 (xq 43) + a13 (xq 10) + a14 (xq 32)) - (2560 * Sx q 22 ^ 2 + 2560 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a15 (xq 14) + a16 (xq 29) + a17 (xq 4) + a18 (xq 9) + a19 (xq 24)) - (1024 * Sx q 5 ^ 2) ≤ -6484 := by
    convert chainVal_zero_le_dpList xq sx4 (-6484) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq34, hq39, hq44, Xf_47, Xf_14, Xf_1, Xf_41]; ring
  have hcx_5 : (a20 (xq 12) + a21 (xq 25) + a22 (xq 38)) - (3072 * Sx q 13 ^ 2) ≤ -561250 := by
    convert chainVal_zero_le_dpList xq sx5 (-561250) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (375 * Sy q 16 ^ 2 + 1024 * Sy q 8 ^ 2) ≤ -666 := by
    convert chainVal_zero_le_dpList yq sy0 (-666) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 48)) - (1536 * Sy q 7 ^ 2) ≤ -112965 := by
    convert chainVal_zero_le_dpList yq sy1 (-112965) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq34, hq41, Yf_4, Yf_14, Yf_42]; ring
  have hcy_2 : (b7 (yq 13) + b8 (yq 6) + b9 (yq 20) + b10 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b11 (yq 21) + b12 (yq 43) + b13 (yq 10) + b14 (yq 32)) - (2560 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2) ≤ -20324 := by
    convert chainVal_zero_le_dpList yq sy3 (-20324) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b15 (yq 14) + b16 (yq 29) + b17 (yq 4) + b18 (yq 9) + b19 (yq 24)) - (1773 * Sy q 15 ^ 2 + 1024 * Sy q 5 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy4 4 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq34, hq39, hq44, Yf_47, Yf_14, Yf_1, Yf_41]; ring
  have hcy_5 : (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) - (3072 * Sy q 13 ^ 2) ≤ 3641 := by
    convert chainVal_zero_le_dpList yq sy5 3641 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 48)) + (a7 (xq 13) + a8 (xq 6) + a9 (xq 20) + a10 (xq 48)) + (a11 (xq 21) + a12 (xq 43) + a13 (xq 10) + a14 (xq 32)) + (a15 (xq 14) + a16 (xq 29) + a17 (xq 4) + a18 (xq 9) + a19 (xq 24)) + (a20 (xq 12) + a21 (xq 25) + a22 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 48)) + (b7 (yq 13) + b8 (yq 6) + b9 (yq 20) + b10 (yq 48)) + (b11 (yq 21) + b12 (yq 43) + b13 (yq 10) + b14 (yq 32)) + (b15 (yq 14) + b16 (yq 29) + b17 (yq 4) + b18 (yq 9) + b19 (yq 24)) + (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a17 (xq 4) + b17 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a8 (xq 6) + b4 (yq 6) + b8 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a18 (xq 9) + b18 (yq 9)) + (a13 (xq 10) + b13 (yq 10)) + 0 + (a20 (xq 12) + b20 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a7 (xq 13) + b5 (yq 13) + b7 (yq 13)) + (m7 (q 14) + a15 (xq 14) + b15 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (a3 (xq 20) + a9 (xq 20) + b3 (yq 20) + b9 (yq 20)) + (m15 (q 21) + a11 (xq 21) + b11 (yq 21)) + (m17 (q 22)) + 0 + (a19 (xq 24) + b19 (yq 24)) + (a21 (xq 25) + b21 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a16 (xq 29) + b16 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a14 (xq 32) + b14 (yq 32)) + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a22 (xq 38) + b22 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a12 (xq 43) + b12 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a6 (xq 48) + a10 (xq 48) + b6 (yq 48) + b10 (yq 48)) = _; abel
  have hbud : (512 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1536 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 1536 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 274 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 1672 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 375 * Sx q 16 ^ 2 + 1024 * Sx q 8 ^ 2 + 3072 * Sx q 21 ^ 2 + 1536 * Sx q 7 ^ 2 + 2560 * Sx q 22 ^ 2 + 2560 * Sx q 11 ^ 2 + 1024 * Sx q 5 ^ 2 + 3072 * Sx q 13 ^ 2 + 375 * Sy q 16 ^ 2 + 1024 * Sy q 8 ^ 2 + 1536 * Sy q 7 ^ 2 + 2560 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2 + 1773 * Sy q 15 ^ 2 + 1024 * Sy q 5 ^ 2 + 3072 * Sy q 13 ^ 2) + 10240 ≤ 256 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 15), sq_nonneg (Sy q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-928) (-160) 96 1216 960 0 736) (f7 3872 2432 0 10176 33488 0 0) (f7 7488 0 416 33904 544 34320 0) (f7 0 896 57888 0 0 2432 25120) (f7 (-928) 26427 (-928) 7387 3904 1376 20320) (f7 58464 (-928) 1888 3264 39312 (-928) 59040) (f7 (-928) 0 35568 2944 (-928) 64800 736)
private def V : Fin 49 → ℤ := f49 (f7 0 22792 15424 13552 0 23156 0) (f7 0 11680 6544 5120 6544 11713 23120) (f7 0 6544 2496 1712 2496 6544 15592) (f7 13488 5088 1712 928 1712 5120 13560) (f7 15520 6544 2496 1712 2496 6544 15640) (f7 0 11680 6544 5088 6544 11680 0) (f7 0 0 15520 13520 15648 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 2376 3936 3872 0 4315 0) (f7 0 3808 3136 2624 3136 3775 2048) (f7 0 3136 1376 224 1376 3136 3768) (f7 3936 2656 224 (-928) 224 2624 3864) (f7 3840 3136 1376 224 1376 3136 3720) (f7 0 3808 3136 2656 3136 3808 0) (f7 0 0 3840 3904 3712 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-3483) (-3771) (-3995) 0 (-3743) 0) (f7 0 (-3515) (-3803) (-4027) (-4187) (-4283) (-4315)) (f7 0 (-3483) (-3771) (-3995) (-4155) (-4251) (-4283)) (f7 (-3035) (-3387) (-3675) (-3899) (-4059) (-4155) (-4187)) (f7 (-2875) (-3227) (-3515) (-3739) (-3899) (-3995) (-4027)) (f7 0 (-3003) (-3291) (-3515) (-3675) (-3771) 0) (f7 0 0 (-3003) (-3227) (-3387) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-96) 0 0 384 0) (f7 0 96 0 (-96) 0 288 (-2464)) (f7 0 0 (-96) (-192) (-1376) 192 672) (f7 192 (-416) (-2368) (-96) 0 (-448) (-8)) (f7 96 0 (-1376) 0 0 (-96) (-312)) (f7 0 96 0 0 (-96) 864 0) (f7 0 0 288 384 (-320) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-192) (-96) 0 0 (-2500) 0) (f7 0 96 0 (-96) 0 288 (-2464)) (f7 0 192 (-1376) (-2368) (-1376) 192 (-264)) (f7 192 96 (-2368) (-3360) (-2368) 288 768) (f7 96 0 (-96) 0 288 576 1056) (f7 0 96 0 (-416) 384 864 0) (f7 0 0 96 192 480 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 3912 5344 5280 0 6304 0) (f7 0 4384 3584 3072 3712 4607 6272) (f7 0 3456 1568 416 1696 3712 4728) (f7 4384 2848 288 (-864) 416 3072 4696) (f7 4288 3328 1440 288 1568 3584 4552) (f7 0 4128 3328 2848 3456 4384 0) (f7 0 0 4288 4352 4288 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-5248) (-5184) (-4992) 0 (-4224) 0) (f7 0 (-5696) (-5632) (-5440) (-5120) (-4704) (-4256)) (f7 0 (-6016) (-5952) (-5760) (-5472) (-5152) (-4704)) (f7 (-6144) (-6208) (-6144) (-5984) (-5792) (-5472) (-5024)) (f7 (-6208) (-6272) (-6240) (-6176) (-5984) (-5664) (-5216)) (f7 0 (-6240) (-6304) (-6240) (-6048) (-5728) 0) (f7 0 0 (-6240) (-6176) (-5984) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 2400 1728 1248 0 864 0) (f7 0 1920 1248 768 480 384 480) (f7 0 1632 960 480 192 96 192) (f7 2400 1536 864 384 96 0 96) (f7 2496 1632 960 480 192 96 192) (f7 0 1920 1248 768 480 384 0) (f7 0 0 1728 1248 960 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-824) (-1056) 0 0 0 0) (f7 0 (-1056) (-3520) (-2912) (-5952) 0 0) (f7 0 (-2752) (-6304) (-6336) (-8736) (-1663) (-7240)) (f7 (-160) (-3616) (-7840) (-7872) (-10272) (-2559) (-7528)) (f7 0 (-2880) (-6432) (-6464) (-8864) (-1791) (-7416)) (f7 0 (-1312) (-3776) (-3136) (-6208) (-223) 0) (f7 0 0 (-1184) 0 (-3744) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 2652 1878 1326 0 (-422) 0) (f7 0 2100 1326 (-3367) 442 (-610) 442) (f7 0 (-2490) 994 (-6908) 110 0 110) (f7 1326 774 442 332 0 (-110) 0) (f7 994 (-2442) 110 0 110 0 110) (f7 0 332 0 (-110) 0 110 0) (f7 0 0 110 0 110 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 2652 1878 1326 0 884 0) (f7 0 1172 (-1642) 774 442 300 442) (f7 0 1326 774 (-6908) (-5325) 0 110) (f7 1326 (-2447) 442 (-8476) 0 (-110) 0) (f7 994 (-1504) (-5406) (-6860) (-110) 0 110) (f7 0 332 0 (-110) 0 (-110) 0) (f7 0 0 110 0 110 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-6360) (-736) (-512) 0 (-480) 0) (f7 0 (-736) (-480) (-256) (-480) (-384) (-6688)) (f7 0 (-480) (-224) 0 (-224) (-480) (-3048)) (f7 (-480) (-224) 0 256 0 (-256) (-2312)) (f7 (-2976) (-480) (-224) 0 (-256) (-480) (-3096)) (f7 0 (-736) (-480) (-256) (-480) (-736) 0) (f7 0 0 (-2976) (-480) (-224) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 480 224 480 0 992 0) (f7 0 736 480 256 480 736 992) (f7 0 480 256 0 224 480 (-168)) (f7 512 256 (-1408) 256 0 224 480) (f7 736 480 224 0 224 480 736) (f7 0 384 480 256 480 736 0) (f7 0 0 736 512 736 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-5656) (-2368) (-288) 0 (-6020) 0) (f7 0 (-576) (-288) 0 (-288) (-384) (-288)) (f7 0 (-288) 0 (-288) 0 (-288) (-2536)) (f7 (-288) 0 288 0 288 (-32) (-1864)) (f7 (-576) (-288) 0 (-288) 0 (-288) (-2584)) (f7 0 (-576) (-288) 0 (-288) (-576) 0) (f7 0 0 (-576) (-288) (-2592) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 864 576 288 0 864 0) (f7 0 576 288 0 288 576 864) (f7 0 288 (-896) 288 (-896) 288 576) (f7 320 0 (-288) (-2816) (-1856) 0 288) (f7 576 288 (-896) 288 0 288 576) (f7 0 384 288 0 288 576 0) (f7 0 0 576 288 576 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 156 0) (f7 0 0 0 0 0 312 156) (f7 0 0 0 0 0 0 624) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-3512) 0 0) (f7 0 0 0 (-8848) (-6992) 0 0) (f7 0 (-4816) (-8808) (-10536) (-8680) 0 0) (f7 0 (-3752) 0 (-8800) (-6944) 0 0) (f7 0 0 0 (-4600) (-3416) 0 0) (f7 0 0 0 0 0 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 (-352) (-1056) 0 0 0) (f7 0 (-352) 0 (-32) 0 (-352) (-4672)) (f7 0 0 352 0 352 0 (-1608)) (f7 (-344) 8 (-1120) 352 0 (-64) (-416)) (f7 (-319) 33 0 0 (-352) 0 (-64)) (f7 0 (-319) 33 0 0 (-352) 0) (f7 0 0 0 (-352) (-352) 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 704 352 352 0 352 0) (f7 0 352 0 0 (-33) 319 671) (f7 0 0 352 0 (-1696) (-33) 319) (f7 416 64 0 (-3872) (-2784) (-8) 344) (f7 352 0 (-352) (-2784) (-352) 0 352) (f7 0 352 0 (-544) 0 352 0) (f7 0 0 352 384 352 0 0)
private def a0 : Fin 7 → ℤ := f7 7578 7609 7598 7420 7550 7538 7570
private def a1 : Fin 7 → ℤ := f7 39 (-840) 59 91 12 0 32
private def a2 : Fin 7 → ℤ := f7 64 (-33) (-97) (-48) (-7) 0 96
private def b0 : Fin 7 → ℤ := f7 (-28) (-52) 0 (-82) (-128) (-152) (-100)
private def b1 : Fin 7 → ℤ := f7 124 (-838) 152 70 24 0 52
private def b2 : Fin 7 → ℤ := f7 112 64 0 (-64) (-128) (-64) 40
private def a3 : Fin 7 → ℤ := f7 (-36) 0 4 (-969) (-718) (-395) 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1152)
private def a5 : Fin 7 → ℤ := f7 (-1256) (-1825) (-1256) (-1256) (-1256) (-1256) (-1256)
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 7300 7300 7300 7300 7300 7300 7300
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 (-824) 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 6752 6752 6752 6752 6752 6752 6752
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 5728 5688 5728 5688 5680 5512 5632
private def a8 : Fin 7 → ℤ := f7 104 64 56 16 8 (-32) 8
private def a9 : Fin 7 → ℤ := f7 (-8) 0 8 8 16 24 (-32)
private def a10 : Fin 7 → ℤ := f7 24 (-32) (-112) (-16) (-16) (-8) 0
private def b11 : Fin 7 → ℤ := f7 120 0 128 0 0 (-168) (-40)
private def b12 : Fin 7 → ℤ := f7 9632 9760 9592 9592 9464 9592 9472
private def b13 : Fin 7 → ℤ := f7 (-9568) (-9576) (-9560) (-9592) (-9600) (-9608) (-9640)
private def b14 : Fin 7 → ℤ := f7 48 (-64) 8 0 (-192) (-88) (-24)
private def a11 : Fin 7 → ℤ := f7 (-128) (-64) 0 64 128 192 (-96)
private def a12 : Fin 7 → ℤ := f7 (-64) 0 64 128 192 256 320
private def a13 : Fin 7 → ℤ := f7 (-512) (-448) (-384) (-320) (-256) (-192) (-128)
private def a14 : Fin 7 → ℤ := f7 (-896) (-256) (-192) (-128) (-64) 0 64
private def a15 : Fin 7 → ℤ := f7 64 256 320 384 448 512 (-320)
private def b15 : Fin 7 → ℤ := f7 (-576) 0 832 (-608) 3264 (-1089) 6720
private def b16 : Fin 7 → ℤ := f7 (-7296) (-6464) (-5888) (-4032) (-2432) (-576) 0
private def b17 : Fin 7 → ℤ := f7 0 (-64) (-128) (-192) (-256) (-320) (-384)
private def b18 : Fin 7 → ℤ := f7 256 192 128 64 0 (-64) (-128)
private def b19 : Fin 7 → ℤ := f7 (-1632) 192 128 64 0 (-64) (-128)
private def a16 : Fin 7 → ℤ := f7 224 256 224 256 224 288 256
private def a17 : Fin 7 → ℤ := f7 (-32) 0 (-32) 0 (-32) 32 0
private def a18 : Fin 7 → ℤ := f7 32 0 32 0 (-160) 32 64
private def b20 : Fin 7 → ℤ := f7 136 96 0 64 0 64 64
private def b21 : Fin 7 → ℤ := f7 2248 2272 2216 2176 2176 2240 2176
private def b22 : Fin 7 → ℤ := f7 96 32 0 0 (-192) 0 24
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a13 (xIdx s) + b17 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a14 (xIdx s) + b18 (yIdx s)
  | 10 => a9 (xIdx s) + b13 (yIdx s)
  | 12 => a16 (xIdx s) + b20 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + b5 (yIdx s) + b7 (yIdx s)
  | 14 => m7 s + a11 (xIdx s) + b15 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => m15 s + a3 (xIdx s) + b3 (yIdx s) + b9 (yIdx s)
  | 21 => m16 s + a7 (xIdx s) + b11 (yIdx s)
  | 22 => m18 s
  | 24 => a15 (xIdx s) + b19 (yIdx s)
  | 25 => a17 (xIdx s) + b21 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a12 (xIdx s) + b16 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a10 (xIdx s) + b14 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a18 (xIdx s) + b22 (yIdx s)
  | 43 => m17 s + a8 (xIdx s) + b12 (yIdx s)
  | 45 => m19 s
  | 48 => a6 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 14 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 24 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 16 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 24 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 27 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 62 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m15 s0 - 39 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 4 * s ^ 2), (7, a2, 2, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 7570 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 8 * s ^ 2), (6, a4, (-8), fun _ => 0), (13, a5, 0, fun _ => 0), (48, a6, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1288 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a7, 0, fun _ => 0), (43, a8, 0, fun s => 4 * s ^ 2), (10, a9, 0, fun _ => 0), (32, a10, 0, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5728 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a11, 4, fun _ => 0), (29, a12, 0, fun _ => 0), (4, a13, 0, fun _ => 0), (9, a14, 0, fun _ => 0), (24, a15, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a16, 0, fun _ => 0), (25, a17, 0, fun _ => 0), (38, a18, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 288 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 4 * s ^ 2), (7, b2, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -80 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-4), fun _ => 0), (13, b5, 0, fun _ => 0), (48, b6, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7300 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b7, (-4), fun _ => 0), (6, b8, (-6), fun _ => 0), (20, b9, 0, fun _ => 0), (48, b10, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 6752 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b11, 0, fun _ => 0), (43, b12, 0, fun s => 40 * s ^ 2), (10, b13, 0, fun _ => 0), (32, b14, 0, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b15, 6, fun _ => 0), (29, b16, 0, fun s => 32 * s ^ 2), (4, b17, (-8), fun _ => 0), (9, b18, 0, fun _ => 0), (24, b19, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -1856 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b20, 0, fun _ => 0), (25, b21, 0, fun _ => 0), (38, b22, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2336 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 534758 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 353813 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq34 : q 34 = 14) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 888571 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (2 + X (q 9) + X (q 29)) ^ 2 + (-2 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 62 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m15 (q 20) - 39 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 7570 := by
    convert chainVal_zero_le_dpList xq sx0 7570 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 48)) - (8 * Sx q 21 ^ 2) ≤ -1288 := by
    convert chainVal_zero_le_dpList xq sx1 (-1288) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_3 : (a7 (xq 21) + a8 (xq 43) + a9 (xq 10) + a10 (xq 32)) - (4 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 5728 := by
    convert chainVal_zero_le_dpList xq sx3 5728 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a11 (xq 14) + a12 (xq 29) + a13 (xq 4) + a14 (xq 9) + a15 (xq 24)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq34, hq39, hq44, Xf_47, Xf_14, Xf_7, Xf_41]; ring
  have hcx_5 : (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 288 := by
    convert chainVal_zero_le_dpList xq sx5 288 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -80 := by
    convert chainVal_zero_le_dpList yq sy0 (-80) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_7, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 48)) - (0) ≤ 7300 := by
    convert chainVal_zero_le_dpList yq sy1 7300 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b7 (yq 13) + b8 (yq 6) + b9 (yq 20) + b10 (yq 48)) - (0) ≤ 6752 := by
    convert chainVal_zero_le_dpList yq sy2 6752 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b11 (yq 21) + b12 (yq 43) + b13 (yq 10) + b14 (yq 32)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b15 (yq 14) + b16 (yq 29) + b17 (yq 4) + b18 (yq 9) + b19 (yq 24)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ -1856 := by
    convert chainVal_zero_le_dpList yq sy4 (-1856) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq34, hq39, hq44, Yf_47, Yf_14, Yf_7, Yf_41]; ring
  have hcy_5 : (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 2336 := by
    convert chainVal_zero_le_dpList yq sy5 2336 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 20)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 48)) + (a7 (xq 21) + a8 (xq 43) + a9 (xq 10) + a10 (xq 32)) + (a11 (xq 14) + a12 (xq 29) + a13 (xq 4) + a14 (xq 9) + a15 (xq 24)) + (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 48)) + (b7 (yq 13) + b8 (yq 6) + b9 (yq 20) + b10 (yq 48)) + (b11 (yq 21) + b12 (yq 43) + b13 (yq 10) + b14 (yq 32)) + (b15 (yq 14) + b16 (yq 29) + b17 (yq 4) + b18 (yq 9) + b19 (yq 24)) + (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a13 (xq 4) + b17 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + b4 (yq 6) + b8 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a14 (xq 9) + b18 (yq 9)) + (a9 (xq 10) + b13 (yq 10)) + 0 + (a16 (xq 12) + b20 (yq 12)) + (m6 (q 13) + a5 (xq 13) + b5 (yq 13) + b7 (yq 13)) + (m7 (q 14) + a11 (xq 14) + b15 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (m15 (q 20) + a3 (xq 20) + b3 (yq 20) + b9 (yq 20)) + (m16 (q 21) + a7 (xq 21) + b11 (yq 21)) + (m18 (q 22)) + 0 + (a15 (xq 24) + b19 (yq 24)) + (a17 (xq 25) + b21 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a12 (xq 29) + b16 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a10 (xq 32) + b14 (yq 32)) + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a18 (xq 38) + b22 (yq 38)) + 0 + 0 + 0 + 0 + (m17 (q 43) + a8 (xq 43) + b12 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a6 (xq 48) + b6 (yq 48) + b10 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 39 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 21 ^ 2 + 4 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 416 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-1651) (-1267) (-1139) (-536) 0 0 (-919)) (f7 744 (-58) 1 (-143) 16744 0 1) (f7 1 62 (-1234) 16952 (-985) 17160 0) (f7 1 (-893) 28944 (-674) (-40) 136 12560) (f7 (-1651) 8079 (-1651) 1175 1 (-248) 10160) (f7 29232 (-1651) (-177) 520 0 (-1651) 29520) (f7 (-1651) 1573 17784 483 (-1651) 32400 (-920))
private def V : Fin 49 → ℤ := f49 (f7 0 12442 0 7904 0 12700 0) (f7 12393 6968 4448 3731 4416 6973 12645) (f7 8808 4416 2435 2043 2435 4421 8939) (f7 7936 3731 2043 1651 2043 3736 7941) (f7 8993 4501 2435 2043 2435 4507 9067) (f7 0 7067 4538 3736 4475 7027 0) (f7 0 0 8999 7968 9047 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 142 0 808 0 (-116) 0) (f7 191 776 392 141 424 771 755) (f7 872 424 (-499) (-1075) (-499) 419 741) (f7 776 141 (-1075) (-1651) (-1075) 136 771) (f7 687 339 (-499) (-1075) (-499) 333 613) (f7 0 677 302 136 365 717 0) (f7 0 0 681 744 633 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-499) 0 (-691) 0 (-755) 0) (f7 (-339) (-483) (-595) (-675) (-723) (-739) (-755)) (f7 (-291) (-435) (-547) (-627) (-675) (-691) (-728)) (f7 (-211) (-355) (-467) (-547) (-595) (-611) (-680)) (f7 (-99) (-243) (-355) (-435) (-483) (-520) (-600)) (f7 0 (-99) (-211) (-291) (-339) (-408) 0) (f7 0 0 (-35) (-115) (-163) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 51 0 147 0 339 0) (f7 243 195 147 (-120) 83 291 (-1043)) (f7 195 147 0 51 99 243 (-1)) (f7 147 3 (-45) (-1592) 51 195 109) (f7 96 48 0 (-1096) (-600) (-8) (-129)) (f7 0 96 (-39) (-125) 24 387 0) (f7 0 0 (-60) 83 (-108) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-1034) 0 (-48) 0 (-1292) 0) (f7 (-985) 0 (-51) (-99) (-51) 93 (-1237)) (f7 (-3) 45 (-99) (-1291) (-795) (-117) (-195)) (f7 (-51) (-315) (-1291) (-195) (-147) (-320) (-85)) (f7 (-99) (-147) (-795) (-1291) (-795) (-203) (-323)) (f7 0 (-99) (-147) (-195) (-171) (-59) 0) (f7 0 0 (-3) (-51) (-303) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 1200 0 624 0 432 0) (f7 1392 960 624 384 240 192 240) (f7 1248 816 480 240 96 48 96) (f7 1200 768 432 192 48 0 48) (f7 1248 816 480 240 96 48 96) (f7 0 960 624 384 240 192 0) (f7 0 0 864 624 480 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1490 0 2104 0 2426 0) (f7 2426 1892 1519 1206 1599 2426 2426) (f7 2426 860 (-52) (-691) (-4) 1394 2369) (f7 2315 562 (-643) (-1282) (-595) 1096 2384) (f7 2426 960 133 (-506) 181 1494 2426) (f7 0 1741 1376 1147 1487 2320 0) (f7 0 0 2426 2426 2426 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 3908 0 3242 0 2454 0) (f7 3415 3516 3236 1282 1765 2738 2794) (f7 3516 3236 2956 (-904) 2626 1405 2626) (f7 2943 1430 (-838) 2620 (-790) 2514 2570) (f7 3068 2788 (-48) 2564 0 2564 2626) (f7 0 2732 1305 987 2564 2620 0) (f7 0 0 2620 2564 2620 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 1945 0 1937 0 1713 0) (f7 1366 2217 10 (-393) 1489 1052 1119) (f7 2211 1931 (-1481) (-2209) 1321 100 1321) (f7 1931 (-290) 1483 (-2871) 1265 (-268) 1265) (f7 1390 122 (-1353) (-2081) (-1305) 1265 1321) (f7 0 1427 0 (-318) 1259 1321 0) (f7 0 0 1315 1259 1315 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 59 0 (-837) 0 59 0) (f7 (-2734) (-549) 27 128 59 (-555) 53) (f7 101 59 155 (-160) 181 53 (-1225)) (f7 (-869) 101 229 608 224 96 (-32)) (f7 (-1279) (-27) 96 224 96 (-32) (-1353)) (f7 0 (-648) (-63) 96 0 (-160) 0) (f7 0 0 96 (-901) 96 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-1274) 0 32 0 (-1532) 0) (f7 288 128 0 (-96) 32 155 (-1477)) (f7 160 32 (-352) (-480) (-352) 27 155) (f7 32 (-96) (-955) (-1403) (-955) (-101) 27) (f7 75 (-53) (-507) (-955) (-507) (-59) (-419)) (f7 0 69 (-59) (-128) (-27) 69 0) (f7 0 0 69 0 (-399) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-2617) 0 (-170) 0 0 0) (f7 (-2567) (-543) (-63) (-26) 0 (-548) (-2820)) (f7 (-1023) (-31) (-90) (-378) 108 (-36) (-1154)) (f7 (-116) 28 (-116) (-666) (-378) (-31) (-836)) (f7 (-260) (-116) 22 (-378) 22 (-122) (-90)) (f7 0 (-260) (-122) 22 (-90) (-602) 0) (f7 0 0 (-1214) (-122) (-1262) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 378 0 122 0 404 0) (f7 (-879) 234 90 (-22) 122 260 (-1132)) (f7 90 122 (-513) (-993) (-513) 116 260) (f7 175 31 36 (-1473) 116 (-70) 116) (f7 (-96) 36 (-108) (-993) (-513) 31 175) (f7 0 144 0 26 63 175 0) (f7 0 0 (-101) 170 (-149) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 256 0 1024 0) (f7 128 64 128 320 640 1088 1664) (f7 320 256 320 512 832 1280 1856) (f7 640 576 640 832 1152 1600 2176) (f7 1088 1024 1088 1280 1600 2048 2624) (f7 0 1600 1664 1856 2176 2624 0) (f7 0 0 2368 2560 2880 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 96 0) (f7 0 0 0 0 0 192 96) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 1221 0 1221 0 1221 0) (f7 1221 1173 1221 1173 1125 1173 1221) (f7 1106 447 (-997) 1125 1173 1125 1173) (f7 1058 74 (-1664) (-2286) 1125 0 1125) (f7 1106 394 1106 (-1587) (-858) 1125 1077) (f7 0 1106 1058 1106 380 1077 0) (f7 0 0 1106 1058 1101 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 2352 0 2347 0 2347 0) (f7 2375 2327 2347 2299 2347 2299 2347) (f7 2327 388 (-1341) 2347 2299 2347 2299) (f7 2279 2327 2279 (-2750) (-2125) 0 2347) (f7 2231 362 2231 2279 (-1234) 512 2231) (f7 0 2231 2279 2231 2183 2231 0) (f7 0 0 2231 2183 2122 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 (-1877) 0 (-37) 0 (-2135) 0) (f7 (-1827) 21 165 139 237 (-128) (-2080)) (f7 21 197 21 (-405) (-53) 237 116) (f7 (-347) 176 197 (-757) (-43) 133 (-43)) (f7 (-660) 144 21 (-405) (-37) 107 (-69)) (f7 0 (-32) 76 133 139 (-37) 0) (f7 0 0 (-665) (-379) (-713) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 (-757) 0 43 0 208 0) (f7 (-707) 37 (-139) (-133) (-76) 32 208) (f7 69 (-107) 37 0 (-21) (-144) (-62)) (f7 43 (-469) 43 (-21) (-197) (-475) 0) (f7 (-116) (-304) (-61) 37 (-21) (-197) (-21)) (f7 0 (-61) (-237) (-139) (-165) (-21) 0) (f7 0 0 (-61) 37 (-169) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-48) (-394) 0 (-106) (-128) (-104) (-80)
private def a1 : Fin 7 → ℤ := f7 (-508) 80 104 (-2) (-24) 0 24
private def a2 : Fin 7 → ℤ := f7 144 128 128 32 0 32 80
private def a3 : Fin 7 → ℤ := f7 0 (-96) (-704) (-1248) (-1728) (-2144) (-2496)
private def b0 : Fin 7 → ℤ := f7 (-395) (-476) 0 (-40) (-48) (-88) (-27)
private def b1 : Fin 7 → ℤ := f7 67 27 88 48 40 0 61
private def b2 : Fin 7 → ℤ := f7 0 (-32) (-48) (-80) (-91) (-59) (-5)
private def b3 : Fin 7 → ℤ := f7 (-51) (-61) (-669) (-1213) (-1693) (-2109) (-2461)
private def a4 : Fin 7 → ℤ := f7 0 32 (-128) (-248) (-311) (-343) (-311)
private def a5 : Fin 7 → ℤ := f7 (-7) 280 120 0 (-63) (-95) (-63)
private def a6 : Fin 7 → ℤ := f7 95 8 (-216) (-376) (-472) (-504) (-472)
private def b4 : Fin 7 → ℤ := f7 6929 6961 6846 6835 6931 6963 6974
private def b5 : Fin 7 → ℤ := f7 32 0 32 64 160 45 35
private def b6 : Fin 7 → ℤ := f7 (-2432) (-2080) (-1664) (-1184) (-640) (-32) (-64)
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-1074) (-346) 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 0 (-92) 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-256)
private def b7 : Fin 7 → ℤ := f7 2175 2223 2296 2370 2418 2492 2565
private def b8 : Fin 7 → ℤ := f7 (-122) (-74) 0 74 122 195 269
private def b9 : Fin 7 → ℤ := f7 (-243) (-195) (-122) (-48) 0 74 147
private def b10 : Fin 7 → ℤ := f7 (-147) (-99) (-26) 48 96 170 243
private def a11 : Fin 7 → ℤ := f7 (-453) 110 0 (-110) (-220) (-330) (-436)
private def a12 : Fin 7 → ℤ := f7 656 546 436 326 220 110 0
private def a13 : Fin 7 → ℤ := f7 0 (-106) (-216) (-840) (-1368) (-1800) (-2136)
private def a14 : Fin 7 → ℤ := f7 594 484 350 206 158 48 (-288)
private def b11 : Fin 7 → ℤ := f7 1462 1549 1335 1549 1549 1549 1549
private def b12 : Fin 7 → ℤ := f7 (-88) (-88) (-88) (-88) (-88) (-88) (-88)
private def b13 : Fin 7 → ℤ := f7 (-88) (-88) (-88) (-88) (-88) 0 88
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 (-48) (-80) 5 0 (-27) (-112) (-85)
private def a16 : Fin 7 → ℤ := f7 91 59 32 0 (-27) (-32) 53
private def a17 : Fin 7 → ℤ := f7 (-744) (-739) (-675) (-701) (-749) (-744) (-808)
private def a18 : Fin 7 → ℤ := f7 808 744 749 701 564 680 744
private def b15 : Fin 7 → ℤ := f7 733 451 685 635 578 520 522
private def b16 : Fin 7 → ℤ := f7 (-71) (-129) (-186) (-473) (-234) (-284) (-282)
private def b17 : Fin 7 → ℤ := f7 (-69) (-37) (-5) 0 32 (-43) (-123)
private def b18 : Fin 7 → ℤ := f7 123 32 (-32) 0 5 37 69
private def a19 : Fin 7 → ℤ := f7 414 (-155) 46 (-99) (-140) (-102) 27
private def a20 : Fin 7 → ℤ := f7 145 0 (-223) (-368) (-408) (-371) (-242)
private def a21 : Fin 7 → ℤ := f7 (-757) 16 8 13 (-47) 11 3
private def a22 : Fin 7 → ℤ := f7 13 5 11 3 8 0 5
private def a23 : Fin 7 → ℤ := f7 (-53) (-48) (-56) (-51) (-111) (-53) (-448)
private def a24 : Fin 7 → ℤ := f7 27 32 (-832) (-1632) (-2368) (-3040) (-3648)
private def b19 : Fin 7 → ℤ := f7 0 319 (-172) (-269) (-220) (-221) (-74)
private def b20 : Fin 7 → ℤ := f7 (-864) (-1057) (-1123) (-1060) (-741) 256 575
private def b21 : Fin 7 → ℤ := f7 (-1829) (-1024) (-1025) (-1027) (-1028) (-1029) (-1031)
private def b22 : Fin 7 → ℤ := f7 1029 1028 1027 1025 1024 1023 1021
private def b23 : Fin 7 → ℤ := f7 (-284) (-285) (-287) (-288) (-289) (-291) (-292)
private def b24 : Fin 7 → ℤ := f7 289 288 (-512) (-1248) (-1920) (-2528) (-3072)
private def a25 : Fin 7 → ℤ := f7 43 48 0 5 (-11) 16 (-48)
private def a26 : Fin 7 → ℤ := f7 (-27) 0 (-64) (-64) (-80) (-53) (-96)
private def a27 : Fin 7 → ℤ := f7 16 0 0 (-64) (-37) (-53) (-48)
private def b25 : Fin 7 → ℤ := f7 (-1821) (-1016) (-1064) (-1032) (-1064) (-1021) (-1037)
private def b26 : Fin 7 → ℤ := f7 16 48 0 16 0 43 11
private def b27 : Fin 7 → ℤ := f7 32 0 0 (-16) 16 (-5) 27
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 5 => m0 s
  | 6 => a8 (xIdx s) + a12 (xIdx s) + b8 (yIdx s) + b12 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => a5 (xIdx s) + a22 (xIdx s) + b5 (yIdx s) + b22 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a25 (xIdx s) + b25 (yIdx s)
  | 13 => m4 s + a9 (xIdx s) + a11 (xIdx s) + b9 (yIdx s) + b11 (yIdx s)
  | 14 => m5 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m14 s + a7 (xIdx s) + a13 (xIdx s) + b7 (yIdx s) + b13 (yIdx s)
  | 21 => m15 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m17 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a26 (xIdx s) + b26 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m6 s + a6 (xIdx s) + a20 (xIdx s) + b6 (yIdx s) + b20 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m10 s
  | 37 => m12 s
  | 38 => a27 (xIdx s) + b27 (yIdx s)
  | 39 => m13 s + a3 (xIdx s) + a4 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b4 (yIdx s) + b24 (yIdx s)
  | 43 => m16 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m18 s
  | 48 => a10 (xIdx s) + a14 (xIdx s) + b10 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 34 && i.val != 35 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 2 && s.val != 6 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 12 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 12 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 2426 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 14 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3829 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 16 * ((6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 12 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 3405 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 16 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, a4, 6, fun _ => 0), (9, a5, 0, fun _ => 0), (29, a6, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 32 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a7, 6, fun _ => 0), (6, a8, (-12), fun _ => 0), (13, a9, 0, fun _ => 0), (48, a10, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a11, 0, fun _ => 0), (6, a12, (-6), fun _ => 0), (20, a13, 0, fun _ => 0), (48, a14, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -106 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 8 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 20 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 6 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 4, fun _ => 0), (29, a20, 0, fun s => 11 * s ^ 2), (4, a21, 0, fun _ => 0), (9, a22, 0, fun _ => 0), (24, a23, 0, fun _ => 0), (39, a24, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 16 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -47 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -88 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, b4, 4, fun _ => 0), (9, b5, 0, fun _ => 0), (29, b6, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6929 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b7, (-6), fun _ => 0), (6, b8, 0, fun _ => 0), (13, b9, 0, fun _ => 0), (48, b10, 0, fun s => 12 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2640 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b11, (-4), fun _ => 0), (6, b12, (-2), fun _ => 0), (20, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1549 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 7 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 20 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 459 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 6, fun _ => 0), (29, b20, 0, fun s => 16 * s ^ 2), (4, b21, 2, fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun _ => 0), (39, b24, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -989 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 203443 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 234036 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq34 : q 34 = 2) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hal_39 : q 39 = 1 ∨ q 39 = 7) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases hal_39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 437479 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_14 : m4 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m5 (q 14) + m6 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 2426 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3829 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : m13 (q 39) - 16 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hb := b2_20_ok (q 39) (hokS 39 (by decide))
    rw [Sx_20, Sy_20, hq19, Xf_47, Yf_47]; linarith
  have h2d_21 : m14 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3405 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx0 16 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) - (8 * Sx q 10 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList xq sx1 32 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_10, hq19, Xf_47]; ring
  have hcx_2 : (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a11 (xq 13) + a12 (xq 6) + a13 (xq 20) + a14 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ -106 := by
    convert chainVal_zero_le_dpList xq sx3 (-106) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq34, hq41, Xf_4, Xf_2, Xf_42]; ring
  have hcx_4 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (8 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx4 6 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_5 : (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 39)) - (11 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx5 16 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq34, hq44, Xf_47, Xf_2, Xf_41]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -47 := by
    convert chainVal_zero_le_dpList xq sx6 (-47) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ -88 := by
    convert chainVal_zero_le_dpList yq sy0 (-88) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) - (8 * Sy q 10 ^ 2) ≤ 6929 := by
    convert chainVal_zero_le_dpList yq sy1 6929 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_10, hq19, Yf_47]; ring
  have hcy_2 : (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 48)) - (12 * Sy q 7 ^ 2) ≤ 2640 := by
    convert chainVal_zero_le_dpList yq sy2 2640 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq34, hq41, Yf_4, Yf_2, Yf_42]; ring
  have hcy_3 : (b11 (yq 13) + b12 (yq 6) + b13 (yq 20) + b14 (yq 48)) - (0) ≤ 1549 := by
    convert chainVal_zero_le_dpList yq sy3 1549 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (7 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 459 := by
    convert chainVal_zero_le_dpList yq sy4 459 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_5 : (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 39)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq34, hq44, Yf_47, Yf_2, Yf_41]; ring
  have hcy_6 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -989 := by
    convert chainVal_zero_le_dpList yq sy6 (-989) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13)) + (m5 (q 14) + m6 (q 29)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 39)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) + (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 48)) + (a11 (xq 13) + a12 (xq 6) + a13 (xq 20) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 39)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) + (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 48)) + (b11 (yq 13) + b12 (yq 6) + b13 (yq 20) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 39)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a21 (xq 4) + b21 (yq 4)) + (m0 (q 5)) + (a8 (xq 6) + a12 (xq 6) + b8 (yq 6) + b12 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (a5 (xq 9) + a22 (xq 9) + b5 (yq 9) + b22 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a25 (xq 12) + b25 (yq 12)) + (m4 (q 13) + a9 (xq 13) + a11 (xq 13) + b9 (yq 13) + b11 (yq 13)) + (m5 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m14 (q 20) + a7 (xq 20) + a13 (xq 20) + b7 (yq 20) + b13 (yq 20)) + (m15 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m17 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a26 (xq 25) + b26 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m6 (q 29) + a6 (xq 29) + a20 (xq 29) + b6 (yq 29) + b20 (yq 29)) + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + 0 + 0 + 0 + (m12 (q 37)) + (a27 (xq 38) + b27 (yq 38)) + (m13 (q 39) + a3 (xq 39) + a4 (xq 39) + a24 (xq 39) + b3 (yq 39) + b4 (yq 39) + b24 (yq 39)) + 0 + 0 + 0 + (m16 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a10 (xq 48) + a14 (xq 48) + b10 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 16 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 8 * Sx q 10 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 11 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 8 * Sy q 10 ^ 2 + 12 * Sy q 7 ^ 2 + 7 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 15), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-4251) (-3867) (-3739) (-3163) (-3607) 0 (-3407)) (f7 (-1847) (-2395) 0 (-3459) 16744 0 0) (f7 0 0 (-3707) 16952 (-3643) 17160 0) (f7 0 (-3323) 28944 (-3625) 0 (-2771) 12560) (f7 (-4251) 4772 (-4251) (-399) (-1847) (-2971) (-1537)) (f7 29232 (-4251) (-2715) 0 4511 (-4251) 29520) (f7 (-4251) 0 17784 (-2311) (-4251) 32400 (-3311))
private def V : Fin 49 → ℤ := f49 (f7 0 15049 11463 10527 0 15365 0) (f7 14985 9591 7043 6363 7047 9595 15323) (f7 11463 7043 5035 4643 5035 7043 11555) (f7 10559 6331 4643 4251 4643 6331 10555) (f7 11627 7075 5035 4643 5035 7075 11651) (f7 0 9687 7071 6367 7075 9623 0) (f7 0 0 11591 10559 11623 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-2465) (-1783) (-1815) 0 (-1867) 0) (f7 (-2401) (-1847) (-2203) (-2491) (-2207) (-1851) (-2739)) (f7 (-1783) (-2203) (-3099) (-3675) (-3099) (-2203) (-1875)) (f7 (-1847) (-2459) (-3675) (-4251) (-3675) (-2459) (-1843)) (f7 (-1947) (-2235) (-3099) (-3675) (-3099) (-2235) (-1971)) (f7 0 (-1943) (-2231) (-2495) (-2235) (-1879) 0) (f7 0 0 (-1911) (-1847) (-1943) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 280 168 88 0 0 0) (f7 472 328 216 136 64 16 0) (f7 552 408 272 160 80 32 16) (f7 640 464 320 208 128 80 64) (f7 720 544 400 288 208 160 144) (f7 0 656 512 400 320 272 0) (f7 0 0 656 544 464 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-236) (-188) (-140) 0 (-1426) 0) (f7 (-1046) (-92) (-140) (-416) (-140) 4 244) (f7 (-28) (-140) (-864) (-1360) (-864) (-208) (-280)) (f7 (-172) (-188) (-1360) (-380) (-1360) (-188) (-168)) (f7 (-220) (-236) (-864) (-1360) (-864) (-140) 100) (f7 0 (-188) (-236) (-188) (-140) (-124) 0) (f7 0 0 (-188) (-140) (-348) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 236 188 236 0 460 0) (f7 236 284 236 (-40) 268 412 652) (f7 380 236 (-488) 76 124 168 508) (f7 236 0 76 0 (-984) 220 208) (f7 188 140 (-488) (-984) (-488) 136 0) (f7 0 188 140 188 136 252 0) (f7 0 0 284 332 28 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 99 (-237) (-477) 0 (-669) 0) (f7 291 (-141) (-477) (-717) (-861) (-909) (-861)) (f7 147 (-285) (-621) (-861) (-1005) (-1053) (-1005)) (f7 99 (-333) (-669) (-909) (-1053) (-1101) (-1053)) (f7 147 (-285) (-621) (-861) (-1005) (-1053) (-1005)) (f7 0 (-141) (-477) (-717) (-861) (-909) 0) (f7 0 0 (-237) (-477) (-621) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-297) (-302) (-398) 0 (-297) 0) (f7 (-417) (-297) (-1340) (-1692) (-3551) (-365) (-297)) (f7 (-297) (-1151) (-2734) (-3374) (-4941) (-1215) (-4229)) (f7 (-375) (-1421) (-3324) (-3964) (-5531) (-1485) (-4211)) (f7 (-297) (-1019) (-2570) (-3210) (-4777) (-1083) (-4161)) (f7 0 (-297) (-1272) (-1600) (-3483) (-297) 0) (f7 0 0 (-297) (-297) (-2536) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 297 297 297 0 297 0) (f7 297 297 297 297 297 297 297) (f7 297 297 297 297 297 297 297) (f7 297 297 297 297 297 297 297) (f7 297 297 297 297 297 297 297) (f7 0 297 297 297 297 297 0) (f7 0 0 297 297 297 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 3920 3528 3190 0 3024 0) (f7 3920 2516 3248 2968 1508 2744 2800) (f7 2756 1448 2968 2800 (-96) 2576 2632) (f7 2604 1104 2800 (-1488) (-760) 1104 2576) (f7 3108 2828 (-32) (-728) 0 2576 2632) (f7 0 2772 1516 2548 2576 2548 0) (f7 0 0 2660 2604 2660 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 150 924 0 0 420 0) (f7 1344 (-88) 644 (-1532) 196 (-92) (-124)) (f7 152 (-1156) 476 (-3428) 28 (-1156) 28) (f7 0 (-1500) 224 140 (-3364) (-1500) (-28)) (f7 84 224 (-2636) (-3332) 28 (-1092) 28) (f7 0 168 0 (-56) 0 56 0) (f7 0 0 56 0 56 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-96) (-1276) (-988) 0 (-3234) 0) (f7 (-96) (-700) (-96) 28 (-100) (-704) (-3192)) (f7 (-1276) (-96) (-32) (-288) 28 (-96) (-1368)) (f7 (-96) (-32) 96 (-544) (-288) 0 (-1016)) (f7 0 (-128) 0 (-288) 0 (-128) (-1464)) (f7 0 (-796) (-124) 0 (-128) (-732) 0) (f7 0 0 (-1404) (-128) (-256) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 384 256 128 0 380 0) (f7 (-1094) 256 128 0 124 252 (-1432)) (f7 256 128 (-384) (-832) 0 128 0) (f7 128 0 (-832) (-1280) (-832) 32 (-24)) (f7 (-256) 96 (-28) (-832) (-384) 96 224) (f7 0 224 100 (-28) 96 224 0) (f7 0 0 (-220) 100 (-252) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-2566) 0 (-144) 0 (-2882) 0) (f7 0 (-144) 0 0 (-4) (-512) (-2840)) (f7 112 0 0 (-320) (-32) 0 (-1112)) (f7 (-32) 32 144 (-608) (-320) 32 (-792)) (f7 (-1184) (-32) 0 144 (-32) (-32) (-1208)) (f7 0 (-604) (-28) 108 (-32) (-540) 0) (f7 0 0 108 (-796) (-1180) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 320 (-28) 36 0 (-1314) 0) (f7 (-934) 176 32 (-108) 28 172 (-1272)) (f7 176 32 (-576) (-144) 0 32 176) (f7 112 (-32) (-1056) 0 (-1056) (-32) 32) (f7 (-192) 0 0 (-1056) 0 0 (-112)) (f7 0 4 4 (-164) 0 144 0) (f7 0 0 (-156) 144 (-188) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 2400 1536 864 0 96 0) (f7 3552 2496 1632 960 480 192 96) (f7 3840 2784 1920 1248 768 480 384) (f7 4320 3264 2400 1728 1248 960 864) (f7 4992 3936 3072 2400 1920 1632 1536) (f7 0 4800 3936 3264 2784 2496 0) (f7 0 0 4992 4320 3840 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-127) (-208) (-127) 0 (-931) 0) (f7 (-55) (-110) (-1053) (-1494) (-127) (-426) (-837)) (f7 (-110) (-55) 0 (-127) (-182) (-127) (-72)) (f7 (-55) (-1260) (-2821) (-182) (-237) (-182) (-237)) (f7 (-110) (-55) 0 (-2901) (-2232) (-237) (-292)) (f7 0 (-110) (-55) (-110) (-237) (-292) 0) (f7 0 0 (-110) (-55) (-220) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 458 293 0 0 348 0) (f7 530 475 (-1532) 293 238 293 348) (f7 475 420 403 (-4076) (-3215) (-1512) 293) (f7 310 365 420 293 (-4024) 293 238) (f7 255 (-1496) (-3227) 238 (-3183) 238 293) (f7 0 365 (-1440) 293 (-1400) 293 0) (f7 0 0 365 176 365 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-2054) (-176) (-176) 0 64 0) (f7 (-1990) (-176) 0 0 64 (-112) (-2328)) (f7 (-700) 0 (-224) (-576) (-224) 0 (-176)) (f7 (-208) (-32) (-576) 148 (-576) 0 (-536)) (f7 (-116) (-28) 148 (-28) (-224) (-32) (-888)) (f7 0 (-204) (-28) (-32) (-32) (-208) 0) (f7 0 0 (-828) (-208) (-860) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 (-570) 208 208 0 380 0) (f7 384 208 32 32 28 204 (-844)) (f7 208 0 (-852) 28 (-852) 28 116) (f7 176 0 28 (-1940) 0 (-276) 208) (f7 176 (-84) 0 (-1396) (-852) (-84) 176) (f7 0 112 (-64) (-312) 0 176 0) (f7 0 0 112 176 176 0 0)
private def a0 : Fin 7 → ℤ := f7 (-858) (-376) (-240) (-344) (-336) (-440) (-304)
private def a1 : Fin 7 → ℤ := f7 280 176 312 208 216 0 248
private def a2 : Fin 7 → ℤ := f7 32 32 0 (-64) (-96) (-64) 0
private def a3 : Fin 7 → ℤ := f7 96 32 (-512) (-992) (-1408) (-1760) (-2048)
private def b0 : Fin 7 → ℤ := f7 (-2379) (-2451) (-2347) (-2419) (-2379) (-2451) (-2347)
private def b1 : Fin 7 → ℤ := f7 72 0 104 32 72 0 104
private def b2 : Fin 7 → ℤ := f7 64 0 32 0 0 32 96
private def b3 : Fin 7 → ℤ := f7 0 0 (-608) (-1152) (-1632) (-2048) (-2400)
private def a4 : Fin 7 → ℤ := f7 0 96 (-128) 224 572 1052 1724
private def a5 : Fin 7 → ℤ := f7 580 164 196 96 0 (-32) 0
private def a6 : Fin 7 → ℤ := f7 196 96 (-128) (-288) (-384) (-416) (-384)
private def b4 : Fin 7 → ℤ := f7 32 0 (-220) 132 548 1028 1636
private def b5 : Fin 7 → ℤ := f7 (-1631) (-1663) (-1631) (-1599) (-1503) (-1343) (-1627)
private def b6 : Fin 7 → ℤ := f7 (-2368) (-2016) (-1600) (-1120) (-576) 32 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-36) (-36) 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 (-96) (-96) 0 0 0 (-138) 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-171) (-159) (-139) (-155) (-135) (-61) (-3)
private def b8 : Fin 7 → ℤ := f7 (-70) 4 24 0 20 4 62
private def b9 : Fin 7 → ℤ := f7 (-58) (-82) (-62) (-426) (-282) 0 74
private def b10 : Fin 7 → ℤ := f7 (-36) (-60) (-40) (-20) 0 24 96
private def b11 : Fin 7 → ℤ := f7 (-260) (-92) (-72) (-96) (-76) (-56) (-80)
private def a12 : Fin 7 → ℤ := f7 48 32 16 0 (-80) (-64) (-80)
private def a13 : Fin 7 → ℤ := f7 (-532) 16 0 (-16) (-32) (-48) (-600)
private def a14 : Fin 7 → ℤ := f7 (-112) (-128) (-176) (-224) (-240) (-256) (-272)
private def a15 : Fin 7 → ℤ := f7 224 176 160 144 128 112 96
private def a16 : Fin 7 → ℤ := f7 (-128) 16 0 (-16) (-32) (-48) (-192)
private def b12 : Fin 7 → ℤ := f7 0 (-750) (-476) 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 (-514) 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-514) (-514) (-514) (-514) (-514) 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-596)
private def a17 : Fin 7 → ℤ := f7 (-615) (-670) (-703) (-758) (-735) (-790) (-823)
private def a18 : Fin 7 → ℤ := f7 815 760 727 672 695 640 607
private def a19 : Fin 7 → ℤ := f7 (-604) 0 20 20 4 (-4) (-636)
private def a20 : Fin 7 → ℤ := f7 92 12 4 (-12) (-140) (-20) 0
private def b17 : Fin 7 → ℤ := f7 (-10) (-57) 0 57 60 13 16
private def b18 : Fin 7 → ℤ := f7 53 6 9 (-38) (-35) 22 79
private def b19 : Fin 7 → ℤ := f7 (-72) (-44) (-16) (-56) (-28) (-44) (-116)
private def b20 : Fin 7 → ℤ := f7 60 (-12) (-28) 0 (-40) (-12) 16
private def a21 : Fin 7 → ℤ := f7 278 96 114 (-32) (-50) 0 145
private def a22 : Fin 7 → ℤ := f7 146 0 (-18) (-164) (-182) (-132) 13
private def a23 : Fin 7 → ℤ := f7 (-100) (-68) (-68) (-36) (-32) (-32) (-37)
private def a24 : Fin 7 → ℤ := f7 (-380) (-28) 4 8 36 40 72
private def a25 : Fin 7 → ℤ := f7 (-782) (-18) (-18) 14 18 (-22) (-62)
private def a26 : Fin 7 → ℤ := f7 (-82) (-54) (-50) (-18) (-18) 0 18
private def a27 : Fin 7 → ℤ := f7 0 0 (-864) (-1664) (-2400) (-3072) (-3680)
private def b21 : Fin 7 → ℤ := f7 0 (-366) (-159) (-255) 2048 (-302) 3840
private def b22 : Fin 7 → ℤ := f7 (-3840) (-3392) (-2816) (-2112) (-1280) (-320) 0
private def b23 : Fin 7 → ℤ := f7 0 32 32 32 28 32 32
private def b24 : Fin 7 → ℤ := f7 (-32) (-32) (-32) (-32) (-32) (-32) (-32)
private def b25 : Fin 7 → ℤ := f7 (-32) 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 32 32 32 32 32 32 32
private def b27 : Fin 7 → ℤ := f7 0 0 (-928) (-1792) (-2592) (-3328) (-4000)
private def a28 : Fin 7 → ℤ := f7 (-3615) (-3583) (-3643) (-3611) (-3643) (-3615) (-3647)
private def a29 : Fin 7 → ℤ := f7 (-2679) (-2647) (-2715) (-2675) (-2707) (-2679) (-2711)
private def a30 : Fin 7 → ℤ := f7 (-2071) (-2103) (-2099) (-2131) (-2227) (-2135) (-2103)
private def b28 : Fin 7 → ℤ := f7 0 0 (-32) (-32) (-28) 0 0
private def b29 : Fin 7 → ℤ := f7 28 32 0 0 (-36) 32 32
private def b30 : Fin 7 → ℤ := f7 (-4) 0 (-32) (-32) (-96) 0 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a23 (xIdx s) + b23 (yIdx s)
  | 5 => m0 s
  | 6 => a8 (xIdx s) + a13 (xIdx s) + b8 (yIdx s) + b13 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => a5 (xIdx s) + a24 (xIdx s) + b5 (yIdx s) + b24 (yIdx s)
  | 10 => a19 (xIdx s) + b19 (yIdx s)
  | 12 => a28 (xIdx s) + b28 (yIdx s)
  | 13 => m4 s + a9 (xIdx s) + a12 (xIdx s) + b9 (yIdx s) + b12 (yIdx s)
  | 14 => m5 s + a21 (xIdx s) + b21 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a7 (xIdx s) + a14 (xIdx s) + b7 (yIdx s) + b14 (yIdx s)
  | 21 => m14 s + a17 (xIdx s) + b17 (yIdx s)
  | 22 => m16 s
  | 24 => a25 (xIdx s) + b25 (yIdx s)
  | 25 => a29 (xIdx s) + b29 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m6 s + a6 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b22 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a20 (xIdx s) + b20 (yIdx s)
  | 33 => m10 s
  | 34 => a10 (xIdx s) + a15 (xIdx s) + a26 (xIdx s) + b10 (yIdx s) + b15 (yIdx s) + b26 (yIdx s)
  | 37 => m12 s
  | 38 => a30 (xIdx s) + b30 (yIdx s)
  | 39 => a3 (xIdx s) + a4 (xIdx s) + a27 (xIdx s) + b3 (yIdx s) + b4 (yIdx s) + b27 (yIdx s)
  | 43 => m15 s + a18 (xIdx s) + b18 (yIdx s)
  | 45 => m17 s
  | 48 => a11 (xIdx s) + a16 (xIdx s) + b11 (yIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 6 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (!(i.val == 34 && s.val == 2)) && (!(i.val == 34 && s.val == 14))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -1867 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 12 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 12 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -1101 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 14 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2576 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 13 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 195 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, a4, 6, fun s => 16 * s ^ 2), (9, a5, 0, fun _ => 0), (29, a6, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 196 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a7, 6, fun _ => 0), (6, a8, (-6), fun _ => 0), (13, a9, 0, fun _ => 0), (34, a10, 0, fun _ => 0), (48, a11, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a12, 0, fun _ => 0), (6, a13, 0, fun _ => 0), (20, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -48 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a17, 0, fun _ => 0), (43, a18, 0, fun s => 6 * s ^ 2), (10, a19, 0, fun _ => 0), (32, a20, 0, fun s => 20 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 4 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a21, 4, fun _ => 0), (29, a22, 0, fun s => 12 * s ^ 2), (4, a23, 6, fun _ => 0), (9, a24, 0, fun _ => 0), (24, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (39, a27, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 72 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a28, 0, fun _ => 0), (25, a29, 0, fun _ => 0), (38, a30, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -8393 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -2251 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, b4, 4, fun s => 16 * s ^ 2), (9, b5, 0, fun _ => 0), (29, b6, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -1631 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b7, (-6), fun _ => 0), (6, b8, 2, fun _ => 0), (13, b9, 0, fun _ => 0), (34, b10, 0, fun _ => 0), (48, b11, 0, fun s => 6 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -37 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b12, (-4), fun _ => 0), (6, b13, 0, fun _ => 0), (20, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b17, 0, fun _ => 0), (43, b18, 0, fun s => 6 * s ^ 2), (10, b19, 0, fun _ => 0), (32, b20, 0, fun s => 20 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 17 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b21, 6, fun _ => 0), (29, b22, 0, fun s => 16 * s ^ 2), (4, b23, 4, fun _ => 0), (9, b24, 0, fun _ => 0), (24, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (39, b27, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -544 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b28, 0, fun _ => 0), (25, b29, 0, fun _ => 0), (38, b30, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 123178 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 347218 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hal_39 : q 39 = 1 ∨ q 39 = 7) (hne_34_2 : q 34 ≠ 2) (hne_34_14 : q 34 ≠ 14) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases hal_39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 2)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 2) = false := beq_false_of_ne (fun e => hne_34_2 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 14)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 14) = false := beq_false_of_ne (fun e => hne_34_14 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 470396 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -1867 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_14 : m4 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -1101 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m5 (q 14) + m6 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2576 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 195 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) - (16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2) ≤ 196 := by
    convert chainVal_zero_le_dpList xq sx1 196 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10, hq19, Xf_47]; ring
  have hcx_2 : (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 34) + a11 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx3 (-48) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_4, Xf_42]; ring
  have hcx_4 : (a17 (xq 21) + a18 (xq 43) + a19 (xq 10) + a20 (xq 32)) - (6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx4 4 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_5 : (a21 (xq 14) + a22 (xq 29) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34) + a27 (xq 39)) - (12 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 72 := by
    convert chainVal_zero_le_dpList xq sx5 72 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq44, Xf_47, Xf_41]; ring
  have hcx_6 : (a28 (xq 12) + a29 (xq 25) + a30 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -8393 := by
    convert chainVal_zero_le_dpList xq sx6 (-8393) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ -2251 := by
    convert chainVal_zero_le_dpList yq sy0 (-2251) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) - (16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2) ≤ -1631 := by
    convert chainVal_zero_le_dpList yq sy1 (-1631) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10, hq19, Yf_47]; ring
  have hcy_2 : (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 34) + b11 (yq 48)) - (6 * Sy q 7 ^ 2) ≤ -37 := by
    convert chainVal_zero_le_dpList yq sy2 (-37) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_4, Yf_42]; ring
  have hcy_3 : (b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 21) + b18 (yq 43) + b19 (yq 10) + b20 (yq 32)) - (6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList yq sy4 17 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_5 : (b21 (yq 14) + b22 (yq 29) + b23 (yq 4) + b24 (yq 9) + b25 (yq 24) + b26 (yq 34) + b27 (yq 39)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ -544 := by
    convert chainVal_zero_le_dpList yq sy5 (-544) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq44, Yf_47, Yf_41]; ring
  have hcy_6 : (b28 (yq 12) + b29 (yq 25) + b30 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13)) + (m5 (q 14) + m6 (q 29)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) + (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 34) + a11 (xq 48)) + (a12 (xq 13) + a13 (xq 6) + a14 (xq 20) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 21) + a18 (xq 43) + a19 (xq 10) + a20 (xq 32)) + (a21 (xq 14) + a22 (xq 29) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34) + a27 (xq 39)) + (a28 (xq 12) + a29 (xq 25) + a30 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) + (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 34) + b11 (yq 48)) + (b12 (yq 13) + b13 (yq 6) + b14 (yq 20) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 21) + b18 (yq 43) + b19 (yq 10) + b20 (yq 32)) + (b21 (yq 14) + b22 (yq 29) + b23 (yq 4) + b24 (yq 9) + b25 (yq 24) + b26 (yq 34) + b27 (yq 39)) + (b28 (yq 12) + b29 (yq 25) + b30 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a23 (xq 4) + b23 (yq 4)) + (m0 (q 5)) + (a8 (xq 6) + a13 (xq 6) + b8 (yq 6) + b13 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (a5 (xq 9) + a24 (xq 9) + b5 (yq 9) + b24 (yq 9)) + (a19 (xq 10) + b19 (yq 10)) + 0 + (a28 (xq 12) + b28 (yq 12)) + (m4 (q 13) + a9 (xq 13) + a12 (xq 13) + b9 (yq 13) + b12 (yq 13)) + (m5 (q 14) + a21 (xq 14) + b21 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a7 (xq 20) + a14 (xq 20) + b7 (yq 20) + b14 (yq 20)) + (m14 (q 21) + a17 (xq 21) + b17 (yq 21)) + (m16 (q 22)) + 0 + (a25 (xq 24) + b25 (yq 24)) + (a29 (xq 25) + b29 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m6 (q 29) + a6 (xq 29) + a22 (xq 29) + b6 (yq 29) + b22 (yq 29)) + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a20 (xq 32) + b20 (yq 32)) + (m10 (q 33)) + (a10 (xq 34) + a15 (xq 34) + a26 (xq 34) + b10 (yq 34) + b15 (yq 34) + b26 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a30 (xq 38) + b30 (yq 38)) + (a3 (xq 39) + a4 (xq 39) + a27 (xq 39) + b3 (yq 39) + b4 (yq 39) + b27 (yq 39)) + 0 + 0 + 0 + (m15 (q 43) + a18 (xq 43) + b18 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a11 (xq 48) + a16 (xq 48) + b11 (yq 48) + b16 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 16 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2 + 12 * Sx q 7 ^ 2 + 6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 12 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 16 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2 + 6 * Sy q 7 ^ 2 + 6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20 h27
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
  have hq44 : q 44 = 41 := Fin.ext (by simp [hq, h44])
  have hq27 : q 27 = 4 := Fin.ext (by simp [hq, h27])
  have hq19_47 : q 19 = 47 := by
    rcases h19 with h | h
    · exact absurd (hinj (h.trans h44.symm)) (by decide)
    · exact Fin.ext (by simp [hq, h])
  have hq29 : q 29 = 5 ∨ q 29 = 13 := by
    rcases h29 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq39 : q 39 = 1 ∨ q 39 = 7 := by
    rcases h39 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
    rcases h20 with h | h | h | h | h
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
  by_cases heq_34_14 : q 34 = 14
  · rcases hq39 with heq_39_1 | heq_39_7
    · exact L0.bound q hq11 hq17 hq19_47 hq23 hq27 heq_34_14 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29
    · exact L1.bound q hq11 hq17 hq19_47 hq23 hq27 heq_34_14 hq35 heq_39_7 hq41 hq44 hq47 hq20 hq29
  ·
    by_cases heq_34_2 : q 34 = 2
    · exact L2.bound q hq11 hq17 hq19_47 hq23 hq27 heq_34_2 hq35 hq41 hq44 hq47 hq20 hq29 hq39
    · exact L3.bound q hq11 hq17 hq19_47 hq23 hq27 hq35 hq41 hq44 hq47 hq20 hq29 hq39 heq_34_2 heq_34_14

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.solve
