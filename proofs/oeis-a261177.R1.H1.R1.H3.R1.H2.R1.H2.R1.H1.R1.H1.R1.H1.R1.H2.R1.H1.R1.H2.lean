import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2: closes g 27 = (0, 2) via 10 coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-72530) (-66386) (-64338) (-55276) 0 154880 1) (f7 (-33998) (-44494) 0 (-63049) 267904 0 0) (f7 1 1 (-65515) 271232 (-62904) 274560 1) (f7 0 (-58552) 463104 1 (-30545) (-47032) 200960) (f7 (-72530) 59927 (-72530) (-29150) 139392 (-50872) 1) (f7 467712 (-72530) (-48363) (-39476) 314496 (-72530) 472320) (f7 (-72530) 1 284544 (-40398) (-72530) 518400 (-58372))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 172366 0 250903 0) (f7 243150 157390 117356 106988 117356 157390 250805) (f7 188469 117356 85074 78802 85074 117356 190517) (f7 174261 105810 78802 72530 78802 105810 174261) (f7 190597 118072 85074 78802 85074 118072 192411) (f7 0 159928 118072 106424 118072 158107 0) (f7 0 0 191212 0 190274 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 4096 0 1024 0) (f7 12288 8960 6144 3840 2048 768 0) (f7 12544 9216 6400 4096 2304 1024 256) (f7 13312 9984 7168 4864 3072 1792 1024) (f7 14592 11264 8448 6144 4352 3072 2304) (f7 0 13056 10240 7936 6144 4864 0) (f7 0 0 12544 0 8448 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 (-21705) 0) (f7 (-3072) 768 (-1002) (-5661) (-1002) 1302 (-21606)) (f7 (-1894) (-1002) (-3306) (-4074) (-12164) (-1821) 2838) (f7 (-1894) (-1770) (-4074) (-28036) (-20100) (-1770) (-1894)) (f7 (-4023) (-2538) (-12164) (-20100) (-12164) (-1002) (-5837)) (f7 0 (-1770) (-2538) (-1770) (-1002) 1302 0) (f7 0 0 (-234) 0 (-3699) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 2538 0 (-19167) 0) (f7 2538 3306 717 (-3123) 717 5734 0) (f7 4842 2538 1770 1894 (-9626) 4966 0) (f7 2538 768 0 768 2662 (-1946) 644) (f7 (-1485) 0 (-9626) 0 (-9626) 5734 0) (f7 0 768 0 768 0 6912 0) (f7 0 0 (-2099) 0 (-1161) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-151052) 0 (-128246) 0) (f7 (-157529) (-152281) (-160758) (-165878) (-159734) (-151257) (-130294)) (f7 (-151052) (-160451) (-176681) (-185897) (-175657) (-159427) (-138998)) (f7 (-152588) (-164649) (-186153) (-195369) (-185129) (-163625) (-138486)) (f7 (-153334) (-161321) (-176835) (-186051) (-175811) (-160297) (-141046)) (f7 0 (-155382) (-162038) (-165878) (-161014) (-152537) 0) (f7 0 0 (-155382) 0 (-153420) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-8192) 0 0 0) (f7 (-17408) (-16896) (-15360) (-12800) (-10240) (-6656) (-2048)) (f7 (-20992) (-20480) (-18944) (-17408) (-14848) (-11264) (-6656)) (f7 (-23552) (-23040) (-22528) (-20992) (-18432) (-14848) (-10240)) (f7 (-25088) (-25600) (-25088) (-23552) (-20992) (-17408) (-12800)) (f7 0 (-27136) (-26624) (-25088) (-22528) (-18944) 0) (f7 0 0 (-27136) 0 (-23040) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 19200 0 9984 0) (f7 40704 30720 22272 15360 9984 6144 3840) (f7 38400 28416 19968 13056 7680 3840 1536) (f7 37632 27648 19200 12288 6912 3072 768) (f7 38400 28416 19968 13056 7680 3840 1536) (f7 0 30720 22272 15360 9984 6144 0) (f7 0 0 26112 0 13824 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-11854) 0 52914 0) (f7 (-8526) (-1358) (-9964) (-33260) 9579 (-11470) 56520) (f7 (-11598) (-19077) (-35436) (-62828) (-15893) (-29189) 47794) (f7 (-13112) (-23254) (-44886) (-72278) (-25343) (-33366) 48328) (f7 (-14136) (-20204) (-35845) (-63237) (-16303) (-30316) 45490) (f7 0 (-7992) (-14776) (-36792) 4766 (-16283) 0) (f7 0 0 2248 0 22728 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-10930) 0 18232 0) (f7 (-43208) (-36040) (-27314) (-18098) (-6834) 6478 21838) (f7 (-46280) (-39602) (-32434) (-23218) (-11954) 1358 16718) (f7 (-47794) (-42674) (-35506) (-26290) (-15026) (-1714) 13646) (f7 (-48818) (-43698) (-36530) (-27314) (-16050) (-2738) 12622) (f7 0 (-42674) (-35506) (-26290) (-15026) (-1714) 0) (f7 0 0 (-32434) 0 (-11954) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 59964 0 55414 0) (f7 53688 65850 59964 25751 52024 51032 52024) (f7 52539 34045 7201 (-1894) 6263 33539 49047) (f7 49498 28342 (-3776) (-12871) (-4714) 27836 48055) (f7 59895 35222 9095 0 47986 48055 49047) (f7 0 53941 32447 28728 48979 51032 0) (f7 0 0 51956 0 51956 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 20994 0 24485 0) (f7 23876 34341 938 23493 0 19523 20516) (f7 21030 29379 (-24308) 20516 (-25246) 16546 17539) (f7 31364 (-3167) (-35285) (-44380) (-36222) 15554 16546) (f7 28386 23424 (-22414) 17470 (-23352) 16546 17539) (f7 0 18208 938 (-2781) 0 19523 0) (f7 0 0 20447 0 20447 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 (-50604) 0) (f7 (-42851) (-285) 0 1792 0 (-2048) 0) (f7 (-2048) 0 1178 (-2918) 2048 0 (-21321)) (f7 (-870) 1178 (-2918) (-7014) 3226 1178 (-870)) (f7 1178 (-717) 1331 3226 1178 (-717) (-23216)) (f7 0 (-2765) (-717) 1331 (-717) (-9648) 0) (f7 0 0 (-22016) 0 1331 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-534) 0 4813 0) (f7 (-17558) 2765 717 (-1331) 717 2765 870) (f7 (-3196) 717 (-1178) (-14490) (-7322) 717 (-1178)) (f7 870 (-1178) (-14490) (-21658) (-14490) (-1178) 870) (f7 (-5325) 0 (-7322) (-14490) (-7322) 0 2048) (f7 0 2048 0 (-1792) 0 285 0) (f7 0 0 (-5939) 0 2048 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-11542) 0 (-46559) 0) (f7 (-38806) (-7446) (-51) (-563) (-51) (-7446) (-51)) (f7 1536 (-51) 2253 (-5018) (-410) (-51) 614) (f7 (-768) 1536 0 0 2918 614 (-1690)) (f7 (-3072) (-768) 0 2304 (-410) (-768) (-20707)) (f7 0 (-3072) (-768) 0 (-768) (-2589) 0) (f7 0 0 (-19507) 0 739 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 1565 0 5376 0) (f7 (-13411) 2589 768 0 768 3072 5376) (f7 3072 768 (-8806) (-16486) (-8806) 768 3072) (f7 1690 (-614) (-16486) (-24166) (-16486) (-1536) 768) (f7 (-2714) 51 (-8806) (-16486) (-8806) 51 (-1536)) (f7 0 2355 51 (-2253) 51 2355 0) (f7 0 0 (-3328) 0 (-2390) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 1437 0) (f7 0 0 0 0 0 2875 1437) (f7 0 0 0 0 0 0 5749) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 2560 0 2560 0) (f7 0 1280 (-11885) 1280 2560 1280 2560) (f7 (-1280) 0 (-1280) 0 1280 0 1280) (f7 (-2560) (-1280) 0 1280 0 (-1280) (-2560)) (f7 (-3840) (-2560) (-1280) 0 (-1280) (-2560) (-3840)) (f7 0 (-2155) (-875) (-19528) (-2560) (-3840) 0) (f7 0 0 (-2155) 0 (-2155) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1685) 0 (-1685) 0) (f7 0 (-1280) (-31490) (-41138) (-32215) (-2965) (-1685)) (f7 (-1280) (-2560) (-3840) (-5120) (-3840) (-2560) (-1280)) (f7 (-11728) (-39250) (-73554) (-3840) (-5120) (-3840) (-2560)) (f7 (-6400) (-5120) (-59846) (-5120) (-3840) (-33202) (-3840)) (f7 0 (-6400) (-7680) (-42205) (-5120) (-6400) 0) (f7 0 0 (-6400) 0 (-6400) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6678) 0 (-37599) 0) (f7 717 (-2099) 717 3533 717 (-2099) 717) (f7 (-2099) 717 (-2099) 717 3533 717 439) (f7 (-922) 358 717 3533 4710 1894 (-8572)) (f7 (-2816) 0 2816 4710 2816 0 (-1690)) (f7 0 (-2816) 0 (-256) 0 (-4323) 0) (f7 0 0 (-13619) 0 (-256) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 3072 0 (-15817) 0) (f7 (-8064) 2816 0 (-1894) (-2077) 2816 5632) (f7 1690 0 (-2816) (-23428) (-2816) (-2077) 2816) (f7 922 (-1894) (-23428) (-1894) (-23428) (-358) 922) (f7 (-439) (-717) (-14724) (-23428) 2099 (-717) 2099) (f7 0 2099 (-2794) (-3533) (-717) 2099 0) (f7 0 0 2099 0 2099 0 0)
private def a0 : Fin 7 → ℤ := f7 (-5168) 1623 1775 463 (-120) (-790) (-638)
private def a1 : Fin 7 → ℤ := f7 3083 717 2564 1253 670 0 151
private def a2 : Fin 7 → ℤ := f7 771 512 (-102) (-1382) (-1894) (-1648) (-2160)
private def b0 : Fin 7 → ℤ := f7 (-57182) (-60375) (-56929) (-60122) (-55991) (-59869) (-55738)
private def b1 : Fin 7 → ℤ := f7 2687 (-505) 2940 (-253) 3878 0 4131
private def b2 : Fin 7 → ℤ := f7 512 0 (-173) 253 765 1443 1955
private def a3 : Fin 7 → ℤ := f7 (-22) 0 (-395) (-592) (-592) (-395) 0
private def a4 : Fin 7 → ℤ := f7 (-8419) 1203 0 (-179) (-870) (-947) (-1638)
private def a5 : Fin 7 → ℤ := f7 691 0 (-691) (-768) (-1459) (-7014) (-2842)
private def a6 : Fin 7 → ℤ := f7 2842 2150 2074 1382 691 0 (-77)
private def a7 : Fin 7 → ℤ := f7 (-8624) 691 0 (-691) (-1382) (-1459) (-4915)
private def b3 : Fin 7 → ℤ := f7 (-17614) (-17614) (-17614) (-17614) (-17614) (-7404) (-7404)
private def b4 : Fin 7 → ℤ := f7 (-69173) (-58962) (-58962) (-58962) (-58962) (-58962) (-69173)
private def b5 : Fin 7 → ℤ := f7 27829 27829 27829 27829 27829 27829 27829
private def b6 : Fin 7 → ℤ := f7 (-27829) (-27829) (-27829) (-27829) (-27829) (-27829) (-27829)
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-49104) (-55171) (-48950) (-48873) (-50077) (-48873) (-48950)
private def a9 : Fin 7 → ℤ := f7 (-154) (-230) (-154) (-77) 0 77 0
private def a10 : Fin 7 → ℤ := f7 (-307) (-230) (-307) (-230) (-307) (-230) (-154)
private def a11 : Fin 7 → ℤ := f7 0 (-77) 0 (-77) 0 77 154
private def a12 : Fin 7 → ℤ := f7 (-538) (-154) (-77) 0 (-77) 0 (-230)
private def a13 : Fin 7 → ℤ := f7 (-1513) (-233) (-117) 0 117 1397 1513
private def a14 : Fin 7 → ℤ := f7 (-1630) (-350) (-233) (-117) 0 1280 1397
private def a15 : Fin 7 → ℤ := f7 (-6789) 1630 1710 1863 993 2193 4540
private def b8 : Fin 7 → ℤ := f7 (-16634) (-16986) (-20117) (-20197) (-19392) (-19472) (-18448)
private def b9 : Fin 7 → ℤ := f7 18448 13940 14964 14885 15690 15610 12478
private def b10 : Fin 7 → ℤ := f7 3563 3483 1024 0 1024 944 (-10547)
private def a16 : Fin 7 → ℤ := f7 3456 0 3610 1284 4019 4096 4173
private def a17 : Fin 7 → ℤ := f7 (-3814) (-3738) (-5018) (-4941) (-4864) (-4787) (-4582)
private def a18 : Fin 7 → ℤ := f7 (-63160) (-62956) (-62879) (-62802) (-62597) (-62392) (-62316)
private def a19 : Fin 7 → ℤ := f7 62546 62751 62956 62700 63109 63314 63519
private def a20 : Fin 7 → ℤ := f7 (-973) (-768) (-1126) (-614) (-410) (-205) (-1741)
private def a21 : Fin 7 → ℤ := f7 (-563) (-358) (-154) (-410) 0 205 410
private def b11 : Fin 7 → ℤ := f7 0 (-11648) (-17152) (-1536) (-36694) (-1536) (-61440)
private def b12 : Fin 7 → ℤ := f7 0 (-512) 0 512 1024 1536 1024
private def b13 : Fin 7 → ℤ := f7 0 512 0 (-512) 0 512 0
private def b14 : Fin 7 → ℤ := f7 59628 60140 60652 60140 59628 59116 45526
private def b15 : Fin 7 → ℤ := f7 (-62188) (-61676) (-62188) (-62700) (-62188) (-61676) (-62188)
private def b16 : Fin 7 → ℤ := f7 0 (-512) (-1309) (-512) 0 (-512) (-1024)
private def a22 : Fin 7 → ℤ := f7 2918 700 273 939 0 1263 324
private def a23 : Fin 7 → ℤ := f7 (-324) (-1263) (-2031) (-2304) (-3243) (-1980) (-2918)
private def a24 : Fin 7 → ℤ := f7 1980 1041 768 0 (-1212) 324 (-614)
private def b17 : Fin 7 → ℤ := f7 (-77279) (-63229) (-63314) (-64167) (-63314) (-63229) (-77279)
private def b18 : Fin 7 → ℤ := f7 (-14819) (-13965) (-15787) (-14904) (-14819) (-13965) (-14819)
private def b19 : Fin 7 → ℤ := f7 0 853 0 (-85) 0 853 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b13 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b14 (yIdx s)
  | 10 => a15 (xIdx s) + b10 (yIdx s)
  | 12 => a22 (xIdx s) + b17 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b11 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m14 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b8 (yIdx s)
  | 22 => m17 s
  | 24 => a20 (xIdx s) + b15 (yIdx s)
  | 25 => a23 (xIdx s) + b18 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b12 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b16 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b19 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b9 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 64 * ((4 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -256 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 192 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -155894 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 192 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 248 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 67517 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 359 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 5 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 320 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -5120 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 7 * s ^ 2), (7, a2, 0, fun s => 128 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 33 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 24 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 172 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1078 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 19 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -49102 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 6, fun s => 320 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1397 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 128 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 384 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 7 * s ^ 2), (7, b2, 2, fun s => 128 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -51859 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -66366 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b8, 0, fun _ => 0), (43, b9, 0, fun _ => 0), (10, b10, 0, fun s => 320 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b11, 6, fun _ => 0), (29, b12, 0, fun _ => 0), (4, b13, 0, fun _ => 0), (9, b14, 0, fun _ => 0), (24, b15, 0, fun _ => 0), (34, b16, 0, fun s => 128 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b17, 0, fun _ => 0), (25, b18, 0, fun _ => 0), (38, b19, 0, fun s => 384 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -77279 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2523008 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 5136819 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7659827 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -256 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_4, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_4, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 192 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -155894 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 248 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 67517 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 359 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 5 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 320 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -5120 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (7 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2) ≤ 33 := by
    convert chainVal_zero_le_dpList xq sx0 33 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (24 * Sx q 21 ^ 2 + 172 * Sx q 7 ^ 2) ≤ -1078 := by
    convert chainVal_zero_le_dpList xq sx1 (-1078) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (19 * Sx q 7 ^ 2) ≤ -49102 := by
    convert chainVal_zero_le_dpList xq sx2 (-49102) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (320 * Sx q 11 ^ 2) ≤ 1397 := by
    convert chainVal_zero_le_dpList xq sx3 1397 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (7 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2) ≤ -51859 := by
    convert chainVal_zero_le_dpList yq sy0 (-51859) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ -66366 := by
    convert chainVal_zero_le_dpList yq sy1 (-66366) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_3 : (b8 (yq 21) + b9 (yq 43) + b10 (yq 10)) - (320 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b11 (yq 14) + b12 (yq 29) + b13 (yq 4) + b14 (yq 9) + b15 (yq 24) + b16 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b17 (yq 12) + b18 (yq 25) + b19 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ -77279 := by
    convert chainVal_zero_le_dpList yq sy5 (-77279) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 21) + b9 (yq 43) + b10 (yq 10)) + (b11 (yq 14) + b12 (yq 29) + b13 (yq 4) + b14 (yq 9) + b15 (yq 24) + b16 (yq 34)) + (b17 (yq 12) + b18 (yq 25) + b19 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b13 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b14 (yq 9)) + (a15 (xq 10) + b10 (yq 10)) + 0 + (a22 (xq 12) + b17 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b11 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m14 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b8 (yq 21)) + (m17 (q 22)) + 0 + (a20 (xq 24) + b15 (yq 24)) + (a23 (xq 25) + b18 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b12 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b16 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b19 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b9 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 192 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 248 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 359 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 320 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 24 * Sx q 21 ^ 2 + 172 * Sx q 7 ^ 2 + 19 * Sx q 7 ^ 2 + 320 * Sx q 11 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 7 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 320 * Sy q 11 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 1280 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_3, hcy_4, hcy_5]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-15727) (-14191) (-13679) (-11481) (-12846) 30976 (-12569)) (f7 (-6148) (-9081) 1 (-12568) 66976 1 1) (f7 1 0 (-14702) 67808 (-12889) 68640 0) (f7 1 0 115776 (-14382) (-9273) (-9166) 50240) (f7 (-15727) 0 (-15727) (-8845) 34848 (-9582) 0) (f7 116928 (-15727) (-10116) (-7364) 78624 (-15727) 118080) (f7 (-15727) 3939 71136 37440 (-15727) 129600 (-12536))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 40932 0 60441 0) (f7 58321 37188 27001 24409 27001 0 60271) (f7 44740 27001 18863 17295 18863 27001 45199) (f7 41049 24047 17295 15727 17295 24047 41049) (f7 45049 27044 18863 17295 18863 27044 45508) (f7 0 37508 27151 24153 27044 36932 0) (f7 0 0 45156 0 44893 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 14503 0 13991 0) (f7 16295 15591 15015 14567 14247 0 13991) (f7 16487 15783 15207 14759 14439 14247 14183) (f7 16807 16103 15527 15079 14759 14567 14503) (f7 17255 16551 15975 15527 15207 15015 14951) (f7 0 17127 16551 16103 15783 15591 0) (f7 0 0 17255 0 16487 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 117 0 (-5184) 0) (f7 309 309 117 (-1120) (-160) 0 (-5013)) (f7 693 501 (-75) (-4661) (-2677) 501 0) (f7 459 (-757) (-4661) (-6645) (-4661) (-757) 0) (f7 (-11) (-203) (-2677) (-267) (-2677) 501 0) (f7 0 (-11) (-203) (-864) (-203) 1077 0) (f7 0 0 373 0 1077 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 203 0 (-5099) 0) (f7 (-117) 395 (-75) (-1035) (-75) 0 (-4928)) (f7 459 267 (-2592) (-4576) (-309) (-75) 1227) (f7 267 (-672) (-4576) (-6560) (-4576) 75 1035) (f7 75 (-117) (-2592) (-4576) (-309) (-117) (-821)) (f7 0 75 (-224) (-779) 75 651 0) (f7 0 0 (-469) 0 (-206) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1017) 0 1692 0) (f7 (-3633) (-2532) (-4569) (-2596) (-4313) 0 1180) (f7 (-3556) (-5849) (-9935) (-8985) (-9679) (-5689) (-484)) (f7 (-4495) (-7524) (-12996) (-12047) (-12740) (-7364) (-964)) (f7 (-4580) (-6607) (-10649) (-9700) (-10393) (-6447) (-1508)) (f7 0 (-5092) (-6959) (-4580) (-6596) (-4356) 0) (f7 0 0 (-5092) 0 (-4573) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 3172 0 5220 0) (f7 868 996 1380 2020 2660 0 4708) (f7 (-28) 100 484 868 1508 2404 3556) (f7 (-668) (-540) (-412) (-28) 612 1508 2660) (f7 (-1052) (-1180) (-1052) (-668) (-28) 868 2020) (f7 0 (-1564) (-1436) (-1052) (-412) 484 0) (f7 0 0 (-1564) 0 (-540) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 4800 0 2496 0) (f7 10176 7680 5568 3840 2496 0 960) (f7 9600 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 1536 0) (f7 0 0 6528 0 3456 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6464) 0 0 0) (f7 0 0 (-4552) (-11688) (-12456) 0 0) (f7 0 (-3395) (-9995) (-18155) (-17899) (-3971) (-15507)) (f7 0 (-4131) (-12117) (-20277) (-20021) (-4707) (-15048)) (f7 0 (-3128) (-9685) (-17845) (-17589) (-3704) (-15507)) (f7 0 0 (-4381) (-11112) (-12179) 0 0) (f7 0 0 0 0 (-7641) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 2989 0 1993 0) (f7 6104 48 (-4328) (-5788) (-4591) 0 996) (f7 1081 (-3792) (-10217) (-12701) (-10480) 0 249) (f7 373 2368 (-13047) (-15531) 0 (-5554) 0) (f7 1081 1620 (-9907) (-12392) (-10170) 0 249) (f7 0 1371 (-4214) 375 (-4371) 249 0) (f7 0 0 873 0 873 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 13160 0 12163 0) (f7 13490 14904 13160 11914 11167 0 11167) (f7 15029 13784 12412 11167 (-309) 6060 10420) (f7 10544 6314 11791 10918 10170 9921 10170) (f7 11252 11791 263 10794 0 10170 10420) (f7 0 11542 10794 10545 10794 10918 0) (f7 0 0 11044 0 11044 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 661 0 (-12043) 0) (f7 (-9923) (-1749) 661 661 768 0 (-11872)) (f7 (-4117) 661 1173 0 1024 661 (-4576)) (f7 (-3019) 1024 1536 (-1024) 1536 1024 0) (f7 (-4427) 619 1024 0 1131 619 1131) (f7 0 (-2069) 512 917 619 107 0) (f7 0 0 (-4533) 0 (-4270) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1109) 0 (-7179) 0) (f7 (-5059) (-107) (-619) (-1387) (-619) 0 (-7008)) (f7 (-1131) (-619) (-2560) (-4352) (-2560) (-619) (-107)) (f7 (-619) (-1024) (-4352) (-1024) (-4352) (-1024) (-512)) (f7 (-149) (-661) (-1024) (-4352) (-1173) (-661) (-149)) (f7 0 (-256) (-768) (-661) (-661) (-149) 0) (f7 0 0 (-1973) 0 (-149) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3563) 0 (-12192) 0) (f7 (-512) (-1088) (-512) (-640) (-512) 0 (-512)) (f7 (-4651) (-512) (-21) (-1685) (-533) (-512) (-1088)) (f7 (-3680) (-21) (-1685) (-2837) 43 (-21) (-512)) (f7 21 (-555) (-533) (-1685) (-533) (-555) (-1131)) (f7 0 (-2859) (-576) 0 (-555) (-2283) 0) (f7 0 0 (-5067) 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 576 0 (-4981) 0) (f7 1707 1131 555 (-341) 576 0 (-4811)) (f7 1088 555 533 (-3691) 533 555 (-21)) (f7 512 21 (-3691) (-5611) 597 21 555) (f7 1088 512 533 (-3691) (-1771) 512 (-512)) (f7 0 1088 405 (-85) 512 1088 0) (f7 0 0 1088 0 1088 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 3456 0 384 0) (f7 14208 9984 6528 3840 1920 0 384) (f7 15360 11136 7680 4992 3072 1920 1536) (f7 17280 13056 9600 6912 4992 3840 3456) (f7 19968 15744 12288 9600 7680 6528 6144) (f7 0 19200 15744 13056 11136 9984 0) (f7 0 0 19968 0 15360 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 1600 0 1600 0) (f7 960 640 (-2367) 1280 960 0 1600) (f7 1280 960 1280 (-9837) 640 960 640) (f7 960 640 (-10324) 640 (-9991) 640 320) (f7 640 320 640 320 0 (-2869) (-309)) (f7 0 640 (-3796) 0 320 (-309) 0) (f7 0 0 640 0 640 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 1269 0 1269 0) (f7 2219 1589 1269 1589 (-5987) 0 1269) (f7 1589 1269 1589 1269 (-13240) 1269 949) (f7 1269 (-8773) 1269 (-20639) (-17016) 949 629) (f7 309 (-7067) 949 (-17503) 309 629 0) (f7 0 309 (-4841) (-6701) (-4401) 949 0) (f7 0 0 309 0 309 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 13073 0 18705 0) (f7 7441 5329 4625 5329 7441 0 15889) (f7 1105 (-1007) (-1711) (-1007) 1105 4625 9553) (f7 (-3823) (-5935) (-6639) (-5935) (-3823) (-303) 4625) (f7 (-7343) (-9455) (-10159) (-9455) (-7343) (-3823) 1105) (f7 0 (-11567) (-12271) (-11567) (-9455) (-5935) 0) (f7 0 0 (-12975) 0 (-10159) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-1898) 202 309 68 0 (-61) 46
private def a1 : Fin 7 → ℤ := f7 163 (-1690) 209 (-33) (-100) (-162) (-54)
private def a2 : Fin 7 → ℤ := f7 9 (-64) 0 (-181) (-309) (-181) (-208)
private def b0 : Fin 7 → ℤ := f7 270 (-318) 325 (-263) 588 0 643
private def b1 : Fin 7 → ℤ := f7 (-954) (-2922) (-899) (-1487) (-636) (-1224) (-581)
private def b2 : Fin 7 → ℤ := f7 128 0 128 55 183 373 128
private def a3 : Fin 7 → ℤ := f7 0 139 0 (-345) (-484) (-377) (-516)
private def a4 : Fin 7 → ℤ := f7 (-139) 0 (-139) (-32) (-75) 64 (-75)
private def a5 : Fin 7 → ℤ := f7 (-113) 15 2948 3087 2745 3055 2710
private def a6 : Fin 7 → ℤ := f7 (-3257) (-3396) (-3257) (-3300) (-3241) (-3332) (-3193)
private def a7 : Fin 7 → ℤ := f7 (-373) 43 (-48) 0 (-32) 107 (-309)
private def b3 : Fin 7 → ℤ := f7 (-2127) (-2041) (-2233) (-2148) (-2127) 327 412
private def b4 : Fin 7 → ℤ := f7 (-2347) 107 (-85) 0 21 107 (-85)
private def b5 : Fin 7 → ℤ := f7 (-107) (-85) 0 (-192) (-107) (-85) 0
private def b6 : Fin 7 → ℤ := f7 107 (-85) 0 21 107 (-85) 0
private def b7 : Fin 7 → ℤ := f7 (-107) 85 (-107) (-21) 0 85 (-107)
private def a8 : Fin 7 → ℤ := f7 107 53 0 (-53) (-107) (-160) (-213)
private def a9 : Fin 7 → ℤ := f7 267 213 160 107 53 0 (-53)
private def a10 : Fin 7 → ℤ := f7 0 (-53) (-107) (-160) (-213) (-267) (-320)
private def a11 : Fin 7 → ℤ := f7 267 213 160 107 53 0 (-53)
private def a12 : Fin 7 → ℤ := f7 0 160 107 53 0 (-53) (-213)
private def b8 : Fin 7 → ℤ := f7 (-7229) (-7229) (-7229) (-7229) (-8179) (-7229) (-5971)
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 (-1259) (-1259) (-1259) (-1259) (-1259) 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-2251) 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 (-320) 0 320 640 960 1280 1600
private def a14 : Fin 7 → ℤ := f7 (-320) 0 320 640 960 (-1628) 1600
private def a15 : Fin 7 → ℤ := f7 320 640 807 913 1600 1920 2240
private def b13 : Fin 7 → ℤ := f7 (-3021) (-3188) (-3355) (-3521) (-3688) (-3855) (-3599)
private def b14 : Fin 7 → ℤ := f7 833 244 500 333 167 0 (-167)
private def b15 : Fin 7 → ℤ := f7 (-589) (-1000) (-769) (-1089) (-833) (-1000) (-1960)
private def a16 : Fin 7 → ℤ := f7 1589 776 821 0 512 456 629
private def a17 : Fin 7 → ℤ := f7 323 0 (-445) (-768) (-755) (-811) (-637)
private def a18 : Fin 7 → ℤ := f7 (-171) (-43) (-64) 64 85 213 43
private def a19 : Fin 7 → ℤ := f7 (-917) (-2816) (-1312) (-683) (-597) (-576) (-448)
private def a20 : Fin 7 → ℤ := f7 853 981 1003 1088 1152 1237 619
private def a21 : Fin 7 → ℤ := f7 (-875) (-896) (-725) (-640) (-619) (-491) (-619)
private def b16 : Fin 7 → ℤ := f7 (-441) (-1868) (-665) 4551 7239 (-1292) 14607
private def b17 : Fin 7 → ℤ := f7 (-11919) (-10255) (-8079) (-5391) (-2193) 1977 2983
private def b18 : Fin 7 → ℤ := f7 (-3787) (-384) (-512) (-640) (-512) (-384) (-3787)
private def b19 : Fin 7 → ℤ := f7 128 160 384 (-2997) 128 0 (-3403)
private def b20 : Fin 7 → ℤ := f7 0 128 0 (-128) 0 128 0
private def b21 : Fin 7 → ℤ := f7 (-384) (-512) (-640) (-512) (-494) (-512) (-640)
private def a22 : Fin 7 → ℤ := f7 (-2869) 53 0 171 (-75) 309 64
private def a23 : Fin 7 → ℤ := f7 (-21) (-11) (-64) 107 (-139) 245 0
private def a24 : Fin 7 → ℤ := f7 139 (-107) 64 11 21 149 (-89)
private def b22 : Fin 7 → ℤ := f7 (-13348) (-13337) (-13348) (-13583) (-13348) (-13337) (-13348)
private def b23 : Fin 7 → ℤ := f7 (-235) 0 (-235) (-245) (-235) 0 (-235)
private def b24 : Fin 7 → ℤ := f7 0 235 0 (-11) 0 235 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m14 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 4 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 13927 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 62 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10822 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 80 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1590 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m17 s0 - 176 * ((-6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ -12975 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -35 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 34 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 4 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 13 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 56 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 6, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1600 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun s => 28 * s ^ 2), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 717 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 310 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 26 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 48 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 520 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -5971 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -3854 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun s => 64 * s ^ 2), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -13347 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 679509 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1157538 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq45 : q 45 = 4) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1837047 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 13927 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_12, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_12, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 62 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 10822 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 1590 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m17 (q 22) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -12975 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_4, Yf_4]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (1 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -35 := by
    convert chainVal_zero_le_dpList xq sx0 (-35) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (34 * Sx q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx1 4 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (13 * Sx q 7 ^ 2) ≤ 56 := by
    convert chainVal_zero_le_dpList xq sx2 56 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (80 * Sx q 11 ^ 2) ≤ 1600 := by
    convert chainVal_zero_le_dpList xq sx3 1600 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (28 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 717 := by
    convert chainVal_zero_le_dpList xq sx4 717 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 310 := by
    convert chainVal_zero_le_dpList xq sx5 310 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (1 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy0 26 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 520 := by
    convert chainVal_zero_le_dpList yq sy1 520 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ -5971 := by
    convert chainVal_zero_le_dpList yq sy2 (-5971) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (80 * Sy q 11 ^ 2) ≤ -3854 := by
    convert chainVal_zero_le_dpList yq sy3 (-3854) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -13347 := by
    convert chainVal_zero_le_dpList yq sy5 (-13347) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m14 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + 0 + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 62 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 34 * Sx q 7 ^ 2 + 13 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 28 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-984) (-792) (-728) (-440) 0 3872 0) (f7 337 (-326) 1 (-599) 8372 0 0) (f7 1 1153 (-2182) 8476 (-712) 8580 0) (f7 618 0 14472 (-664) (-196) 72 6280) (f7 (-984) 3771 (-984) 961 4356 1111 680) (f7 14616 (-984) (-200) 102 9828 (-984) 14760) (f7 (-984) 497 8892 3744 (-984) 16200 (-568))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 4068 4520 6395 0) (f7 6194 3616 2380 2056 2380 0 6395) (f7 4552 2380 1376 1180 1376 2380 4696) (f7 4116 2024 1180 984 1180 2024 4196) (f7 4662 2412 1376 1180 1376 2412 4839) (f7 0 3710 2412 2056 2412 0 0) (f7 0 0 4694 0 4694 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 64 24 0 0) (f7 288 200 128 72 32 0 0) (f7 312 224 152 96 56 32 24) (f7 352 264 192 136 96 72 64) (f7 408 320 248 192 152 128 120) (f7 0 392 320 264 224 0 0) (f7 0 0 408 0 312 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 254 278 (-297) 0) (f7 254 278 240 46 240 0 432) (f7 264 240 216 (-410) (-162) 166 70) (f7 240 78 (-410) (-658) (-410) 78 126) (f7 168 144 (-162) 96 (-162) 134 312) (f7 0 168 144 46 144 0 0) (f7 0 0 216 0 72 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-144) (-120) (-695) 0) (f7 (-96) (-120) (-232) (-352) (-232) 0 0) (f7 (-168) (-232) (-560) (-808) (-560) (-232) (-24)) (f7 (-192) (-320) (-808) (-1056) (-808) (-320) (-48)) (f7 (-230) (-254) (-560) (-808) (-560) (-264) (-38)) (f7 0 (-230) (-254) (-230) (-264) 0 0) (f7 0 0 (-182) 0 (-326) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 91 (-159) 368 0) (f7 (-429) (-367) (-647) (-397) (-519) 0 304) (f7 (-288) (-632) (-1144) (-1022) (-1016) (-320) 64) (f7 (-368) (-792) (-1464) (-1342) (-1336) (-480) 48) (f7 (-416) (-682) (-1162) (-1040) (-1034) (-370) (-97)) (f7 0 (-480) (-698) (-416) (-570) 0 0) (f7 0 0 (-480) 0 (-352) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-256) (-144) 0 0) (f7 (-544) (-528) (-480) (-400) (-320) 0 (-64)) (f7 (-656) (-640) (-592) (-544) (-464) (-352) (-208)) (f7 (-736) (-720) (-704) (-656) (-576) (-464) (-320)) (f7 (-784) (-800) (-784) (-736) (-656) (-544) (-400)) (f7 0 (-848) (-832) (-784) (-704) 0 0) (f7 0 0 (-848) 0 (-720) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 1161 1577 1577 0) (f7 1548 1514 555 11 555 0 1577) (f7 1577 1137 (-54) (-726) (-54) (-310) 50) (f7 1577 1057 (-294) (-966) (-294) (-390) 114) (f7 1577 1215 56 (-616) 56 (-232) 17) (f7 0 1577 680 168 680 0 0) (f7 0 0 1577 0 1577 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 288 66 160 0) (f7 800 149 288 (-849) (-593) 0 32) (f7 576 (-409) (-1384) 32 (-64) (-632) (-64)) (f7 416 256 (-1720) (-2104) (-96) (-128) (-96)) (f7 49 (-362) 64 (-1689) (-1305) (-96) (-128)) (f7 0 128 32 0 32 0 0) (f7 0 0 64 0 64 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 33 161 256 0) (f7 896 608 (-551) (-806) (-551) 0 128) (f7 176 (-249) (-1288) (-1672) (-1288) (-536) 32) (f7 576 (-425) (-1624) (-2008) (-1624) (-712) 0) (f7 145 (-202) 224 (-1593) (-1209) 0 32) (f7 0 288 (-457) 160 (-457) 0 0) (f7 0 0 160 0 160 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 1031 903 0 0) (f7 201 1159 1423 1487 1423 0 0) (f7 871 1423 1487 1551 1487 1423 727) (f7 1391 1455 1423 1199 1327 1455 903) (f7 1327 1391 1455 1327 1455 1391 583) (f7 0 1065 1391 1423 1391 0 0) (f7 0 0 729 0 729 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1359) (-1431) (-2046) 0) (f7 (-1845) (-1367) (-1391) (-1423) (-1391) 0 (-1263)) (f7 (-1327) (-1391) (-1647) (-1391) (-1647) (-1391) (-1327)) (f7 (-1447) (-1455) (-1871) (-2095) (-1423) (-1455) (-1527)) (f7 (-1573) (-1423) (-1647) (-1871) (-1487) (-1423) (-1359)) (f7 0 (-1359) (-1423) (-1487) (-1423) 0 0) (f7 0 0 (-1605) 0 (-1359) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 32 (-408) (-1263) 0) (f7 32 (-184) 32 16 32 0 32) (f7 (-40) 32 16 (-56) 16 32 64) (f7 0 72 (-56) (-272) (-128) 64 (-8)) (f7 (-550) 0 16 (-56) 16 0 (-72)) (f7 0 (-72) 0 16 0 0 0) (f7 0 0 (-72) 0 16 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 56 72 144 0) (f7 144 72 0 (-16) 0 0 (-527)) (f7 72 0 (-304) (-544) (-304) 0 72) (f7 8 (-64) (-544) 128 0 (-72) 0) (f7 (-64) (-32) (-16) (-544) (-304) (-32) 40) (f7 0 40 (-32) (-16) (-32) 0 0) (f7 0 0 40 0 40 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 1641 1401 1257 0) (f7 2985 2457 2025 1689 1449 0 1257) (f7 3129 2601 2169 1833 1593 1449 1401) (f7 3369 2841 2409 2073 1833 1689 1641) (f7 3705 3177 2745 2409 2169 2025 1977) (f7 0 3609 3177 2841 2601 0 0) (f7 0 0 3705 0 3129 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 240 280 320 0) (f7 319 280 240 (-480) 160 0 240) (f7 199 (-281) 280 (-1209) (-841) 160 200) (f7 80 120 160 200 160 40 0) (f7 40 80 40 80 40 (-80) (-120)) (f7 0 (-40) (-378) 40 0 0 0) (f7 0 0 (-40) 0 40 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 1321 1361 1401 0) (f7 1481 951 312 1281 1321 0 1321) (f7 1281 1241 (-577) (-1000) (-577) 1241 1281) (f7 1161 (-17) (-1049) 1121 (-1049) 0 1162) (f7 1080 1161 1201 (-1040) (-617) 240 944) (f7 0 1041 223 1121 1081 0 0) (f7 0 0 1041 0 1121 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-168) 272 888 0) (f7 (-520) (-608) (-520) (-256) 184 0 1592) (f7 (-432) (-520) (-432) (-168) 272 888 1680) (f7 (-168) (-256) (-168) 96 536 1152 1944) (f7 272 184 272 536 976 1592 2384) (f7 0 800 888 1152 1592 0 0) (f7 0 0 1680 0 2384 0 0)
private def a0 : Fin 7 → ℤ := f7 47 (-55) 0 (-48) (-79) (-127) (-126)
private def a1 : Fin 7 → ℤ := f7 174 126 127 79 48 0 1
private def a2 : Fin 7 → ℤ := f7 (-3) (-33) (-65) (-113) (-129) (-175) (-191)
private def b0 : Fin 7 → ℤ := f7 16 (-223) 16 16 16 0 16
private def b1 : Fin 7 → ℤ := f7 (-16) (-319) (-16) (-16) (-16) (-32) (-16)
private def b2 : Fin 7 → ℤ := f7 16 0 0 (-46) 0 (-200) 0
private def a3 : Fin 7 → ℤ := f7 0 (-8) (-32) (-494) (-502) (-526) (-534)
private def a4 : Fin 7 → ℤ := f7 (-192) 64 40 32 8 0 (-462)
private def a5 : Fin 7 → ℤ := f7 32 24 0 (-8) (-32) (-496) (-64)
private def a6 : Fin 7 → ℤ := f7 32 8 0 (-24) (-32) (-56) (-64)
private def a7 : Fin 7 → ℤ := f7 (-40) 32 8 0 (-24) (-32) (-56)
private def b3 : Fin 7 → ℤ := f7 0 (-8) 0 (-8) 0 (-8) 0
private def b4 : Fin 7 → ℤ := f7 8 0 8 0 8 0 (-352)
private def b5 : Fin 7 → ℤ := f7 (-24) (-32) (-24) (-32) (-24) (-32) (-24)
private def b6 : Fin 7 → ℤ := f7 16 8 16 8 16 8 0
private def b7 : Fin 7 → ℤ := f7 (-24) 0 8 0 8 0 (-24)
private def a8 : Fin 7 → ℤ := f7 216 96 24 0 (-87) 96 216
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 (-185) 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 1776 1464 1200 504 816 399 624
private def b9 : Fin 7 → ℤ := f7 (-600) (-600) (-600) (-600) (-600) (-600) (-600)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-328)
private def a13 : Fin 7 → ℤ := f7 (-57) (-57) (-48) (-9) 0 9 48
private def a14 : Fin 7 → ℤ := f7 (-57) (-48) (-40) 0 0 9 48
private def a15 : Fin 7 → ℤ := f7 (-48) (-9) 0 0 (-32) 48 57
private def b13 : Fin 7 → ℤ := f7 0 (-9) 0 (-9) (-41) (-49) (-17)
private def b14 : Fin 7 → ℤ := f7 41 9 0 (-9) 0 (-9) 0
private def b15 : Fin 7 → ℤ := f7 (-120) 0 9 (-24) 9 0 (-32)
private def a16 : Fin 7 → ℤ := f7 (-153) 189 110 (-18) 0 32 (-327)
private def a17 : Fin 7 → ℤ := f7 78 0 (-359) (-327) (-310) (-438) (-516)
private def a18 : Fin 7 → ℤ := f7 (-78) (-78) (-94) (-78) (-94) (-78) (-78)
private def a19 : Fin 7 → ℤ := f7 (-19) (-19) (-18) (-2) 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 (-64) 0 0 (-16) 0 0
private def b16 : Fin 7 → ℤ := f7 (-600) (-807) (-304) 0 (-304) 640 784
private def b17 : Fin 7 → ℤ := f7 (-1240) (-1096) (-944) (-640) (-304) 0 144
private def b18 : Fin 7 → ℤ := f7 (-602) (-586) (-602) (-618) (-602) (-586) (-1058)
private def b19 : Fin 7 → ℤ := f7 754 770 786 360 658 458 257
private def b20 : Fin 7 → ℤ := f7 (-208) 0 (-16) (-32) (-16) 0 (-16)
private def b21 : Fin 7 → ℤ := f7 (-168) (-184) (-200) (-184) (-168) (-184) (-200)
private def a22 : Fin 7 → ℤ := f7 52 (-36) 0 (-10) (-52) (-62) (-650)
private def a23 : Fin 7 → ℤ := f7 108 98 66 46 14 4 (-38)
private def a24 : Fin 7 → ℤ := f7 48 6 (-4) (-36) (-56) (-88) (-98)
private def b22 : Fin 7 → ℤ := f7 (-624) (-634) (-644) (-634) (-644) (-654) (-664)
private def b23 : Fin 7 → ℤ := f7 (-20) (-30) (-40) (-30) (-40) (-50) (-60)
private def b24 : Fin 7 → ℤ := f7 30 20 (-18) (-6) 10 (-118) (-10)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m5 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m6 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m10 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m12 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 40 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 2 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -8 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 4 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -496 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 1577 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 32 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 12 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 1209 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 10 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1321 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m16 s0 - 22 * ((4 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -608 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun _ => 0), (7, a2, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -127 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -40 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun s => 6 * s ^ 2), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 6, fun s => 10 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -57 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun s => 8 * s ^ 2), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 4 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 12 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun _ => 0), (7, b2, 2, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 6 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun s => 10 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun s => 8 * s ^ 2), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -728 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 12 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -664 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 117457 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 109883 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq45 : q 45 = 40) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 227340 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -8 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_12, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_12, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -496 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_15 : (m5 (q 14) + m6 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 1577 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 32 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 1209 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 1321 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m16 (q 22) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -608 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_40, Yf_40]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (4 * Sx q 8 ^ 2) ≤ -127 := by
    convert chainVal_zero_le_dpList xq sx0 (-127) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (6 * Sx q 7 ^ 2) ≤ -40 := by
    convert chainVal_zero_le_dpList xq sx1 (-40) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (6 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (10 * Sx q 11 ^ 2) ≤ -57 := by
    convert chainVal_zero_le_dpList xq sx3 (-57) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (4 * Sy q 8 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (2 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (6 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (10 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ -728 := by
    convert chainVal_zero_le_dpList yq sy4 (-728) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -664 := by
    convert chainVal_zero_le_dpList yq sy5 (-664) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 14) + m6 (q 29)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m5 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m6 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m10 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + 0 + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 8 ^ 2 + 6 * Sx q 7 ^ 2 + 6 * Sx q 14 ^ 2 + 10 * Sx q 11 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 7 ^ 2 + 6 * Sy q 14 ^ 2 + 10 * Sy q 11 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 40 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-2284) (-1516) (-1260) (-92) (-839) 15488 (-1251)) (f7 2533 1029 1 (-572) 33488 0 0) (f7 1 0 (-1259) 33904 (-475) 34320 0) (f7 0 (-843) 57888 2265 3160 948 25120) (f7 (-2284) (-1) (-2284) 3731 17424 293 0) (f7 58464 (-2284) 149 0 39312 (-2284) 59040) (f7 (-2284) 0 35568 1893 (-2284) 64800 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 14892 16572 24140 0) (f7 23372 13020 7852 6556 7852 0 24140) (f7 16764 7852 3852 3068 3852 7852 17020) (f7 14956 6444 3068 2284 3068 6444 14956) (f7 17126 7996 3852 3068 3852 7996 17212) (f7 0 13228 7996 6588 7996 12940 0) (f7 0 0 17142 0 17066 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 24637 24477 24381 0) (f7 25533 25181 24893 24669 24509 0 24381) (f7 25629 25277 24989 24765 24605 24509 24477) (f7 25789 25437 25149 24925 24765 24669 24637) (f7 26013 25661 25373 25149 24989 24893 24861) (f7 0 25949 25661 25437 25277 25181 0) (f7 0 0 26013 0 25629 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 64 352 (-2080) 0) (f7 160 160 64 (-32) 64 0 0) (f7 64 64 (-1328) (-128) (-1328) 0 0) (f7 0 (-368) (-320) (-224) (-2320) (-368) 0) (f7 (-240) (-144) (-240) (-144) (-1328) (-144) 0) (f7 0 (-48) (-144) (-48) 240 720 0) (f7 0 0 (-411) 0 (-335) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 144 432 (-2000) 0) (f7 (-1232) 240 80 (-400) 80 0 960) (f7 48 320 32 (-2240) 96 80 (-208)) (f7 128 32 (-2240) (-3232) (-2240) (-288) 800) (f7 (-160) (-64) (-1248) (-2240) (-1248) (-64) (-400)) (f7 0 32 (-64) (-432) 32 320 0) (f7 0 0 224 0 320 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 3178 3562 6116 0) (f7 2826 3114 2218 1578 2346 0 5887) (f7 3327 2175 111 (-1041) 239 2175 3071) (f7 3172 1620 (-1068) (-2220) (-940) 1620 3172) (f7 2980 2047 127 (-1025) 255 2047 2895) (f7 0 2751 1919 1391 2047 3039 0) (f7 0 0 2751 0 2955 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3711) (-3263) (-2687) 0) (f7 (-4863) (-4799) (-4607) (-4287) (-3940) 0 (-2916)) (f7 (-5311) (-5247) (-5055) (-4836) (-4516) (-4068) (-3492)) (f7 (-5631) (-5567) (-5476) (-5284) (-4964) (-4516) (-3940)) (f7 (-5823) (-5860) (-5796) (-5604) (-5284) (-4836) (-4260)) (f7 0 (-6052) (-5988) (-5796) (-5476) (-5028) 0) (f7 0 0 (-6052) 0 (-5540) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 9956 8484 13732 0) (f7 6052 6468 5572 4740 3652 0 14052) (f7 5668 4644 2580 1236 660 9476 13092) (f7 5348 3924 1236 (-108) (-684) 8756 13028) (f7 5220 4415 2495 1151 575 9247 12815) (f7 0 5988 5156 4436 3236 11108 0) (f7 0 0 7268 0 5424 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-8484) (-7076) (-4708) 0) (f7 (-12388) (-11492) (-10532) (-9380) (-7972) 0 (-4388)) (f7 (-12772) (-12068) (-11172) (-10020) (-8612) (-6948) (-5028)) (f7 (-13092) (-12452) (-11556) (-10404) (-8996) (-7332) (-5412)) (f7 (-13220) (-12580) (-11684) (-10532) (-9124) (-7460) (-5540)) (f7 0 (-12452) (-11556) (-10404) (-8996) (-7332) 0) (f7 0 0 (-11172) 0 (-8612) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 91 687 123 0) (f7 549 1902 1051 444 79 0 (-399)) (f7 151 (-2569) (-5549) (-7117) (-5625) (-2621) (-285)) (f7 (-227) 729 (-6951) (-8518) (-7027) (-528) (-407)) (f7 972 (-2521) (-5357) (-6925) (-285) (-407) (-285)) (f7 0 (-658) (-2407) (-3350) (-122) (-42) 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 3672 3307 2744 0) (f7 3648 2368 556 (-500) 2700 0 2700) (f7 2771 3714 (-2928) 2700 2335 0 2335) (f7 2394 3350 (-4330) (-5898) 2214 (-778) 2214) (f7 3593 2985 (-2737) 2256 2135 2214 2335) (f7 0 1962 214 2378 2256 2335 0) (f7 0 0 2621 0 2621 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 400 (-2352) (-6032) 0) (f7 (-5264) (-1392) (-112) 144 (-112) 0 336) (f7 (-2544) (-112) 0 (-512) 144 (-112) 0) (f7 128 0 (-512) (-1024) (-512) 0 (-2032)) (f7 (-2907) (-256) 0 (-512) 0 (-256) 0) (f7 0 (-1600) (-256) 0 (-256) (-128) 0) (f7 0 0 (-512) 0 (-2847) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 256 512 (-2592) 0) (f7 (-1824) 128 256 0 256 0 768) (f7 0 256 0 (-1680) 0 256 128) (f7 256 0 (-1680) (-2576) 256 0 (-128)) (f7 (-619) 112 (-784) 112 0 112 (-704)) (f7 0 (-80) 112 (-144) 112 208 0) (f7 0 0 (-635) 0 (-144) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-576) (-288) (-5984) 0) (f7 (-5216) (-864) (-576) (-640) (-576) 0 (-5984)) (f7 (-432) (-576) (-288) 0 (-288) (-576) (-432)) (f7 (-2240) (-432) (-144) (-1808) (-144) (-432) (-720)) (f7 (-3051) (-720) (-656) (-1232) (-432) (-720) (-1008)) (f7 0 (-432) (-720) (-672) (-720) (-784) 0) (f7 0 0 (-1008) 0 (-672) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 960 1008 (-1616) 0) (f7 1072 784 720 672 720 0 720) (f7 1008 720 (-512) 0 (-512) 720 272) (f7 720 432 0 0 144 432 720) (f7 165 576 288 0 (-512) 576 432) (f7 0 576 576 288 576 864 0) (f7 0 0 149 0 864 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 1728 768 192 0) (f7 7104 4992 3264 1920 960 0 192) (f7 7680 5568 3840 2496 1536 960 768) (f7 8640 6528 4800 3456 2496 1920 1728) (f7 9984 7872 6144 4800 3840 3264 3072) (f7 0 9600 7872 6528 5568 4992 0) (f7 0 0 9984 0 7680 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-160) 0 (-160) 0) (f7 160 (-320) (-480) (-320) (-2240) 0 (-160)) (f7 0 (-2256) (-320) (-480) (-4768) (-800) (-640)) (f7 (-480) (-640) (-800) (-960) (-1120) (-3120) (-1120)) (f7 (-960) (-800) (-4405) (-1120) (-1280) (-1440) (-1392)) (f7 0 (-960) (-800) (-3552) (-1120) (-1392) 0) (f7 0 0 (-960) 0 (-960) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 480 320 480 0) (f7 912 (-1168) 480 320 (-3664) 0 480) (f7 (-160) 800 640 (-8944) 320 160 0) (f7 160 320 (-9216) (-10816) (-9216) (-4928) (-480)) (f7 (-320) (-160) 0 (-160) (-7632) (-480) (-640)) (f7 0 (-320) (-4384) (-320) (-160) (-640) 0) (f7 0 0 (-640) 0 (-320) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-656) (-848) (-3952) 0) (f7 (-3184) 784 432 240 496 0 (-3952)) (f7 (-1040) 432 352 592 848 496 144) (f7 0 352 0 352 (-736) 352 (-720)) (f7 (-64) 288 352 704 (-32) 288 (-64)) (f7 0 (-480) 384 208 288 (-192) 0) (f7 0 0 (-1419) 0 (-1343) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 144 (-32) (-1696) 0) (f7 416 64 (-288) (-960) (-384) 0 416) (f7 64 (-288) (-2000) (-3088) (-352) (-288) 64) (f7 0 (-848) (-3088) (-4176) 0 (-352) 0) (f7 (-144) (-528) (-2000) (-3088) (-2000) (-432) (-80)) (f7 0 (-144) (-496) (-240) (-432) (-784) 0) (f7 0 0 (-315) 0 (-239) 0 0)
private def a0 : Fin 7 → ℤ := f7 5942 6367 6414 6279 6222 6087 6134
private def a1 : Fin 7 → ℤ := f7 (-320) (-372) 152 18 (-40) (-174) (-128)
private def a2 : Fin 7 → ℤ := f7 140 64 0 (-128) (-363) (-164) (-228)
private def b0 : Fin 7 → ℤ := f7 (-128) (-96) (-76) (-44) 0 (-44) 52
private def b1 : Fin 7 → ℤ := f7 (-218) (-186) (-166) (-134) (-90) (-134) (-38)
private def b2 : Fin 7 → ℤ := f7 64 (-108) (-87) (-140) 116 180 64
private def a3 : Fin 7 → ℤ := f7 6180 6180 6180 6180 6180 6180 6180
private def a4 : Fin 7 → ℤ := f7 144 0 144 144 144 144 144
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 (-25) 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 (-1360) (-1312) (-1360) (-1296) (-64) 0 64
private def b4 : Fin 7 → ℤ := f7 (-1168) 64 128 80 128 64 (-1168)
private def b5 : Fin 7 → ℤ := f7 (-144) (-192) (-144) (-192) (-448) (-64) 0
private def b6 : Fin 7 → ℤ := f7 (-144) (-192) (-144) (-192) (-128) (-64) 0
private def b7 : Fin 7 → ℤ := f7 (-256) (-64) 0 (-48) 0 (-64) (-256)
private def a8 : Fin 7 → ℤ := f7 4292 3428 4164 4100 3997 3894 3798
private def a9 : Fin 7 → ℤ := f7 615 551 487 423 327 263 167
private def a10 : Fin 7 → ℤ := f7 64 0 (-103) (-207) (-303) (-367) (-463)
private def a11 : Fin 7 → ℤ := f7 (-103) (-199) (-263) (-359) (-423) (-519) (-583)
private def a12 : Fin 7 → ℤ := f7 240 144 224 160 64 0 (-1791)
private def b8 : Fin 7 → ℤ := f7 4704 3456 2400 1536 864 255 96
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 716 716 716 716 716 716 716
private def b12 : Fin 7 → ℤ := f7 (-716) (-716) (-716) (-716) (-716) (-716) (-716)
private def a13 : Fin 7 → ℤ := f7 (-432) (-288) (-144) 0 144 288 432
private def a14 : Fin 7 → ℤ := f7 (-144) 0 144 288 432 576 720
private def a15 : Fin 7 → ℤ := f7 (-1504) (-288) (-144) 0 (-160) 0 432
private def b13 : Fin 7 → ℤ := f7 5316 5188 4666 5188 5316 5188 5316
private def b14 : Fin 7 → ℤ := f7 8372 8244 8372 8244 8372 8244 8372
private def b15 : Fin 7 → ℤ := f7 (-1568) (-16) 128 0 128 (-16) (-496)
private def a16 : Fin 7 → ℤ := f7 (-2368) (-96) 128 0 213 176 197
private def a17 : Fin 7 → ℤ := f7 (-149) (-128) (-165) (-144) (-181) (-160) (-139)
private def a18 : Fin 7 → ℤ := f7 (-213) (-149) (-187) (-165) (-203) (-181) (-160)
private def a19 : Fin 7 → ℤ := f7 (-5) (-69) 37 0 21 85 107
private def a20 : Fin 7 → ℤ := f7 (-3360) (-3125) (-3189) (-3141) (-3179) (-3157) (-3136)
private def a21 : Fin 7 → ℤ := f7 3136 3099 3120 3083 3104 3125 3189
private def b16 : Fin 7 → ℤ := f7 0 (-1344) (-2048) (-2176) (-128) (-6176) (-7680)
private def b17 : Fin 7 → ℤ := f7 (-1840) (-1904) (-1840) (-1776) (-1712) 0 (-112)
private def b18 : Fin 7 → ℤ := f7 (-1712) 0 (-64) (-128) (-64) 0 (-1712)
private def b19 : Fin 7 → ℤ := f7 (-128) (-64) 0 (-64) (-128) (-64) (-128)
private def b20 : Fin 7 → ℤ := f7 (-192) (-128) (-192) (-256) (-192) (-128) (-1840)
private def b21 : Fin 7 → ℤ := f7 128 64 0 (-160) 128 64 0
private def a22 : Fin 7 → ℤ := f7 (-1092) (-1180) (-1244) (-1196) (-1284) (-1252) (-3618)
private def a23 : Fin 7 → ℤ := f7 (-2036) (-2124) (-2188) (-2180) (-2244) (-2196) (-2284)
private def a24 : Fin 7 → ℤ := f7 2196 2108 2156 2092 1794 2036 1948
private def b22 : Fin 7 → ℤ := f7 0 192 152 104 152 200 320
private def b23 : Fin 7 → ℤ := f7 (-152) (-104) (-168) (-192) (-144) 48 0
private def b24 : Fin 7 → ℤ := f7 (-200) (-152) (-216) (-240) (-48) 0 (-48)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m5 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m6 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m10 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m12 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 45 && s.val == 4)) && (!(i.val == 45 && s.val == 40))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 24349 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 24 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 32 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 30 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2123 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 40 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -640 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 6110 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6324 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 24 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 4164 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 6, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -144 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1284 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 2, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -22 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 24 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 13688 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun _ => 0), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -128 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 466724 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 393934 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_45_4 : q 45 ≠ 4) (hne_45_40 : q 45 ≠ 40) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 45 && (q i).val == 4)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 4) = false := beq_false_of_ne (fun e => hne_45_4 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 45 && (q i).val == 40)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 40) = false := beq_false_of_ne (fun e => hne_45_40 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 860658 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 24349 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_12, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_12, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_15 : (m5 (q 14) + m6 (q 29)) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2123 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 40 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -640 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 6110 := by
    convert chainVal_zero_le_dpList xq sx0 6110 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (0) ≤ 6324 := by
    convert chainVal_zero_le_dpList xq sx1 6324 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 4164 := by
    convert chainVal_zero_le_dpList xq sx2 4164 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (40 * Sx q 11 ^ 2) ≤ -144 := by
    convert chainVal_zero_le_dpList xq sx3 (-144) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -1284 := by
    convert chainVal_zero_le_dpList xq sx5 (-1284) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -22 := by
    convert chainVal_zero_le_dpList yq sy0 (-22) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (16 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (24 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (40 * Sy q 11 ^ 2) ≤ 13688 := by
    convert chainVal_zero_le_dpList yq sy3 13688 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -128 := by
    convert chainVal_zero_le_dpList yq sy4 (-128) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 14) + m6 (q 29)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m5 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m6 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m10 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 40 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 7 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 16 * Sy q 7 ^ 2 + 24 * Sy q 14 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-877) (-493) (-365) 240 0 0 (-199)) (f7 1598 744 0 (-161) 16744 0 0) (f7 1 (-108) (-400) 16952 (-384) 17160 0) (f7 0 (-12) 28944 1 1671 (-84) 12560) (f7 (-877) 11977 (-877) 3182 8712 467 0) (f7 29232 (-877) 771 1261 19656 (-877) 29520) (f7 (-877) 3682 17784 1196 (-877) 32400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 7149 7988 11628 0) (f7 11355 6213 3640 2977 3640 6116 11628) (f7 8050 3640 1661 1269 1661 3640 8261) (f7 7157 2957 1269 877 1269 2957 7245) (f7 8157 3733 1661 1269 1661 3733 8368) (f7 0 6313 3733 3005 3733 6209 0) (f7 0 0 8265 0 8219 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1563 1451 956 0) (f7 1229 1531 1200 895 1200 1419 1403) (f7 1630 1200 275 (-301) 275 1200 1419) (f7 1555 915 (-301) (-877) (-301) 915 1467) (f7 1523 1107 275 (-301) 275 1107 1312) (f7 0 1431 1107 867 1107 1535 0) (f7 0 0 1415 0 1461 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 160 112 96 0) (f7 512 368 256 176 128 80 0) (f7 560 416 304 224 176 96 16) (f7 640 496 384 304 256 144 64) (f7 752 608 496 416 336 224 144) (f7 0 752 640 560 448 336 0) (f7 0 0 816 0 592 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 99 148 292 0) (f7 188 147 99 52 100 244 (-827)) (f7 236 99 44 (-1124) 52 57 (-125)) (f7 92 (-148) (-1124) (-44) 4 148 3) (f7 44 0 (-48) 0 52 196 (-231)) (f7 0 48 0 48 192 336 0) (f7 0 0 (-128) 0 336 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 927 979 0 0) (f7 831 975 927 883 931 1075 0) (f7 970 931 787 0 787 884 1171) (f7 922 875 0 (-793) 739 883 1123) (f7 874 827 199 (-297) 787 791 596) (f7 0 875 827 787 835 979 0) (f7 0 0 699 0 979 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 3501 3855 4941 0) (f7 3278 3437 2959 2639 3169 3500 4813) (f7 3548 2976 1904 1313 2114 2942 3303) (f7 3408 2625 1261 671 1472 2591 3285) (f7 3373 2814 1835 1244 2045 2780 3128) (f7 0 3242 2770 2515 2980 3311 0) (f7 0 0 3245 0 3501 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3725) (-3501) (-3213) 0) (f7 (-4301) (-4269) (-4173) (-4013) (-3853) (-3629) (-3341)) (f7 (-4525) (-4493) (-4397) (-4301) (-4141) (-3917) (-3629)) (f7 (-4685) (-4653) (-4621) (-4525) (-4365) (-4141) (-3853)) (f7 (-4781) (-4813) (-4781) (-4685) (-4525) (-4301) (-4013)) (f7 0 (-4909) (-4877) (-4781) (-4621) (-4397) 0) (f7 0 0 (-4909) 0 (-4653) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 1200 864 624 0) (f7 2544 1920 1392 960 624 384 240) (f7 2400 1776 1248 816 480 240 96) (f7 2352 1728 1200 768 432 192 48) (f7 2400 1776 1248 816 480 240 96) (f7 0 1920 1392 960 624 384 0) (f7 0 0 1632 0 864 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 1427 3139 3139 0) (f7 3139 3069 1097 39 1927 3063 3139) (f7 3139 2338 (-229) (-1558) 601 2234 3017) (f7 3139 2127 (-730) (-2059) 99 2024 3139) (f7 3139 2351 (-122) (-1451) 707 2248 3017) (f7 0 3139 1173 180 2003 3139 0) (f7 0 0 2219 0 3095 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 3242 3483 3398 0) (f7 4917 3104 3951 1695 2112 3381 3445) (f7 3523 2168 627 (-107) 581 2157 3255) (f7 3337 1772 (-60) (-794) (-106) 3128 3192) (f7 3523 2182 733 0 3255 3192 3255) (f7 0 3163 2222 3334 3397 3255 0) (f7 0 0 3461 0 3461 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 696 506 143 0) (f7 1662 274 (-1097) (-1560) (-1143) (-65) 190) (f7 268 (-663) (-2628) (-3362) (-2674) (-63) 0) (f7 902 (-1059) 396 (-4049) (-3361) (-1494) (-63)) (f7 268 (-649) (-2521) 142 0 (-1084) 0) (f7 0 332 142 79 (-1079) 0 0) (f7 0 0 206 0 206 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-1108) (-2804) 0) (f7 (-2531) (-629) 0 112 0 (-128) 0) (f7 (-1170) 0 35 163 128 0 (-128)) (f7 0 35 (-221) (-477) 163 35 (-93)) (f7 (-1277) (-93) 35 (-93) 35 (-93) (-1488)) (f7 0 (-221) (-93) 35 (-93) (-625) 0) (f7 0 0 (-1385) 0 (-1339) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 93 221 (-1175) 0) (f7 349 221 93 (-84) 93 221 (-1175)) (f7 221 93 (-35) 93 (-448) 93 128) (f7 (-64) (-35) (-896) (-1344) 93 (-64) 0) (f7 128 0 (-128) (-163) (-35) 0 128) (f7 0 128 0 (-112) 0 128 0) (f7 0 0 128 0 128 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-645) (-804) (-2404) 0) (f7 144 0 144 288 144 (-292) 144) (f7 (-866) 144 83 0 288 144 0) (f7 51 195 (-205) (-493) 339 195 0) (f7 (-973) 51 83 0 83 51 (-1184)) (f7 0 (-93) 51 99 51 (-385) 0) (f7 0 0 (-1081) 0 (-1035) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 45 93 (-1063) 0) (f7 (-790) 93 (-51) (-99) (-51) 93 237) (f7 (-101) (-51) (-195) (-1168) (-688) (-51) 93) (f7 (-51) (-240) (-1168) (-1648) (-1168) (-195) (-51)) (f7 0 (-144) (-288) (-144) (-688) (-144) 0) (f7 0 0 (-144) (-288) (-144) 0 0) (f7 0 0 0 0 (-270) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 96 0) (f7 0 0 0 0 0 192 96) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-80) 0 0) (f7 0 (-80) 0 (-80) 0 (-80) (-577)) (f7 (-80) 0 (-80) (-160) (-80) (-160) (-240)) (f7 0 (-89) (-169) (-3629) (-2940) (-240) (-320)) (f7 (-240) (-169) (-249) (-2973) (-2285) (-433) (-513)) (f7 0 (-409) (-329) (-249) (-329) (-513) 0) (f7 0 0 (-409) 0 (-249) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 3829 3909 3989 0) (f7 4093 3909 3829 3749 3829 3749 3820) (f7 3900 3820 51 (-829) 3749 1824 3580) (f7 3820 3740 (-848) (-1728) (-848) 3580 3191) (f7 3740 3660 0 3660 0 1680 3580) (f7 0 3580 3500 3580 3500 3580 0) (f7 0 0 3580 0 3580 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 (-441) (-79) (-1943) 0) (f7 (-1670) (-83) 93 12 97 20 (-1943)) (f7 (-597) 93 269 (-512) 273 93 (-83)) (f7 (-144) 32 (-512) (-864) (-512) 105 (-537)) (f7 (-176) 0 (-160) 97 (-160) 0 (-915)) (f7 0 (-348) 0 (-16) 97 (-79) 0) (f7 0 0 (-812) 0 (-766) 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 0 0 192 176 (-656) 0) (f7 (-383) 79 (-156) 16 (-156) 176 (-656)) (f7 176 (-156) 79 (-1529) (-985) (-156) 176) (f7 71 (-409) (-1529) 79 (-1529) (-409) 144) (f7 83 (-249) (-985) (-1529) (-985) (-249) (-204)) (f7 0 (-20) (-97) (-457) (-93) 83 0) (f7 0 0 79 0 (-54) 0 0)
private def a0 : Fin 7 → ℤ := f7 238 157 187 107 81 0 30
private def a1 : Fin 7 → ℤ := f7 128 48 77 (-3) (-29) (-110) (-80)
private def a2 : Fin 7 → ℤ := f7 56 (-27) 0 (-75) (-107) (-120) (-174)
private def b0 : Fin 7 → ℤ := f7 (-51) (-86) (-46) (-80) 0 (-75) 6
private def b1 : Fin 7 → ℤ := f7 23 (-436) 29 (-6) 75 0 80
private def b2 : Fin 7 → ℤ := f7 32 (-40) 32 6 38 57 89
private def b3 : Fin 7 → ℤ := f7 3519 3519 3519 3519 3519 3519 3519
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 (-1104) 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 155 (-164) 107 107 0 0 (-48)
private def a4 : Fin 7 → ℤ := f7 247 199 199 155 107 107 0
private def a5 : Fin 7 → ℤ := f7 45 45 (-3) (-110) (-169) (-169) (-265)
private def a6 : Fin 7 → ℤ := f7 96 48 48 0 (-45) (-93) (-93)
private def a7 : Fin 7 → ℤ := f7 (-45) 3 0 (-45) (-93) (-93) (-939)
private def b8 : Fin 7 → ℤ := f7 2176 2176 2176 2176 1633 2176 2176
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-649)
private def b10 : Fin 7 → ℤ := f7 (-176) (-176) (-176) (-176) (-176) 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-560) 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-16) 0 16 (-12) 4 84 37
private def a9 : Fin 7 → ℤ := f7 (-100) (-20) (-68) (-33) (-16) 0 16
private def a10 : Fin 7 → ℤ := f7 (-580) 33 49 20 37 53 133
private def b13 : Fin 7 → ℤ := f7 2748 2732 2748 2764 2748 2732 2781
private def b14 : Fin 7 → ℤ := f7 (-2781) (-2830) (-2814) (-2797) (-2814) (-2797) (-2781)
private def b15 : Fin 7 → ℤ := f7 (-367) 33 49 0 49 33 (-696)
private def a11 : Fin 7 → ℤ := f7 248 169 90 (-144) (-16) 0 63
private def a12 : Fin 7 → ℤ := f7 0 (-79) (-158) (-234) (-265) (-248) (-186)
private def a13 : Fin 7 → ℤ := f7 (-308) (-274) (-281) (-288) (-295) (-302) (-309)
private def a14 : Fin 7 → ℤ := f7 (-1633) (-1599) (-1564) (-1530) (-1496) (-1503) (-1510)
private def a15 : Fin 7 → ℤ := f7 1425 1649 1642 1635 1628 1621 1614
private def a16 : Fin 7 → ℤ := f7 170 163 156 149 142 123 128
private def b16 : Fin 7 → ℤ := f7 0 (-428) 734 1327 (-96) (-325) (-89)
private def b17 : Fin 7 → ℤ := f7 (-1719) (-1604) (-1327) (-1024) (-593) 0 303
private def b18 : Fin 7 → ℤ := f7 0 51 34 17 34 51 34
private def b19 : Fin 7 → ℤ := f7 (-34) (-51) 0 (-17) (-210) (-17) 0
private def b20 : Fin 7 → ℤ := f7 (-1957) (-1872) (-1889) (-1906) (-1889) (-1872) (-2761)
private def b21 : Fin 7 → ℤ := f7 1906 1889 1872 1729 1906 1889 1750
private def a17 : Fin 7 → ℤ := f7 32 0 (-41) (-51) (-61) (-91) (-133)
private def a18 : Fin 7 → ℤ := f7 0 (-10) (-52) (-82) (-93) (-102) (-143)
private def a19 : Fin 7 → ℤ := f7 102 93 82 39 (-25) 0 (-96)
private def b22 : Fin 7 → ℤ := f7 (-282) (-186) (-204) (-194) (-240) (-186) (-1074)
private def b23 : Fin 7 → ℤ := f7 (-897) (-898) (-889) (-907) (-897) (-801) (-847)
private def b24 : Fin 7 → ℤ := f7 (-33) (-79) (-69) (-87) 9 18 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a13 (xIdx s) + b18 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a14 (xIdx s) + b19 (yIdx s)
  | 10 => a10 (xIdx s) + b15 (yIdx s)
  | 12 => a17 (xIdx s) + b22 (yIdx s)
  | 13 => m6 s + a3 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a11 (xIdx s) + b16 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => m15 s + a5 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m16 s + a8 (xIdx s) + b13 (yIdx s)
  | 22 => m18 s
  | 24 => a15 (xIdx s) + b20 (yIdx s)
  | 25 => a18 (xIdx s) + b23 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a12 (xIdx s) + b17 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a16 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m14 s
  | 38 => a19 (xIdx s) + b24 (yIdx s)
  | 43 => m17 s + a9 (xIdx s) + b14 (yIdx s)
  | 45 => m19 s
  | 48 => a7 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 1499 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 12 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 927 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 8 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 12 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 3139 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 15 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3417 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m15 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 20 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 3500 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun _ => 0), (7, a2, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a3, 0, fun _ => 0), (6, a4, 0, fun _ => 0), (20, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 12 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 214 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a8, 0, fun _ => 0), (43, a9, 0, fun _ => 0), (10, a10, 6, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 17 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a11, 4, fun _ => 0), (29, a12, 0, fun s => 5 * s ^ 2), (4, a13, 0, fun _ => 0), (9, a14, 0, fun _ => 0), (24, a15, 0, fun _ => 0), (34, a16, 0, fun s => 8 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 4 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a17, 0, fun _ => 0), (25, a18, 0, fun _ => 0), (38, a19, 0, fun s => 24 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -60 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun _ => 0), (7, b2, 2, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 86 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3519 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2176 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun s => 20 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun s => 16 * s ^ 2), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -205 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 24 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -1074 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 248110 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 192306 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 5 && (q i).val == 4)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 4) = false := beq_false_of_ne (fun e => hne_5_4 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 5 && (q i).val == 12)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 12) = false := beq_false_of_ne (fun e => hne_5_12 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 440416 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 1499 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 927 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 3139 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 15 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3417 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m15 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 20 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3500 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (8 * Sx q 8 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx0 6 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_2 : (a3 (xq 13) + a4 (xq 6) + a5 (xq 20) + a6 (xq 34) + a7 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 214 := by
    convert chainVal_zero_le_dpList xq sx2 214 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a8 (xq 21) + a9 (xq 43) + a10 (xq 10)) - (20 * Sx q 11 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx3 17 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a11 (xq 14) + a12 (xq 29) + a13 (xq 4) + a14 (xq 9) + a15 (xq 24) + a16 (xq 34)) - (5 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx4 4 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a17 (xq 12) + a18 (xq 25) + a19 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -60 := by
    convert chainVal_zero_le_dpList xq sx5 (-60) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (8 * Sy q 8 ^ 2) ≤ 86 := by
    convert chainVal_zero_le_dpList yq sy0 86 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ 3519 := by
    convert chainVal_zero_le_dpList yq sy1 3519 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 2176 := by
    convert chainVal_zero_le_dpList yq sy2 2176 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (20 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ -205 := by
    convert chainVal_zero_le_dpList yq sy4 (-205) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1074 := by
    convert chainVal_zero_le_dpList yq sy5 (-1074) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 20)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 13) + a4 (xq 6) + a5 (xq 20) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 21) + a9 (xq 43) + a10 (xq 10)) + (a11 (xq 14) + a12 (xq 29) + a13 (xq 4) + a14 (xq 9) + a15 (xq 24) + a16 (xq 34)) + (a17 (xq 12) + a18 (xq 25) + a19 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a13 (xq 4) + b18 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a14 (xq 9) + b19 (yq 9)) + (a10 (xq 10) + b15 (yq 10)) + 0 + (a17 (xq 12) + b22 (yq 12)) + (m6 (q 13) + a3 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a11 (xq 14) + b16 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (m15 (q 20) + a5 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m16 (q 21) + a8 (xq 21) + b13 (yq 21)) + (m18 (q 22)) + 0 + (a15 (xq 24) + b20 (yq 24)) + (a18 (xq 25) + b23 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a12 (xq 29) + b17 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m12 (q 33)) + (a6 (xq 34) + a16 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a19 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m17 (q 43) + a9 (xq 43) + b14 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a7 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 15 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 20 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 8 ^ 2 + 12 * Sx q 7 ^ 2 + 20 * Sx q 11 ^ 2 + 5 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 8 * Sy q 8 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 30016 31552 32064 34193 32565 38720 1) (f7 39407 36678 1 83329 66976 0 0) (f7 1 0 27840 67808 32768 68640 0) (f7 35124 33141 115776 32413 1 36480 50240) (f7 30016 67204 30016 48981 30976 39186 40978) (f7 116928 30016 35538 38220 78624 30016 118080) (f7 30016 1 71136 38208 30016 129600 33216)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 (-4803) 0 14457 0) (f7 13456 (-8547) (-18673) (-21510) (-18673) (-8628) 14108) (f7 (-815) (-18592) (-26880) (-28448) (-26880) (-18673) (-384)) (f7 (-4431) (-21696) (-28448) (-30016) (-28448) (-21521) (-4512)) (f7 (-175) (-18592) (-26880) (-28448) (-26880) (-18673) 0) (f7 0 (-8163) (-18592) (-21649) (-18592) 0 0) (f7 0 0 (-663) (-4943) (-919) 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 0 256 0) (f7 3072 2240 1536 960 512 192 0) (f7 3136 2304 1600 1024 576 256 64) (f7 3328 2496 1792 1216 768 448 256) (f7 3648 2816 2112 1536 1088 768 576) (f7 0 3264 2560 1984 1536 0 0) (f7 0 0 3136 2560 2112 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 93 0 (-4958) 0) (f7 (-291) 285 93 (-960) (-244) 669 (-4609)) (f7 285 477 (-2694) (-4678) (-99) 477 (-774)) (f7 93 (-483) (-4678) (-483) 93 (-948) (-198)) (f7 (-99) (-291) (-483) (-291) (-2694) (-244) (-1158)) (f7 0 (-99) (-291) (-99) 477 0 0) (f7 0 0 (-495) 477 (-239) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 291 0 (-4761) 0) (f7 (-93) 483 291 99 291 867 0) (f7 (-145) 675 (-2496) (-93) (-2496) 675 0) (f7 291 (-285) (-477) (-285) (-4480) (-751) 0) (f7 (-785) (-93) (-285) (-93) (-2496) (-47) 0) (f7 0 99 (-93) 99 675 0 0) (f7 0 0 (-297) 675 (-41) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 44852 0 46900 0) (f7 39102 41210 39290 38231 39500 41559 47063) (f7 41338 39220 35462 33135 35671 39569 41385) (f7 40919 38289 32995 30668 33204 38383 41478) (f7 40628 39151 35392 33065 35601 39500 40931) (f7 0 40593 38976 38138 39185 0 0) (f7 0 0 40791 41175 41257 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2048) 0 0 0) (f7 (-4352) (-4224) (-3840) (-3200) (-2304) (-1152) 163) (f7 (-5248) (-5120) (-4736) (-4096) (-3200) (-2141) (-989)) (f7 (-5888) (-5760) (-5376) (-4736) (-3933) (-3037) (-1885)) (f7 (-6272) (-6144) (-5760) (-5213) (-4573) (-3677) (-2525)) (f7 0 (-6272) (-5981) (-5597) (-4957) 0 0) (f7 0 0 (-6109) (-5725) (-5085) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 4800 0 2496 0) (f7 10176 7680 5568 3840 2496 1536 960) (f7 9600 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 0 0) (f7 0 0 6528 4800 3456 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 54836 0 62516 0) (f7 46899 48948 43386 47471 51473 59188 63028) (f7 46388 44212 36812 39628 44899 54452 61236) (f7 45620 42932 33996 36812 42083 52916 60980) (f7 45364 43828 36428 39244 44515 54068 60468) (f7 0 46900 41641 45946 49728 0 0) (f7 0 0 46237 51764 54580 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7680) 0 0 0) (f7 (-15360) (-13568) (-11776) (-9472) (-6656) (-3328) 512) (f7 (-16128) (-14848) (-13056) (-10752) (-7936) (-4608) (-768)) (f7 (-16896) (-15616) (-13824) (-11520) (-8704) (-5376) (-1536)) (f7 (-17152) (-15872) (-14080) (-11776) (-8960) (-5632) (-1792)) (f7 0 (-15616) (-13824) (-11520) (-8704) 0 0) (f7 0 0 (-13056) (-10752) (-7936) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 45728 0 46612 0) (f7 51092 45923 47508 40070 41481 45492 45716) (f7 49548 40957 46836 45716 34676 44820 45044) (f7 48428 39709 32148 29213 31892 44596 44820) (f7 47756 41341 45964 32381 35060 44820 45044) (f7 0 46412 45740 41082 45716 0 0) (f7 0 0 45964 45740 45964 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 1792 0 836 0) (f7 5376 207 1792 (-5647) 0 (-224) 0) (f7 3831 (-4759) 1120 0 (-672) (-896) (-672)) (f7 (-209) (-6007) 896 (-16503) (-13824) (-6694) (-896)) (f7 271 (-4375) (-10400) 0 (-672) (-896) (-672)) (f7 0 695 23 (-4634) 0 0 0) (f7 0 0 247 23 247 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 291 0 (-8601) 0) (f7 (-7600) 4224 3793 4096 3793 1524 (-8252)) (f7 (-1105) 3712 4224 4608 4305 3793 3281) (f7 3712 4224 3200 6097 4561 4049 0) (f7 (-1745) 3712 4224 4736 4224 3793 4049) (f7 0 1059 3712 4224 3712 0 0) (f7 0 0 (-1257) 4143 (-1001) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4143) 0 (-9962) 0) (f7 (-3537) (-3281) (-3712) (-4224) (-3712) (-3200) (-2688)) (f7 (-4049) (-3793) (-5073) (-5585) (-5073) (-3712) (-3200)) (f7 (-3537) (-4049) (-7377) (-9169) (-7377) (-4224) (-3712)) (f7 (-3281) (-3793) (-5585) (-5585) (-5585) (-3712) (-3200)) (f7 0 (-3281) (-3793) (-4096) (-3793) 0 0) (f7 0 0 (-4922) (-4003) (-3281) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-797) 0 (-11865) 0) (f7 (-576) 0 (-495) (-221) (-495) (-2380) (-495)) (f7 (-1152) (-576) 0 465 (-111) (-495) (-5184)) (f7 (-576) 0 465 1041 465 (-111) (-3776)) (f7 0 (-576) (-111) 465 (-111) (-495) (-1071)) (f7 0 (-2845) (-576) (-81) (-576) 0 0) (f7 0 0 (-81) (-657) (-81) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 657 0 (-4650) 0) (f7 (-3650) 1071 576 (-76) 576 1152 (-4301)) (f7 1071 495 111 (-465) 111 576 0) (f7 687 111 (-3601) 111 (-465) 0 576) (f7 1071 495 111 (-3601) 0 576 1152) (f7 0 1071 495 64 495 0 0) (f7 0 0 1071 797 1071 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 8413 0 8413 0) (f7 6950 8521 8328 3496 4904 8219 8413) (f7 8521 4555 8521 8328 0 4573 7833) (f7 8328 8521 (-2430) 8521 (-2493) 3360 7555) (f7 8135 8328 321 (-2419) 257 4830 7362) (f7 0 8135 4934 3683 7941 0 0) (f7 0 0 8135 8714 8135 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-495) 0 278 0) (f7 1051 471 (-7011) (-9251) (-7075) 85 278) (f7 858 664 85 (-17252) 85 (-109) 85) (f7 580 (-7906) (-16237) (-19745) (-16301) (-8207) (-109)) (f7 0 (-6691) (-13487) (-109) (-13550) (-109) (-302)) (f7 0 0 193 0 (-109) 0 0) (f7 0 0 0 (-193) 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1553) 0 (-8909) 0) (f7 553 1257 553 273 413 (-704) (-8560)) (f7 (-2566) 332 (-308) (-995) (-291) 413 593) (f7 (-1926) 704 (-1716) (-3124) (-1716) 785 (-1844)) (f7 (-3206) 332 (-308) (-1716) (-308) 413 (-3380)) (f7 0 (-1169) 332 413 413 0 0) (f7 0 0 413 (-1414) 413 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 291 0 (-3993) 0) (f7 (-2992) 291 (-815) (-1722) (-332) 372 1076) (f7 291 (-896) 291 (-6016) 308 (-332) 372) (f7 (-81) (-1536) (-81) 1699 0 (-704) 0) (f7 (-593) (-413) 291 (-6016) (-3840) (-815) 151) (f7 0 291 (-413) (-1583) (-553) 0 0) (f7 0 0 291 431 151 0 0)
private def a0 : Fin 7 → ℤ := f7 835 0 1091 803 707 (-873) 963
private def a1 : Fin 7 → ℤ := f7 (-3456) (-2511) (-1420) (-1708) (-1804) (-3383) (-1548)
private def a2 : Fin 7 → ℤ := f7 (-12) 128 0 (-256) (-640) (-268) 128
private def b0 : Fin 7 → ℤ := f7 (-119) (-256) 137 0 393 256 649
private def b1 : Fin 7 → ℤ := f7 (-873) (-1009) (-617) (-753) (-361) (-497) (-105)
private def b2 : Fin 7 → ℤ := f7 128 0 128 256 105 768 384
private def a3 : Fin 7 → ℤ := f7 (-384) 0 572 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-128) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 55277 52735 50390 48825 47539 46951 46852
private def b4 : Fin 7 → ℤ := f7 31151 31296 31232 31377 31232 31377 31313
private def b5 : Fin 7 → ℤ := f7 (-390) (-454) (-390) (-454) (-1996) (-372) (-227)
private def b6 : Fin 7 → ℤ := f7 0 (-145) 0 (-64) 81 17 81
private def b7 : Fin 7 → ℤ := f7 (-2641) 64 0 145 0 145 81
private def a8 : Fin 7 → ℤ := f7 (-2752) 0 1274 1338 890 442 506
private def a9 : Fin 7 → ℤ := f7 (-2927) (-384) (-576) (-512) (-704) (-640) (-1088)
private def a10 : Fin 7 → ℤ := f7 128 192 0 64 (-128) (-64) (-256)
private def a11 : Fin 7 → ℤ := f7 256 64 128 (-64) 0 (-192) (-128)
private def a12 : Fin 7 → ℤ := f7 (-559) 17 0 64 (-128) (-64) (-640)
private def b8 : Fin 7 → ℤ := f7 41513 41513 41513 41513 41513 41513 41513
private def b9 : Fin 7 → ℤ := f7 0 2560 2560 2560 2560 2560 (-81)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 (-429) (-86) 257 63 0 (-133) 210
private def a14 : Fin 7 → ℤ := f7 50514 50857 50724 49761 50467 50810 51153
private def a15 : Fin 7 → ℤ := f7 (-52067) (-50467) (-50473) (-50217) (-50473) (-50327) (-50647)
private def b13 : Fin 7 → ℤ := f7 (-116) (-64) (-52) 0 12 0 75
private def b14 : Fin 7 → ℤ := f7 (-52) (-64) (-52) 0 12 64 75
private def b15 : Fin 7 → ℤ := f7 (-12) (-23) 52 40 52 104 116
private def a16 : Fin 7 → ℤ := f7 (-3212) (-1699) (-454) (-582) (-70) (-35) 0
private def a17 : Fin 7 → ℤ := f7 35 70 105 140 175 209 244
private def a18 : Fin 7 → ℤ := f7 (-2828) (-105) (-70) (-35) 0 35 70
private def a19 : Fin 7 → ℤ := f7 (-3887) (-559) (-524) (-489) (-454) (-326) (-70)
private def a20 : Fin 7 → ℤ := f7 (-291) (-35) 0 35 70 105 140
private def a21 : Fin 7 → ℤ := f7 105 93 175 209 244 372 628
private def b16 : Fin 7 → ℤ := f7 0 (-2607) (-454) (-6214) (-8541) (-12765) (-15279)
private def b17 : Fin 7 → ℤ := f7 (-3549) (-3654) (-3607) (-3712) (-3665) 0 (-105)
private def b18 : Fin 7 → ℤ := f7 0 47 (-58) (-70) (-175) (-128) (-3537)
private def b19 : Fin 7 → ℤ := f7 0 (-105) (-58) (-163) (-268) (-372) (-477)
private def b20 : Fin 7 → ℤ := f7 (-3537) 128 23 12 (-93) (-47) (-151)
private def b21 : Fin 7 → ℤ := f7 175 105 (-175) 105 0 (-12) (-116)
private def a22 : Fin 7 → ℤ := f7 32727 32460 32145 32529 32401 32529 32215
private def a23 : Fin 7 → ℤ := f7 36102 36486 36172 35904 36172 36113 36241
private def a24 : Fin 7 → ℤ := f7 244 372 314 0 (-384) 0 384
private def b22 : Fin 7 → ℤ := f7 47 47 175 0 175 128 128
private def b23 : Fin 7 → ℤ := f7 (-35) (-35) (-81) 93 (-81) 47 0
private def b24 : Fin 7 → ℤ := f7 (-93) (-93) (-140) 35 (-140) (-12) (-12)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 40663 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 44340 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 56 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 44844 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 48 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 8226 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 8 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -873 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -384 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 48 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 890 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 31 * s ^ 2), (10, a15, 4, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 268 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 69016 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 8 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 256 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 61 * s ^ 2), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 36 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 78011 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 44073 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 4, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun _ => 0), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 129 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1992706 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -491726 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1500980 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -64 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_4, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_4, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 40663 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 44340 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 44844 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 48 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 8226 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (8 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -873 := by
    convert chainVal_zero_le_dpList xq sx0 (-873) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (96 * Sx q 21 ^ 2) ≤ -384 := by
    convert chainVal_zero_le_dpList xq sx1 (-384) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 890 := by
    convert chainVal_zero_le_dpList xq sx2 890 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (31 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 268 := by
    convert chainVal_zero_le_dpList xq sx3 268 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq32, Xf_40]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 69016 := by
    convert chainVal_zero_le_dpList xq sx5 69016 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (8 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 256 := by
    convert chainVal_zero_le_dpList yq sy0 256 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (61 * Sy q 21 ^ 2 + 36 * Sy q 7 ^ 2) ≤ 78011 := by
    convert chainVal_zero_le_dpList yq sy1 78011 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 44073 := by
    convert chainVal_zero_le_dpList yq sy2 44073 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (80 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_40]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 129 := by
    convert chainVal_zero_le_dpList yq sy5 129 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 48 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 48 * Sx q 7 ^ 2 + 31 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 8 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 61 * Sy q 21 ^ 2 + 36 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-38859) (-35787) (-34763) (-30360) (-33665) 61952 (-31205)) (f7 (-18776) (-22347) 1 (-33348) 133952 (-33944) 1) (f7 1 1 (-33739) 135616 (-34046) 137280 0) (f7 1 (-32766) 231552 1 0 (-27723) 100480) (f7 (-38859) 0 (-38859) (-14772) 61952 (-29848) (-49302)) (f7 233856 (-38859) (-26981) (-22552) 157248 (-38859) 236160) (f7 (-38859) 1 142272 (-21861) (-38859) 259200 (-32482))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 88971 96152 126757 0) (f7 123295 81483 61400 55704 61400 0 124997) (f7 96459 61707 45131 41995 45131 61400 97455) (f7 88741 55499 41995 38859 41995 55704 89125) (f7 96741 61707 45131 41995 45131 61400 98236) (f7 0 81483 61707 55499 61707 0 0) (f7 0 0 97122 88715 97035 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 31619 30979 30595 0) (f7 35203 33795 32643 31747 31107 0 30595) (f7 35587 34179 33027 32131 31491 31107 30979) (f7 36227 34819 33667 32771 32131 31747 31619) (f7 37123 35715 34563 33667 33027 32643 32515) (f7 0 36867 35715 34819 34179 0 0) (f7 0 0 37123 36227 35587 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2688) (-2765) (-1152) 0) (f7 (-2688) (-2304) (-3533) (-3072) (-2688) 0 0) (f7 (-2074) (-2458) (-8576) (-12544) (-3072) (-1920) 0) (f7 (-2458) (-4736) (-12544) (-16512) (-12544) (-4941) 0) (f7 (-2842) (-2688) (-8576) (-3072) (-2688) (-1536) 0) (f7 0 (-2304) (-2688) (-4736) (-1536) 0 0) (f7 0 0 (-1536) (-2432) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 2688 2611 4762 0) (f7 1920 3072 2688 2842 3226 0 (-4921)) (f7 3456 1536 2842 (-7168) 2842 3994 1309) (f7 3456 640 (-7168) (-11136) 2458 3610 2534) (f7 3072 2688 2304 2458 2842 3994 528) (f7 0 3072 2688 640 1536 0 0) (f7 0 0 3840 4224 1728 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-12389) (-9790) (-4607) 0) (f7 (-15048) (-13055) (-17051) (-19173) (-15090) 0 (-4987)) (f7 (-16767) (-21833) (-29336) (-34018) (-27375) (-12565) (-17455)) (f7 (-17099) (-23676) (-34251) (-38933) (-32290) (-14920) (-17176)) (f7 (-17151) (-21935) (-29439) (-34121) (-27477) (-12667) (-18338)) (f7 0 (-17762) (-22066) (-23676) (-20104) 0 0) (f7 0 0 (-17531) (-16943) (-15483) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4096) (-2304) 0 0) (f7 (-8704) (-8448) (-7680) (-6400) (-4608) 0 (-381)) (f7 (-10496) (-10240) (-9472) (-8192) (-6781) (-4989) (-2685)) (f7 (-11776) (-11520) (-10752) (-9853) (-8573) (-6781) (-4477)) (f7 (-12544) (-12288) (-11901) (-11133) (-9853) (-8061) (-5757)) (f7 0 (-12925) (-12669) (-11901) (-10621) 0 0) (f7 0 0 (-12925) (-12157) (-10877) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 9600 6912 4992 0) (f7 20352 15360 11136 7680 4992 0 1920) (f7 19200 14208 9984 6528 3840 1920 768) (f7 18816 13824 9600 6144 3456 1536 384) (f7 19200 14208 9984 6528 3840 1920 768) (f7 0 15360 11136 7680 4992 0 0) (f7 0 0 13056 9600 6912 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6552) (-6552) (-6552) 0) (f7 (-6552) (-7231) (-16597) (-19307) (-17823) 0 (-6552)) (f7 (-6552) (-14290) (-27164) (-32434) (-28389) (-14053) (-6552)) (f7 (-7621) (-16869) (-32815) (-38085) (-34040) (-17144) (-7010)) (f7 (-6552) (-14008) (-26882) (-32152) (-28107) (-13771) (-7051)) (f7 0 (-6552) (-16226) (-18424) (-17451) 0 0) (f7 0 0 (-6552) (-6552) (-7691) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 6552 6552 6552 0) (f7 6552 6552 6552 6552 6552 0 6552) (f7 6552 6552 6552 6552 6552 6552 6552) (f7 6552 6552 6552 6552 6552 6552 6552) (f7 6552 6552 6552 6552 6552 6552 6552) (f7 0 6552 6552 6552 6552 0 0) (f7 0 0 6552 6552 6552 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 33038 31535 31033 0) (f7 39975 26538 18558 15347 18471 0 29029) (f7 36466 33960 5782 29029 27525 27024 27525) (f7 30845 14646 29951 (-5685) 0 26523 27024) (f7 32457 29951 6562 791 27525 27024 27525) (f7 0 29450 17644 27445 27946 0 0) (f7 0 0 28447 27946 28447 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 9995 11635 9243 0) (f7 15501 7872 (-109) (-3320) (-195) 0 11385) (f7 14314 16317 13891 11385 (-11949) 9380 9881) (f7 16317 (-2998) 12307 (-23329) 9380 (-3140) 9380) (f7 14813 406 10804 10302 (-11168) 9380 9881) (f7 0 8288 0 (-2699) 10302 0 0) (f7 0 0 10804 10302 10804 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2253) (-10573) (-25626) 0) (f7 0 (-6272) (-1741) (-1229) (-1741) 0 (-1741)) (f7 (-10880) (-2048) (-1024) (-3072) (-1024) (-1741) (-11875)) (f7 (-8346) (-1024) (-3072) 1024 (-205) (-1229) (-8730)) (f7 (-11162) (-2048) (-1024) (-3072) (-1024) (-1741) (-12656)) (f7 0 (-3072) (-2048) (-1024) (-2048) 0 0) (f7 0 0 (-3072) (-8320) (-11456) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 2048 3072 4096 0) (f7 (-6086) 2765 2048 1024 2048 0 (-7788)) (f7 589 1741 1024 0 (-1843) 2048 0) (f7 1587 1229 (-5427) (-9011) (-5427) 1024 2048) (f7 2765 1741 (-1843) 0 1024 2048 (-1187)) (f7 0 2765 1741 1229 1741 0 0) (f7 0 0 2765 2253 2765 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5965) (-7706) (-21990) 0) (f7 (-18528) (-3917) (-154) 102 (-154) 0 (-20230)) (f7 (-8013) (-461) 691 (-2509) 998 (-154) 0) (f7 (-5734) 512 1664 (-4813) (-2509) 102 (-6118)) (f7 (-1613) (-461) (-205) 947 (-205) (-154) (-1306)) (f7 0 (-1613) (-461) 358 (-461) 0 0) (f7 0 0 (-1613) (-5709) (-8588) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 794 589 2765 0) (f7 (-5626) 1306 461 (-358) 461 0 (-7327)) (f7 1306 154 205 (-8038) (-4198) 461 1613) (f7 1050 (-102) (-8038) (-11878) (-8038) (-512) 640) (f7 0 154 (-4198) (-8038) (-4198) 461 1613) (f7 0 1306 154 (-102) 154 0 0) (f7 0 0 1306 1050 1306 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 6912 3072 768 0) (f7 28416 19968 13056 7680 3840 0 768) (f7 30720 22272 15360 9984 6144 3840 3072) (f7 34560 26112 19200 13824 9984 7680 6912) (f7 39936 31488 24576 19200 15360 13056 12288) (f7 0 38400 31488 26112 22272 0 0) (f7 0 0 39936 34560 30720 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-10998) (-11474) (-10998) 0) (f7 (-10047) (-11474) (-11949) (-11474) (-11949) 0 (-11949)) (f7 (-10523) (-10998) (-11474) (-11949) (-11474) (-11949) (-12425)) (f7 (-10047) (-11474) (-11949) (-11474) (-11949) (-12425) (-11949)) (f7 (-11070) (-11545) (-12021) (-11949) (-11474) (-18859) (-13376)) (f7 0 (-11070) (-11545) (-12021) (-11949) 0 0) (f7 0 0 (-11070) (-11545) (-11474) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 5451 4976 5451 0) (f7 7757 6331 5855 5927 5451 0 5451) (f7 6331 5855 (-24498) 5855 5927 4904 4429) (f7 5855 6331 5855 6331 5855 4429 3953) (f7 6331 5855 (-24287) 5855 5380 4904 4429) (f7 0 0 5855 5380 5855 0 0) (f7 0 0 5380 4904 5380 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-538) (-3866) (-16614) 0) (f7 (-13152) (-1101) 1702 870 1126 0 1126) (f7 (-4173) 819 3507 (-3277) 2534 1126 0) (f7 (-333) 1075 (-3277) 3712 2304 896 (-2790)) (f7 (-589) 819 (-461) 2304 (-461) 1126 (-282)) (f7 0 (-1101) 819 1075 1126 0 0) (f7 0 0 (-4835) (-333) (-4748) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 333 589 (-7552) 0) (f7 1690 282 (-1126) (-1075) (-819) 0 1997) (f7 282 (-2406) (-896) (-12646) (-8294) (-2099) 589) (f7 512 (-896) (-12646) (-16998) (-12646) (-1075) 333) (f7 0 (-2406) (-8294) (-12646) (-8294) (-2099) (-1494)) (f7 0 282 (-1126) (-870) (-2406) 0 0) (f7 0 0 282 538 (-294) 0 0)
private def a0 : Fin 7 → ℤ := f7 840 0 1205 756 425 607 789
private def a1 : Fin 7 → ℤ := f7 234 416 598 149 (-182) 0 182
private def a2 : Fin 7 → ℤ := f7 (-278) (-755) (-86) (-525) (-781) (-755) (-329)
private def b0 : Fin 7 → ℤ := f7 (-36822) (-33782) (-33558) (-33931) (-33472) (-33844) (-33385)
private def b1 : Fin 7 → ℤ := f7 (-3799) (-758) (-535) (-907) (-448) (-821) (-362)
private def b2 : Fin 7 → ℤ := f7 256 0 (-576) 86 342 128 (-128)
private def a3 : Fin 7 → ℤ := f7 (-5144) (-3768) (-4152) (-4536) (-4545) (-4929) (-5313)
private def a4 : Fin 7 → ℤ := f7 (-4659) 0 (-202) 0 (-384) (-307) (-691)
private def a5 : Fin 7 → ℤ := f7 393 470 86 287 (-97) (-5802) (-490)
private def a6 : Fin 7 → ℤ := f7 307 (-77) 0 (-384) (-307) (-691) (-489)
private def a7 : Fin 7 → ℤ := f7 (-768) 384 0 202 (-182) (-105) (-1257)
private def b3 : Fin 7 → ℤ := f7 (-307) (-691) (-307) (-384) 0 (-77) 307
private def b4 : Fin 7 → ℤ := f7 (-1382) (-998) (-1075) (-691) (-1075) (-691) (-768)
private def b5 : Fin 7 → ℤ := f7 (-614) (-998) (-614) (-691) (-307) (-384) 0
private def b6 : Fin 7 → ℤ := f7 384 0 384 307 691 614 998
private def b7 : Fin 7 → ℤ := f7 (-1843) 77 0 384 0 384 (-768)
private def a8 : Fin 7 → ℤ := f7 (-13189) (-16730) (-13189) (-13189) (-13787) (-13189) (-13189)
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3712)
private def a10 : Fin 7 → ℤ := f7 0 0 (-2602) 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2944)
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 (-4841) (-6493) 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 441 460 230 0 19 (-211) (-441)
private def a14 : Fin 7 → ℤ := f7 (-84) (-66) (-295) (-525) (-507) (-737) (-1780)
private def a15 : Fin 7 → ℤ := f7 460 66 0 512 1104 270 2666
private def b13 : Fin 7 → ℤ := f7 (-483) (-363) (-242) (-121) 0 0 242
private def b14 : Fin 7 → ℤ := f7 (-363) (-363) (-242) (-121) 0 121 242
private def b15 : Fin 7 → ℤ := f7 (-4641) 121 363 363 363 604 725
private def a16 : Fin 7 → ℤ := f7 (-333) 570 333 96 51 (-109) (-77)
private def a17 : Fin 7 → ℤ := f7 0 (-237) (-474) (-518) (-678) (-646) (-883)
private def a18 : Fin 7 → ℤ := f7 (-307) (-256) (-381) (-154) (-381) (-51) 0
private def a19 : Fin 7 → ℤ := f7 (-4400) (-4349) 205 256 307 358 410
private def a20 : Fin 7 → ℤ := f7 (-34303) (-33944) (-34069) (-33842) (-34069) (-33739) (-33995)
private def a21 : Fin 7 → ℤ := f7 33535 33586 33637 33688 33663 33791 33842
private def b16 : Fin 7 → ℤ := f7 0 (-2630) (-253) (-870) 973 (-2560) (-995)
private def b17 : Fin 7 → ℤ := f7 (-2589) (-1955) (-1513) (-2207) (-1616) 0 2378
private def b18 : Fin 7 → ℤ := f7 0 80 (-102) (-23) (-205) (-125) (-307)
private def b19 : Fin 7 → ℤ := f7 102 (-80) 0 (-182) (-1962) (-9040) (-205)
private def b20 : Fin 7 → ℤ := f7 23 102 (-80) 0 (-182) (-102) (-285)
private def b21 : Fin 7 → ℤ := f7 102 (-154) 0 80 (-102) (-23) (-205)
private def a22 : Fin 7 → ℤ := f7 (-6067) 205 (-256) 0 (-256) 205 (-51)
private def a23 : Fin 7 → ℤ := f7 (-25189) (-24907) (-25368) (-25112) (-25368) (-24907) (-25163)
private def a24 : Fin 7 → ℤ := f7 461 205 (-230) 0 (-512) 205 461
private def b22 : Fin 7 → ℤ := f7 (-51) 384 (-51) 0 (-51) 0 (-435)
private def b23 : Fin 7 → ℤ := f7 (-819) (-768) (-1203) (-768) (-1203) (-1152) (-1203)
private def b24 : Fin 7 → ℤ := f7 1203 768 0 768 819 384 819
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m14 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 30467 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 96 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -17787 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 125 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 37356 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 192 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 118 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -6077 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 641 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 96 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -3969 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -13189 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 41 * s ^ 2), (10, a15, 4, fun s => 160 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -204 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun s => 24 * s ^ 2), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 64 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 192 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -24702 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -33819 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 96 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 4, fun s => 160 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun s => 128 * s ^ 2), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 64 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -2070 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 192 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1019247 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2674964 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3694211 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 30467 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_12, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_12, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -17787 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 125 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 37356 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 118 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -6077 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 641 := by
    convert chainVal_zero_le_dpList xq sx0 641 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ -3969 := by
    convert chainVal_zero_le_dpList xq sx1 (-3969) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (0) ≤ -13189 := by
    convert chainVal_zero_le_dpList xq sx2 (-13189) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (41 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ -204 := by
    convert chainVal_zero_le_dpList xq sx3 (-204) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq32, Xf_40]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (24 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -24702 := by
    convert chainVal_zero_le_dpList xq sx5 (-24702) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ -33819 := by
    convert chainVal_zero_le_dpList yq sy0 (-33819) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (96 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (160 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_40]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ -2070 := by
    convert chainVal_zero_le_dpList yq sy4 (-2070) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m14 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 125 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 118 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 96 * Sx q 7 ^ 2 + 41 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 24 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 96 * Sy q 7 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-3515) (-2747) (-2491) (-1296) 1 0 (-1573)) (f7 1318 (-517) 1 (-1410) 33488 0 0) (f7 1 2684 (-2746) 33904 (-2138) 34320 0) (f7 0 (-1786) 57888 1 449 59 25120) (f7 (-3515) 17051 (-3515) (-191) 15488 (-656) 1) (f7 58464 (-3515) (-624) 1 39312 (-3515) 59040) (f7 (-3515) 1 35568 507 (-3515) 64800 (-1883))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 16117 17861 25221 0) (f7 24533 14245 9056 7675 9056 14117 25104) (f7 17989 9184 5083 4299 5083 9056 18341) (f7 16160 7675 4299 3515 4299 7675 16341) (f7 18277 9227 5083 4299 5083 9099 18523) (f7 0 14437 9227 7675 9227 0 0) (f7 0 0 18299 16107 18224 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1307 1019 (-53) 0) (f7 635 1243 624 69 624 1019 987) (f7 1371 496 (-1211) (-2363) (-1211) 624 1019) (f7 1264 69 (-2363) (-3515) (-2363) 69 1083) (f7 1083 453 (-1211) (-2363) (-1211) 581 837) (f7 0 1051 453 69 453 0 0) (f7 0 0 1061 1317 1136 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-859) (-955) (-987) 0) (f7 (-155) (-443) (-667) (-827) (-923) (-1019) (-1179)) (f7 (-59) (-347) (-571) (-731) (-827) (-987) (-1147)) (f7 101 (-187) (-411) (-571) (-667) (-891) (-1051)) (f7 325 37 (-187) (-347) (-507) (-731) (-891)) (f7 0 325 101 (-59) (-283) 0 0) (f7 0 0 453 293 5 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 384 480 768 0) (f7 384 480 384 (-53) 384 672 (-1499)) (f7 288 384 96 192 (-1013) 341 (-64)) (f7 384 96 0 0 192 (-53) 160) (f7 288 192 96 (-2005) (-1013) 395 (-245)) (f7 0 288 192 107 203 0 0) (f7 0 0 480 395 491 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-192) (-96) (-2192) 0) (f7 (-11) (-96) (-192) (-629) (-235) 96 (-2075)) (f7 (-96) 0 (-1589) (-2581) (-288) (-235) (-640)) (f7 (-192) (-288) (-384) (-3573) (-2581) 96 576) (f7 (-288) (-384) (-1589) (-2581) (-288) 0 480) (f7 0 (-288) (-405) (-629) (-192) 0 0) (f7 0 0 (-597) 0 96 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-272) (-16) 2677 0) (f7 277 565 (-245) (-864) (-245) 693 2603) (f7 (-171) (-1365) (-3264) (-4480) (-3264) (-1237) 960) (f7 (-341) (-1856) (-4480) (-5696) (-4480) (-1856) 960) (f7 (-459) (-1408) (-3264) (-4480) (-3264) (-1280) 779) (f7 0 (-645) (-1435) (-1883) (-1435) 0 0) (f7 0 0 (-533) (-341) (-459) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-949) (-501) 75 0) (f7 (-2101) (-2037) (-1845) (-1525) (-1077) (-576) 0) (f7 (-2549) (-2485) (-2293) (-1973) (-1600) (-1152) (-576)) (f7 (-2869) (-2805) (-2613) (-2368) (-2048) (-1600) (-1024)) (f7 (-3061) (-2997) (-2880) (-2688) (-2368) (-1920) (-1344)) (f7 0 (-3136) (-3072) (-2880) (-2560) 0 0) (f7 0 0 (-3136) (-2944) (-2624) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 5147 4475 3995 0) (f7 7835 6587 5531 4667 3995 3515 3227) (f7 7547 6299 5243 4379 3707 3227 2939) (f7 7451 6203 5147 4283 3611 3131 2843) (f7 7547 6299 5243 4379 3707 3227 2939) (f7 0 6587 5531 4667 3995 0 0) (f7 0 0 6011 5147 4475 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 7440 5851 10000 0) (f7 4875 5067 3275 3648 2421 3573 10171) (f7 4624 3333 453 229 (-400) 1840 3195) (f7 4368 2757 (-848) (-1072) (-1701) 1136 3109) (f7 4283 3237 400 176 (-453) 1744 2960) (f7 0 4795 3024 3568 2171 0 0) (f7 0 0 5232 6416 4453 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2731) (-1792) (-171) 0) (f7 (-5291) (-4693) (-4096) (-3328) (-2389) (-1280) 0) (f7 (-5547) (-5120) (-4523) (-3755) (-2816) (-1707) (-427)) (f7 (-5803) (-5376) (-4779) (-4011) (-3072) (-1963) (-683)) (f7 (-5888) (-5461) (-4864) (-4096) (-3157) (-2048) (-768)) (f7 0 (-5376) (-4779) (-4011) (-3072) 0 0) (f7 0 0 (-4523) (-3755) (-2816) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 2475 3015 2896 0) (f7 4037 2687 59 (-919) 2421 1919 2421) (f7 3463 3712 (-3087) (-4661) (-3161) 1947 2065) (f7 3099 (-55) 2763 (-6071) (-4571) (-951) 1947) (f7 3356 768 2407 (-4480) (-2980) 0 2065) (f7 0 2644 2288 2169 2288 0 0) (f7 0 0 2407 2288 2407 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 6351 5995 5631 0) (f7 8116 7181 3039 5757 2964 4899 5401) (f7 5621 2788 (-107) (-1679) (-181) 4927 5045) (f7 5257 2104 (-1516) (-3088) (-1591) 2029 4927) (f7 5515 2927 75 (-1497) 0 2980 5045) (f7 0 4803 3017 5149 5268 0 0) (f7 0 0 5387 5268 5387 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1707) (-2155) (-5627) 0) (f7 (-4939) 299 171 256 171 (-1003) 171) (f7 (-2283) 43 256 0 427 171 (-85)) (f7 (-1749) 256 (-256) (-768) 555 299 43) (f7 (-256) 0 256 512 256 128 299) (f7 0 (-1323) 0 256 0 0 0) (f7 0 0 (-2592) 0 256 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 256 (-2725) 0) (f7 (-2037) 128 0 (-256) 0 256 512) (f7 (-299) (-128) (-299) (-1963) (-256) 0 256) (f7 (-43) (-299) (-1963) (-2859) 0 (-299) 0) (f7 85 (-171) (-1067) (-1963) (-256) (-43) 213) (f7 0 85 (-171) (-256) (-171) 0 0) (f7 0 0 85 (-331) (-768) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-213) 75 0 0) (f7 331 43 (-117) (-96) (-117) (-1099) 0) (f7 (-2251) (-245) 43 0 171 (-117) 0) (f7 (-1781) 0 (-800) 0 288 0 (-288)) (f7 (-576) (-288) 0 (-288) (-224) (-160) (-448)) (f7 0 (-576) (-288) 0 (-288) 0 0) (f7 0 0 (-576) (-1728) (-2485) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 288 576 (-1925) 0) (f7 736 448 288 (-75) 288 576 864) (f7 448 160 0 288 (-971) 288 (-277)) (f7 288 0 (-1931) (-2891) (-1931) (-75) 288) (f7 0 117 (-971) (-1931) (-43) 245 (-459)) (f7 0 288 117 96 117 0 0) (f7 0 0 (-75) 213 (-160) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-56) (-224) (-888) 0) (f7 168 (-608) (-56) (-112) (-280) (-336) (-280)) (f7 112 (-1731) (-4093) (-56) (-4181) (-280) (-224)) (f7 56 (-2261) (-5349) (-112) (-5437) (-2117) (-293)) (f7 0 (-56) (-3917) (-5269) (-4005) (-1325) (-461)) (f7 0 (-224) (-168) (-112) (-293) 0 0) (f7 0 0 (-224) (-168) (-237) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 7224 7280 7336 0) (f7 7573 5613 7224 2048 3099 7168 7112) (f7 7405 3339 (-176) 7224 (-264) 7112 7056) (f7 7336 7392 (-1816) (-3552) 7224 2248 7000) (f7 6669 7336 0 (-1736) 7168 3424 6480) (f7 0 7392 7224 2624 3504 0 0) (f7 0 0 7168 6840 7168 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-235) (-1195) (-4091) 0) (f7 661 523 171 117 320 (-32) (-3973)) (f7 (-1323) 171 (-181) (-1024) (-320) 320 (-32)) (f7 (-981) 64 (-1024) (-1728) (-1024) 64 (-1163)) (f7 (-1611) 0 352 (-1024) 0 128 (-224)) (f7 0 (-352) 0 64 0 0 0) (f7 0 0 (-1632) (-288) (-1557) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 288 352 704 0) (f7 576 224 (-203) (-693) 0 352 (-1275)) (f7 224 (-128) 0 (-2933) (-1845) (-203) 0) (f7 288 (-693) 0 0 (-2933) (-693) 0) (f7 32 (-373) 32 (-2933) 181 (-171) (-309)) (f7 0 32 (-320) (-117) (-373) 0 0) (f7 0 0 32 235 181 0 0)
private def a0 : Fin 7 → ℤ := f7 (-395) (-159) 0 (-127) (-181) (-308) (-149)
private def a1 : Fin 7 → ℤ := f7 (-363) (-127) 32 (-95) (-149) (-276) (-117)
private def a2 : Fin 7 → ℤ := f7 43 64 0 (-117) (-299) (-267) (-75)
private def b0 : Fin 7 → ℤ := f7 (-935) (-896) (-39) 0 36 0 111
private def b1 : Fin 7 → ℤ := f7 (-251) (-212) (-176) (-140) (-101) (-137) (-27)
private def b2 : Fin 7 → ℤ := f7 64 0 (-181) 75 139 203 288
private def a3 : Fin 7 → ℤ := f7 0 192 768 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-1019) 0 (-21) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 (-1019) 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 12000 9856 8224 6848 5984 5323 5280
private def b4 : Fin 7 → ℤ := f7 (-224) (-128) (-160) (-64) (-160) (-64) (-96)
private def b5 : Fin 7 → ℤ := f7 (-128) (-160) (-128) (-160) (-64) (-96) 0
private def b6 : Fin 7 → ℤ := f7 96 0 96 64 160 (-21) 160
private def b7 : Fin 7 → ℤ := f7 (-352) (-64) (-96) 0 (-96) 0 (-288)
private def a8 : Fin 7 → ℤ := f7 107 32 0 (-32) (-181) (-213) (-1275)
private def a9 : Fin 7 → ℤ := f7 (-11) (-43) (-117) (-149) (-181) (-213) (-1365)
private def a10 : Fin 7 → ℤ := f7 32 0 (-75) (-107) (-139) (-171) (-245)
private def a11 : Fin 7 → ℤ := f7 64 32 0 (-75) (-107) (-139) (-171)
private def a12 : Fin 7 → ℤ := f7 107 203 128 96 64 32 (-1120)
private def b8 : Fin 7 → ℤ := f7 0 (-3627) 0 0 (-80) (-544) 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1419)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-917) 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 376 288 88 0 (-88) (-288) 27
private def a14 : Fin 7 → ℤ := f7 (-211) 104 (-96) (-184) (-272) (-472) (-560)
private def a15 : Fin 7 → ℤ := f7 (-115) 45 0 160 384 45 384
private def b13 : Fin 7 → ℤ := f7 3091 3099 3179 3187 3267 2955 3307
private def b14 : Fin 7 → ℤ := f7 445 133 213 221 301 309 389
private def b15 : Fin 7 → ℤ := f7 (-2093) (-653) (-493) (-613) (-571) (-525) (-445)
private def a16 : Fin 7 → ℤ := f7 (-1035) (-80) (-53) (-224) 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 (-2261) (-2235) (-2235) (-2235) (-2235) (-2235) (-2235)
private def a19 : Fin 7 → ℤ := f7 2155 1189 2181 2181 2181 2208 2235
private def a20 : Fin 7 → ℤ := f7 0 53 32 53 53 53 53
private def a21 : Fin 7 → ℤ := f7 (-53) (-117) (-53) (-64) (-181) (-64) 0
private def b16 : Fin 7 → ℤ := f7 0 (-1184) (-971) (-2219) (-117) 437 1077
private def b17 : Fin 7 → ℤ := f7 (-1077) (-2261) (-2048) (-1408) (-853) (-213) 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1867)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1483)
private def b20 : Fin 7 → ℤ := f7 (-2288) (-2288) (-2309) (-2288) (-2309) (-2288) (-4155)
private def b21 : Fin 7 → ℤ := f7 2288 2096 2096 2288 2288 2245 1925
private def a22 : Fin 7 → ℤ := f7 (-1733) 0 (-144) (-16) (-53) (-91) (-1723)
private def a23 : Fin 7 → ℤ := f7 (-203) (-75) (-245) (-192) (-229) (-267) (-245)
private def a24 : Fin 7 → ℤ := f7 171 192 117 75 (-117) 0 128
private def b22 : Fin 7 → ℤ := f7 (-3904) (-2219) (-2219) (-2144) (-2219) (-2112) (-2144)
private def b23 : Fin 7 → ℤ := f7 (-720) (-667) (-688) (-613) (-645) (-539) (-613)
private def b24 : Fin 7 → ℤ := f7 613 539 421 613 688 667 720
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m14 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 24 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -522 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 24 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 2747 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 21 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 3868 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 29 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 7281 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 14 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 7056 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -295 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 48 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -180 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 26 * s ^ 2), (10, a15, 4, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -88 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -90 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 12 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 48 * s ^ 2), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 24 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 5216 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 4, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3099 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun s => 10 * s ^ 2), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -360 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -2144 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 434804 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 454771 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 5 && (q i).val == 4)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 4) = false := beq_false_of_ne (fun e => hne_5_4 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 5 && (q i).val == 12)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 12) = false := beq_false_of_ne (fun e => hne_5_12 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 889575 + ∑ i : Fin 49, Mtot i (q i) := by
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
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -522 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2747 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 21 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 3868 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 29 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 7281 := by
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
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 14 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 7056 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -295 := by
    convert chainVal_zero_le_dpList xq sx0 (-295) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (8 * Sx q 7 ^ 2) ≤ -180 := by
    convert chainVal_zero_le_dpList xq sx2 (-180) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (26 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -88 := by
    convert chainVal_zero_le_dpList xq sx3 (-88) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq32, Xf_40]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -90 := by
    convert chainVal_zero_le_dpList xq sx5 (-90) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy0 12 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2) ≤ 5216 := by
    convert chainVal_zero_le_dpList yq sy1 5216 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (40 * Sy q 11 ^ 2) ≤ 3099 := by
    convert chainVal_zero_le_dpList yq sy3 3099 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_40]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (10 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ -360 := by
    convert chainVal_zero_le_dpList yq sy4 (-360) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -2144 := by
    convert chainVal_zero_le_dpList yq sy5 (-2144) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 21 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 29 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 14 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 48 * Sx q 21 ^ 2 + 8 * Sx q 7 ^ 2 + 26 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 48 * Sy q 21 ^ 2 + 24 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 10 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sx q 15), sq_nonneg (Sy q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-13358) (-11822) (-11310) (-9037) 1 0 0) (f7 (-3799) (-4973) 1 (-10317) 66976 0 0) (f7 0 3272 (-11597) 67808 (-11179) 68640 1) (f7 0 (-18187) 115776 (-10993) 1 (-8525) 50240) (f7 (-13358) 11247 (-13358) 2889 (-4122) (-7979) 0) (f7 116928 (-13358) (-7117) (-5328) 78624 (-13358) 118080) (f7 (-13358) 8139 71136 2834 (-13358) 129600 (-9807))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 38447 42191 56985 0) (f7 55981 34703 24557 21678 24557 34703 56876) (f7 42391 24557 16494 14926 16494 24557 42874) (f7 38573 21678 14926 13358 14926 21707 38765) (f7 43085 24779 16494 14926 16494 24779 43056) (f7 0 35243 24779 21803 24779 34926 0) (f7 0 0 42987 38573 42987 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3599) (-3471) (-6649) 0) (f7 (-5645) (-3727) (-5197) (-6190) (-5197) (-3727) (-6540)) (f7 (-3671) (-5197) (-8750) (-11054) (-8750) (-5197) (-4154)) (f7 (-3725) (-6190) (-11054) (-13358) (-11054) (-6219) (-3917)) (f7 (-4365) (-5419) (-8750) (-11054) (-8750) (-5419) (-4336)) (f7 0 (-4267) (-5419) (-6315) (-5419) (-3950) 0) (f7 0 0 (-4267) (-3725) (-4267) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 512 192 0 0) (f7 2219 1600 1024 576 256 (-64) (-256)) (f7 2496 1792 1216 768 320 0 (-192)) (f7 2816 2112 1536 960 512 192 0) (f7 3264 2560 1856 1280 832 512 320) (f7 0 3008 2304 1728 1280 960 0) (f7 0 0 2880 2304 1856 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1506) (-960) (-384) 0) (f7 (-1890) (-1314) (-1536) (-1728) (-1536) (-960) 0) (f7 (-1055) (-1506) (-1823) (-1920) (-1728) (-1152) (-192)) (f7 (-1631) (-1854) (-2046) (-2112) (-1920) (-1344) (-384)) (f7 (-1854) (-2046) (-2238) (-2046) (-1728) (-1152) (-192)) (f7 0 (-1854) (-2046) (-1854) (-1278) (-576) 0) (f7 0 0 (-1470) (-1278) (-702) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 2046 2238 2814 0) (f7 1536 2238 2015 1823 2015 2591 3551) (f7 2112 2015 (-865) 1247 1439 2015 2975) (f7 1920 1698 (-2849) 1055 1247 1026 2783) (f7 1344 1506 1314 1247 1439 2015 2975) (f7 0 1698 1506 1698 2015 2591 0) (f7 0 0 2082 2274 2850 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-12764) (-12415) (-7002) 0) (f7 (-14169) (-12921) (-14778) (-15929) (-14715) (-12892) (-7226)) (f7 (-12643) (-14840) (-18780) (-21242) (-18717) (-14810) (-13131)) (f7 (-12890) (-16025) (-21277) (-23739) (-21214) (-16025) (-13087)) (f7 (-13274) (-14999) (-18717) (-21179) (-18654) (-14970) (-13250)) (f7 0 (-13591) (-15130) (-16185) (-15068) (-13244) 0) (f7 0 0 (-13498) (-13114) (-13436) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 11578 12474 13626 0) (f7 9274 9402 9786 10426 11322 12250 13402) (f7 8378 8506 8890 9530 10202 11098 12250) (f7 7738 7866 8250 8666 9306 10202 11354) (f7 7354 7482 7642 8026 8666 9562 10714) (f7 0 7130 7258 7642 8282 9178 0) (f7 0 0 7130 7514 8154 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-880) (-880) (-880) 0) (f7 (-880) (-880) (-880) (-880) (-880) (-880) (-880)) (f7 (-880) (-880) (-880) (-880) (-880) (-880) (-880)) (f7 (-880) (-880) (-880) (-880) (-880) (-880) (-880)) (f7 (-880) (-880) (-880) (-880) (-880) (-880) (-880)) (f7 0 (-880) (-880) (-880) (-880) (-880) 0) (f7 0 0 (-880) (-880) (-880) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7080) (-132) 853 0) (f7 853 (-1616) (-2955) (-10768) (-2955) (-11827) 853) (f7 853 (-5060) (-8482) (-17606) (-8482) (-15271) (-14898)) (f7 853 (-5999) (-10732) (-19856) (-10732) (-16239) (-14607)) (f7 853 (-4588) (-7788) (-16912) (-7788) (-14799) (-14386)) (f7 0 853 (-169) (-7885) (-169) (-9040) 0) (f7 0 0 853 (-5425) 853 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 2503 1820 1593 0) (f7 1662 1648 2503 (-5837) (-4074) 455 683) (f7 568 2503 (-10695) 683 0 (-228) 0) (f7 2588 (-4347) 683 (-16538) (-228) (-455) (-228)) (f7 56 767 (-10513) (-228) (-455) (-228) 0) (f7 0 540 (-143) (-370) (-228) 85 0) (f7 0 0 85 (-143) 85 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 2958 2275 2048 0) (f7 1684 (-236) 2958 1820 1138 910 705) (f7 4180 2958 (-10240) 1138 455 228 455) (f7 505 1905 1138 455 228 0 228) (f7 2360 1222 (-10058) 228 0 228 455) (f7 0 (-911) 312 85 228 540 0) (f7 0 0 540 312 540 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-225) (-512) 0 0) (f7 (-10688) 66 0 287 0 (-512) 0) (f7 287 0 512 770 512 0 (-512)) (f7 (-225) 287 770 2306 770 258 (-222)) (f7 (-5568) (-222) 290 770 290 (-222) (-734)) (f7 0 (-734) (-222) 258 (-222) (-734) 0) (f7 0 0 (-5470) (-222) 290 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 222 734 1246 0) (f7 (-4322) 734 222 (-258) 222 734 (-5217)) (f7 734 222 (-1794) (-1794) (-1282) 222 734) (f7 222 (-258) (-1794) (-258) (-1794) (-287) 225) (f7 512 0 (-1282) (-1794) (-1282) 0 (-287)) (f7 0 512 0 (-287) 0 (-66) 0) (f7 0 0 512 225 512 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 64 (-354) 222 0) (f7 (-9442) (-354) 222 640 222 (-354) 222) (f7 (-354) 222 576 222 798 222 (-354)) (f7 0 576 0 576 222 576 0) (f7 (-576) 0 576 0 126 0 (-576)) (f7 0 (-576) 0 514 0 (-576) 0) (f7 0 0 (-576) (-2914) 514 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 62 576 1152 0) (f7 (-3520) 576 0 (-514) 0 576 1152) (f7 576 0 (-126) 0 (-576) 0 576) (f7 0 (-576) (-4321) 354 0 (-576) 0) (f7 354 (-222) (-2401) (-222) (-2401) (-222) 354) (f7 0 354 (-222) (-640) (-222) 354 0) (f7 0 0 354 (-64) 354 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1536 384 0) (f7 0 0 0 0 0 768 384) (f7 0 0 0 0 0 0 1536) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 306 0 306 0) (f7 657 352 306 0 (-306) 0 306) (f7 352 46 352 306 0 (-306) 0) (f7 46 352 306 0 (-10629) (-611) (-306)) (f7 0 306 0 (-306) (-611) (-917) (-611)) (f7 0 0 306 0 (-306) (-611) 0) (f7 0 0 75 380 611 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-686) (-380) (-75) 0) (f7 611 (-306) (-611) (-380) (-611) (-306) 0) (f7 306 611 306 0 (-306) (-611) (-306)) (f7 0 306 0 (-306) (-611) (-657) (-352)) (f7 (-306) 0 (-306) (-611) (-657) (-352) (-657)) (f7 0 (-306) 0 (-306) (-611) (-657) 0) (f7 0 0 (-306) (-611) (-306) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 7710 7807 (-109) 0) (f7 894 7807 8511 8414 8511 7807 0) (f7 7807 8511 9215 8511 9215 8511 5074) (f7 7902 8606 8511 9215 9697 8414 7710) (f7 7585 8289 8993 9697 8993 8289 7585) (f7 0 7585 8289 8289 8289 7585 0) (f7 0 0 7585 6399 4961 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7585) (-7585) (-6881) 0) (f7 (-10143) (-7585) (-8289) (-8993) (-8289) (-7585) (-6881)) (f7 (-7585) (-8289) (-11839) (-14015) (-8993) (-8289) (-7585)) (f7 (-7710) (-8993) (-9697) (-16191) (-8511) (-8606) (-7902)) (f7 (-7807) (-8511) (-11839) (-8511) (-11839) (-8511) (-7807)) (f7 0 (-7807) (-8511) (-8414) (-8511) (-7807) 0) (f7 0 0 (-7807) (-7710) (-7807) 0 0)
private def a0 : Fin 7 → ℤ := f7 140 (-597) 168 (-136) (-14) (-28) 14
private def a1 : Fin 7 → ℤ := f7 168 (-135) 196 (-107) 14 0 43
private def a2 : Fin 7 → ℤ := f7 200 72 0 (-54) (-182) (-407) 74
private def b0 : Fin 7 → ℤ := f7 2 (-1906) 43 44 43 0 87
private def b1 : Fin 7 → ℤ := f7 (-99) (-101) (-58) (-57) (-58) (-101) (-14)
private def b2 : Fin 7 → ℤ := f7 128 0 (-542) 0 128 256 397
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 35 (-1494) 35 35 0 35 35
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 1041 996 1060 1015 1079 1550 1614
private def b4 : Fin 7 → ℤ := f7 (-9824) (-9760) (-9805) (-9741) (-9805) (-9760) (-9786)
private def b5 : Fin 7 → ℤ := f7 (-38) (-83) (-19) (-83) (-19) (-64) 0
private def b6 : Fin 7 → ℤ := f7 26 (-38) 26 (-19) 45 (-19) 45
private def b7 : Fin 7 → ℤ := f7 (-64) 0 (-45) 19 (-45) 19 (-173)
private def a8 : Fin 7 → ℤ := f7 2020 1015 339 192 192 738 1508
private def a9 : Fin 7 → ℤ := f7 (-92) (-192) (-237) (-270) (-459) (-414) (-606)
private def a10 : Fin 7 → ℤ := f7 544 589 397 205 15 (-15) (-207)
private def a11 : Fin 7 → ℤ := f7 192 0 45 (-145) (-177) (-367) (-322)
private def a12 : Fin 7 → ℤ := f7 (-576) 0 (-190) (-222) (-412) (-367) (-943)
private def b8 : Fin 7 → ℤ := f7 9408 6912 4800 3072 1728 768 192
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 1689 1689 1689 1689 1689 1689 1689
private def b11 : Fin 7 → ℤ := f7 (-1689) (-1689) (-1689) (-1689) (-1689) (-1689) (-1689)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 547 241 0 (-40) (-19) (-287) (-593)
private def a14 : Fin 7 → ℤ := f7 254 275 (-31) (-299) (-320) (-502) (-559)
private def a15 : Fin 7 → ℤ := f7 254 0 64 95 (-158) (-222) (-542)
private def a16 : Fin 7 → ℤ := f7 796 476 222 158 (-95) (-64) 0
private def b13 : Fin 7 → ℤ := f7 269 112 91 (-56) 0 21 135
private def b14 : Fin 7 → ℤ := f7 306 0 (-21) (-77) 36 44 23
private def b15 : Fin 7 → ℤ := f7 (-192) (-64) 0 128 0 (-64) (-384)
private def b16 : Fin 7 → ℤ := f7 239 (-81) (-145) (-273) (-145) (-81) 47
private def a17 : Fin 7 → ℤ := f7 5111 3009 3063 2369 2369 0 3330
private def a18 : Fin 7 → ℤ := f7 (-2176) (-2774) (-4214) (-4822) (-4918) (-4855) (-3957)
private def a19 : Fin 7 → ℤ := f7 (-10954) (-10794) (-10987) (-10857) (-11020) (-10920) (-10792)
private def a20 : Fin 7 → ℤ := f7 10373 10308 10373 10438 10310 10438 10598
private def a21 : Fin 7 → ℤ := f7 36 196 2 133 198 70 198
private def a22 : Fin 7 → ℤ := f7 (-68) (-359) (-130) (-65) (-260) (-65) 95
private def b17 : Fin 7 → ℤ := f7 (-1187) 0 (-2050) 4130 (-2050) 10211 14081
private def b18 : Fin 7 → ℤ := f7 (-11811) (-9989) (-7681) (-4932) (-1600) 2270 3457
private def b19 : Fin 7 → ℤ := f7 29 59 (-34) (-4) 0 30 (-63)
private def b20 : Fin 7 → ℤ := f7 (-121) (-91) (-87) (-57) (-150) (-120) (-116)
private def b21 : Fin 7 → ℤ := f7 33 63 (-30) 0 4 34 (-59)
private def b22 : Fin 7 → ℤ := f7 (-2) (-95) (-65) (-62) (-31) (-124) (-335)
private def a23 : Fin 7 → ℤ := f7 (-17368) (-17368) (-17590) (-17430) (-17590) (-17493) (-17493)
private def a24 : Fin 7 → ℤ := f7 0 188 (-34) (-34) (-34) (-34) (-126)
private def a25 : Fin 7 → ℤ := f7 222 159 0 0 97 (-63) 97
private def b23 : Fin 7 → ℤ := f7 6536 6633 6604 6570 6536 6633 6604
private def b24 : Fin 7 → ℤ := f7 (-7084) (-6988) (-7022) (-7055) (-7084) (-6988) (-7022)
private def b25 : Fin 7 → ℤ := f7 452 418 384 355 355 418 384
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => m15 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m16 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m18 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m14 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m17 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m19 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 32 && s.val == 40)) && (!(i.val == 32 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -3791 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 0 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -880 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 853 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 56 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 148 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m15 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 76 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -298 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 7 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 35 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun s => 48 * s ^ 2), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 48 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 3 * s ^ 2), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 300 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun s => 64 * s ^ 2), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -17305 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 7 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -8146 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 48 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun s => 3 * s ^ 2), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 317 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun s => 64 * s ^ 2), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 672595 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1186594 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_32_40 : q 32 ≠ 40) (hne_32_45 : q 32 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 32 && (q i).val == 40)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 40) = false := beq_false_of_ne (fun e => hne_32_40 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 45)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 45) = false := beq_false_of_ne (fun e => hne_32_45 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1859189 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -3791 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -880 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 853 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 148 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m15 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 76 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -298 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (7 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx0 5 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (0) ≤ 35 := by
    convert chainVal_zero_le_dpList xq sx1 35 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (3 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 300 := by
    convert chainVal_zero_le_dpList xq sx3 300 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -17305 := by
    convert chainVal_zero_le_dpList xq sx5 (-17305) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (7 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (16 * Sy q 7 ^ 2) ≤ -8146 := by
    convert chainVal_zero_le_dpList yq sy1 (-8146) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (48 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (3 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 317 := by
    convert chainVal_zero_le_dpList yq sy3 317 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 20)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (m15 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m16 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m18 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m17 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 76 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 48 * Sx q 14 ^ 2 + 48 * Sx q 7 ^ 2 + 3 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 7 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 7 ^ 2 + 48 * Sy q 14 ^ 2 + 3 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L8

namespace L9
private def U : Fin 49 → ℤ := f49 (f7 (-1963) (-1579) (-1451) (-859) (-1203) 0 0) (f7 437 149 0 (-786) 16744 (-1387) 0) (f7 0 0 (-1499) 16952 (-971) 17160 0) (f7 1493 (-1227) 28944 (-1) (-379) (-715) 12560) (f7 (-1963) 7377 (-1963) 2233 0 (-603) 0) (f7 29232 (-1963) (-811) 197 19656 (-1963) 29520) (f7 (-1963) 3169 17784 133 (-1963) 32400 (-1099))
private def V : Fin 49 → ℤ := f49 (f7 0 12819 0 8259 9259 13071 0) (f7 0 7323 4739 4059 4771 7387 13047) (f7 9195 4739 2747 2355 2747 4803 9323) (f7 8227 4043 2355 1963 2355 4091 8339) (f7 9243 4739 2747 2355 2747 4803 9403) (f7 0 7355 4771 4075 4803 7387 0) (f7 0 0 9323 8307 9371 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-235) 0 453 421 405 0) (f7 0 421 101 (-187) 69 357 (-463)) (f7 485 101 (-811) (-1387) (-811) 37 357) (f7 485 (-171) (-1387) (-1963) (-1387) (-219) 373) (f7 437 101 (-811) (-1387) (-811) 37 277) (f7 0 389 69 (-203) 37 357 0) (f7 0 0 357 405 309 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 256 0 64 16 0 0) (f7 0 304 192 80 0 (-48) (-64)) (f7 528 352 208 96 16 (-32) (-48)) (f7 576 400 256 144 64 16 0) (f7 656 480 336 224 144 96 80) (f7 0 592 448 336 256 208 0) (f7 0 0 592 480 400 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-512) 0 (-416) (-272) (-128) 0) (f7 0 (-368) (-416) (-432) (-384) (-240) 0) (f7 (-368) (-416) (-464) (-1616) (-432) (-288) (-48)) (f7 (-320) (-432) (-480) (-432) (-384) (-240) 0) (f7 (-464) (-448) (-496) (-1616) (-1120) (-160) (-672)) (f7 0 (-400) (-448) (-400) (-256) (-16) 0) (f7 0 0 (-304) (-256) (-112) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 352 0 448 560 704 0) (f7 0 496 416 368 416 560 (-788)) (f7 400 480 368 (-752) 368 512 752) (f7 480 464 416 368 (-752) 176 368) (f7 368 416 368 (-752) (-256) 608 192) (f7 0 464 416 464 352 752 0) (f7 0 0 560 608 752 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 (-368) 0 208 232 1168 0) (f7 0 144 (-272) (-576) (-264) 144 1024) (f7 224 (-304) (-1312) (-1904) (-1272) (-304) 176) (f7 208 (-592) (-1904) (-2496) (-1864) (-576) 176) (f7 160 (-320) (-1328) (-1920) (-1288) (-320) 80) (f7 0 32 (-384) (-672) (-376) 64 0) (f7 0 0 32 64 24 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-512) 0 (-384) (-240) 0 0) (f7 0 (-736) (-704) (-624) (-528) (-368) (-144)) (f7 (-864) (-896) (-880) (-848) (-752) (-592) (-368)) (f7 (-960) (-1008) (-1040) (-1008) (-912) (-752) (-528)) (f7 (-1008) (-1104) (-1136) (-1104) (-1008) (-848) (-624)) (f7 0 (-1136) (-1168) (-1136) (-1040) (-880) 0) (f7 0 0 (-1136) (-1104) (-1008) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1589 0 1589 1589 1589 0) (f7 0 1589 1589 1589 1589 1589 1589) (f7 1589 1589 1589 1589 1589 1589 1589) (f7 1589 1589 1589 1589 1589 1589 1589) (f7 1589 1589 1589 1589 1589 1589 1589) (f7 0 1589 1589 1589 1589 1589 0) (f7 0 0 1589 1589 1589 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 2581 0 2629 3397 5653 0) (f7 0 2005 517 757 1813 4533 5925) (f7 1621 1173 (-907) (-955) 421 3701 5461) (f7 1557 837 (-1547) (-1595) (-219) 3381 5413) (f7 1509 1109 (-971) (-1019) 357 3637 5317) (f7 0 1893 405 661 1701 4453 0) (f7 0 0 2533 3109 3813 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-3072) 0 (-1792) (-1072) 0 0) (f7 0 (-3392) (-2816) (-2224) (-1520) (-688) 272) (f7 (-4032) (-3584) (-3120) (-2544) (-1840) (-1008) (-48)) (f7 (-4096) (-3760) (-3312) (-2736) (-2032) (-1200) (-240)) (f7 (-4144) (-3824) (-3376) (-2800) (-2096) (-1264) (-304)) (f7 0 (-3760) (-3312) (-2736) (-2032) (-1200) 0) (f7 0 0 (-3120) (-2544) (-1840) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 1248 0 624 468 416 0) (f7 0 884 624 (-1648) 208 (-304) (-192)) (f7 68 624 364 208 52 0 52) (f7 0 364 (-3376) 52 0 (-52) 0) (f7 100 208 52 0 (-52) 0 52) (f7 0 156 0 (-52) 0 52 0) (f7 0 0 52 0 52 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 1196 0 (-100) 416 364 0) (f7 0 832 (-1296) (-1700) 156 104 156) (f7 832 (-1268) 312 (-3476) 0 (-52) 0) (f7 572 312 (-3472) 0 (-52) (-104) (-52)) (f7 416 156 0 (-52) (-104) (-52) 0) (f7 0 (-324) (-52) (-104) (-52) 0 0) (f7 0 0 0 (-52) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-32) (-1280) (-32) 0) (f7 0 (-128) 0 96 (-32) (-704) (-3124)) (f7 (-1216) 0 128 224 64 (-64) (-192)) (f7 0 96 224 576 192 64 (-1008)) (f7 (-128) 0 96 192 64 (-64) (-1424)) (f7 0 (-160) (-32) 64 (-64) (-192) 0) (f7 0 0 (-160) (-64) 64 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 64 0 64 160 288 0) (f7 0 192 64 (-64) 32 128 (-1524)) (f7 192 64 (-320) (-448) (-320) 0 128) (f7 64 (-64) (-912) (-96) (-448) (-96) 0) (f7 192 64 (-464) (-912) (-464) 0 128) (f7 0 160 32 (-96) 0 128 0) (f7 0 0 160 32 128 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-3008) 0 (-432) (-544) (-400) 0) (f7 0 (-512) (-368) (-288) (-400) (-544) (-432)) (f7 (-512) (-368) (-224) (-704) (-288) (-432) (-576)) (f7 (-432) (-288) (-144) 288 (-144) (-400) (-1248)) (f7 (-1472) (-368) (-256) (-144) (-288) (-432) (-1632)) (f7 0 (-512) (-400) (-384) (-432) (-576) 0) (f7 0 0 (-544) (-528) (-384) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-672) 0 528 544 656 0) (f7 0 576 432 288 400 512 656) (f7 576 432 0 (-672) 0 368 512) (f7 544 288 (-672) 288 (-672) 288 432) (f7 576 432 0 (-672) 0 368 512) (f7 0 544 400 288 368 512 0) (f7 0 0 544 432 512 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 96 0) (f7 0 0 0 0 0 192 96) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-1920) 0 16 0 176 0) (f7 0 32 208 192 176 0 176) (f7 32 208 352 176 0 176 0) (f7 (-304) 160 176 352 176 112 (-416)) (f7 32 208 32 176 320 144 (-32)) (f7 0 32 208 144 144 (-32) 0) (f7 0 0 32 (-32) 144 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 32 0 32 (-32) (-1036) 0) (f7 0 32 (-144) (-144) (-208) (-32) 144) (f7 32 (-144) (-320) (-176) (-32) (-208) (-32)) (f7 64 (-112) (-1552) 0 (-176) (-160) 16) (f7 0 (-176) 0 (-1552) (-1008) (-208) (-32)) (f7 0 0 (-176) (-464) (-208) (-32) 0) (f7 0 0 0 (-16) (-32) 0 0)
private def a0 : Fin 7 → ℤ := f7 124 124 124 0 44 44 44
private def a1 : Fin 7 → ℤ := f7 92 92 92 12 12 12 12
private def a2 : Fin 7 → ℤ := f7 32 (-48) (-48) (-80) (-48) (-12) 48
private def b0 : Fin 7 → ℤ := f7 2213 1725 2181 2105 2133 2073 2101
private def b1 : Fin 7 → ℤ := f7 64 4 32 (-44) (-16) (-76) (-48)
private def b2 : Fin 7 → ℤ := f7 128 32 0 (-16) (-48) (-16) 16
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-1019) (-1067) (-1035) (-1019) (-1019) (-1019) (-1019)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 1557 1557 1525 1525 2109 2113 2145
private def b4 : Fin 7 → ℤ := f7 (-584) 0 0 (-32) (-32) (-64) (-64)
private def b5 : Fin 7 → ℤ := f7 32 0 0 (-32) (-32) (-32) 0
private def b6 : Fin 7 → ℤ := f7 32 0 0 (-32) (-32) (-32) 0
private def b7 : Fin 7 → ℤ := f7 (-96) 0 0 (-32) (-32) (-64) (-160)
private def a8 : Fin 7 → ℤ := f7 512 264 112 32 32 144 352
private def a9 : Fin 7 → ℤ := f7 0 (-32) (-64) (-72) (-80) (-112) (-160)
private def a10 : Fin 7 → ℤ := f7 8 0 (-48) (-96) (-128) (-160) (-168)
private def a11 : Fin 7 → ℤ := f7 160 112 80 48 16 8 0
private def a12 : Fin 7 → ℤ := f7 (-192) 48 0 (-16) 0 (-32) (-80)
private def b8 : Fin 7 → ℤ := f7 1920 1296 768 336 0 (-576) (-384)
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-632)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-512)
private def a13 : Fin 7 → ℤ := f7 0 (-52) (-48) (-100) (-128) (-180) (-176)
private def a14 : Fin 7 → ℤ := f7 132 80 52 0 4 (-48) (-44)
private def a15 : Fin 7 → ℤ := f7 (-377) (-361) (-377) (-393) (-377) (-393) (-425)
private def a16 : Fin 7 → ℤ := f7 469 437 421 437 373 405 421
private def b13 : Fin 7 → ℤ := f7 32 48 0 16 (-48) (-144) (-128)
private def b14 : Fin 7 → ℤ := f7 192 208 112 48 64 16 32
private def b15 : Fin 7 → ℤ := f7 0 (-16) (-32) (-48) (-64) (-64) (-128)
private def b16 : Fin 7 → ℤ := f7 64 0 (-16) (-16) (-48) (-48) (-64)
private def a17 : Fin 7 → ℤ := f7 0 432 464 368 528 512 (-528)
private def a18 : Fin 7 → ℤ := f7 16 0 (-16) 16 48 80 64
private def a19 : Fin 7 → ℤ := f7 (-144) (-112) (-128) (-96) (-112) (-80) (-48)
private def a20 : Fin 7 → ℤ := f7 80 64 96 80 112 144 176
private def a21 : Fin 7 → ℤ := f7 (-1013) (-981) (-997) (-965) (-981) (-949) (-917)
private def a22 : Fin 7 → ℤ := f7 885 789 901 885 917 893 981
private def b17 : Fin 7 → ℤ := f7 0 (-736) (-48) (-736) (-1376) (-3328) (-3968)
private def b18 : Fin 7 → ℤ := f7 56 56 40 40 24 24 0
private def b19 : Fin 7 → ℤ := f7 (-8) (-8) (-24) (-24) (-48) (-72) (-88)
private def b20 : Fin 7 → ℤ := f7 485 469 469 453 429 405 405
private def b21 : Fin 7 → ℤ := f7 (-341) (-341) (-357) (-357) (-381) (-405) (-421)
private def b22 : Fin 7 → ℤ := f7 (-48) (-72) (-96) (-112) (-112) (-128) (-128)
private def a23 : Fin 7 → ℤ := f7 (-784) 16 16 16 0 0 0
private def a24 : Fin 7 → ℤ := f7 (-32) 0 0 (-16) (-16) (-16) (-80)
private def a25 : Fin 7 → ℤ := f7 16 0 (-32) 0 (-80) (-16) (-32)
private def b23 : Fin 7 → ℤ := f7 72 48 40 32 0 0 (-16)
private def b24 : Fin 7 → ℤ := f7 40 32 24 0 (-32) (-16) (-48)
private def b25 : Fin 7 → ℤ := f7 0 (-32) (-40) (-48) (-72) (-80) (-88)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => m15 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m14 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 341 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 12 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 8 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 0 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 1589 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 16 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 1253 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -52 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m15 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 3 * s ^ 2), (7, a2, 2, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 44 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1019 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun s => 12 * s ^ 2), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 12 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 3 * s ^ 2), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun _ => 0), (4, a19, 2, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 8 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 512 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 24 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 3 * s ^ 2), (7, b2, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 2073 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2113 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 12 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -432 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun s => 20 * s ^ 2), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 20 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun _ => 0), (4, b19, (-2), fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 24 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -16 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 207829 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 243445 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 451274 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 341 := by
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
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (2 + X (q 9) + X (q 29)) ^ 2 + (-2 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 1589 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 1253 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -52 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m15 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList xq sx0 44 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (0) ≤ -1019 := by
    convert chainVal_zero_le_dpList xq sx1 (-1019) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (3 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 512 := by
    convert chainVal_zero_le_dpList xq sx4 512 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_7, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ 2073 := by
    convert chainVal_zero_le_dpList yq sy0 2073 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_7, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (8 * Sy q 7 ^ 2) ≤ 2113 := by
    convert chainVal_zero_le_dpList yq sy1 2113 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (12 * Sy q 14 ^ 2) ≤ -432 := by
    convert chainVal_zero_le_dpList yq sy2 (-432) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_7, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList yq sy5 (-16) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 20)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (m15 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2 + 3 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 8 * Sy q 7 ^ 2 + 12 * Sy q 14 ^ 2 + 20 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 208 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L9


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hq27 : q 27 = 2 := Fin.ext (by simp [hq, h27])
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
  rcases hq39 with heq_39_1 | heq_39_7
  · by_cases heq_32_45 : q 32 = 45
    · by_cases heq_5_4 : q 5 = 4
      · exact L0.bound q heq_5_4 hq11 hq17 hq19_47 hq23 hq27 heq_32_45 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29
      ·
        by_cases heq_5_12 : q 5 = 12
        · by_cases heq_45_4 : q 45 = 4
          · exact L1.bound q heq_5_12 hq11 hq17 hq19_47 hq23 hq27 heq_32_45 hq35 heq_39_1 hq41 hq44 heq_45_4 hq47 hq20 hq29
          ·
            by_cases heq_45_40 : q 45 = 40
            · exact L2.bound q heq_5_12 hq11 hq17 hq19_47 hq23 hq27 heq_32_45 hq35 heq_39_1 hq41 hq44 heq_45_40 hq47 hq20 hq29
            · exact L3.bound q heq_5_12 hq11 hq17 hq19_47 hq23 hq27 heq_32_45 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29 heq_45_4 heq_45_40
        · exact L4.bound q hq11 hq17 hq19_47 hq23 hq27 heq_32_45 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29 heq_5_4 heq_5_12
    ·
      by_cases heq_32_40 : q 32 = 40
      · by_cases heq_5_4 : q 5 = 4
        · exact L5.bound q heq_5_4 hq11 hq17 hq19_47 hq23 hq27 heq_32_40 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29
        ·
          by_cases heq_5_12 : q 5 = 12
          · exact L6.bound q heq_5_12 hq11 hq17 hq19_47 hq23 hq27 heq_32_40 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29
          · exact L7.bound q hq11 hq17 hq19_47 hq23 hq27 heq_32_40 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29 heq_5_4 heq_5_12
      · exact L8.bound q hq11 hq17 hq19_47 hq23 hq27 hq35 heq_39_1 hq41 hq44 hq47 hq20 hq29 heq_32_40 heq_32_45
  · exact L9.bound q hq11 hq17 hq19_47 hq23 hq27 hq35 heq_39_7 hq41 hq44 hq47 hq20 hq29

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2.solve
