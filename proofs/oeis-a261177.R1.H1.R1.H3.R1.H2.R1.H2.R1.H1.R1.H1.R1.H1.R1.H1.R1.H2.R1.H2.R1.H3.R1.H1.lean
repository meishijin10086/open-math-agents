import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: closes 7x7 Delacorte subcase via 9 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1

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

private lemma labels_2 : univ.filter (fun j : Fin 49 => 2 ∣ j.val + 1) = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47} := by decide +kernel
private lemma Sx_2 (q : Equiv.Perm (Fin 49)) : Sx q 2 = X (q 1) + X (q 3) + X (q 5) + X (q 7) + X (q 9) + X (q 11) + X (q 13) + X (q 15) + X (q 17) + X (q 19) + X (q 21) + X (q 23) + X (q 25) + X (q 27) + X (q 29) + X (q 31) + X (q 33) + X (q 35) + X (q 37) + X (q 39) + X (q 41) + X (q 43) + X (q 45) + X (q 47) := by
  unfold Sx; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_2 (q : Equiv.Perm (Fin 49)) : Sy q 2 = Y (q 1) + Y (q 3) + Y (q 5) + Y (q 7) + Y (q 9) + Y (q 11) + Y (q 13) + Y (q 15) + Y (q 17) + Y (q 19) + Y (q 21) + Y (q 23) + Y (q 25) + Y (q 27) + Y (q 29) + Y (q 31) + Y (q 33) + Y (q 35) + Y (q 37) + Y (q 39) + Y (q 41) + Y (q 43) + Y (q 45) + Y (q 47) := by
  unfold Sy; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_3 : univ.filter (fun j : Fin 49 => 3 ∣ j.val + 1) = {2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47} := by decide +kernel
private lemma Sx_3 (q : Equiv.Perm (Fin 49)) : Sx q 3 = X (q 2) + X (q 5) + X (q 8) + X (q 11) + X (q 14) + X (q 17) + X (q 20) + X (q 23) + X (q 26) + X (q 29) + X (q 32) + X (q 35) + X (q 38) + X (q 41) + X (q 44) + X (q 47) := by
  unfold Sx; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_3 (q : Equiv.Perm (Fin 49)) : Sy q 3 = Y (q 2) + Y (q 5) + Y (q 8) + Y (q 11) + Y (q 14) + Y (q 17) + Y (q 20) + Y (q 23) + Y (q 26) + Y (q 29) + Y (q 32) + Y (q 35) + Y (q 38) + Y (q 41) + Y (q 44) + Y (q 47) := by
  unfold Sy; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_4 : univ.filter (fun j : Fin 49 => 4 ∣ j.val + 1) = {3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47} := by decide +kernel
private lemma Sx_4 (q : Equiv.Perm (Fin 49)) : Sx q 4 = X (q 3) + X (q 7) + X (q 11) + X (q 15) + X (q 19) + X (q 23) + X (q 27) + X (q 31) + X (q 35) + X (q 39) + X (q 43) + X (q 47) := by
  unfold Sx; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_4 (q : Equiv.Perm (Fin 49)) : Sy q 4 = Y (q 3) + Y (q 7) + Y (q 11) + Y (q 15) + Y (q 19) + Y (q 23) + Y (q 27) + Y (q 31) + Y (q 35) + Y (q 39) + Y (q 43) + Y (q 47) := by
  unfold Sy; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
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
private def U : Fin 49 → ℤ := f49 (f7 (-1064) 2008 0 7040 0 77440 0) (f7 18816 0 0 0 133952 0 0) (f7 90240 0 3072 135616 3544 137280 122304) (f7 85120 0 231552 0 11640 0 100480) (f7 (-1064) 163904 (-1064) 11231 69696 8704 81280) (f7 233856 (-1064) 10792 16152 157248 (-1064) 236160) (f7 (-1064) 130624 142272 12160 (-1064) 259200 5248)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 43920 23872 18176 23872 43912 0) (f7 0 23872 7336 4200 7336 23872 59520) (f7 51144 18048 4200 1064 4200 18176 51672) (f7 59656 23872 7336 4200 7336 23872 59520) (f7 0 43920 23872 18816 23872 43912 0) (f7 0 0 0 52792 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-4880) 0 0 0 0) (f7 0 0 (-8840) 0 0 0 0) (f7 0 0 0 (-8336) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-688) (-1336) 0 0 0) (f7 0 0 (-4624) 0 0 0 0) (f7 0 (-2640) (-9336) (-12544) (-8840) (-2776) 0) (f7 0 0 (-4624) 0 0 (-624) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 24696 25464 26744 28536 30840 0) (f7 0 22904 23672 24952 26744 29048 31864) (f7 21368 21624 22392 23672 25464 27768 30584) (f7 20600 20856 21624 22904 24696 27000 29816) (f7 0 20600 21368 22648 24440 26744 0) (f7 0 0 0 22904 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 16768 14848 14208 14848 16768 0) (f7 0 12288 10368 9728 10368 12288 15488) (f7 12288 9088 7168 6528 7168 9088 12288) (f7 10368 7168 5248 4608 5248 7168 10368) (f7 0 6528 4608 3968 4608 6528 0) (f7 0 0 0 4608 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 14208 9984 6528 3840 1920 768) (f7 18816 13824 9600 6144 3456 1536 384) (f7 19200 14208 9984 6528 3840 1920 768) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 0 0 9600 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 30074 21637 18165 22789 33652 0) (f7 0 22668 32632 4688 32632 22528 32632) (f7 33041 32122 5753 31101 6905 32122 32377) (f7 32632 31356 30591 4688 11872 31356 32632) (f7 0 31101 30336 18553 23817 30969 0) (f7 0 0 0 30336 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 18202 22546 6293 10917 18069 0) (f7 0 21525 6519 (-7184) 0 10656 20760) (f7 20633 20250 1016 (-12687) (-5503) 7713 19969) (f7 20760 19484 6519 (-7184) 0 19484 20760) (f7 0 19229 18464 6681 11945 19229 0) (f7 0 0 0 18464 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1144) (-1024) (-512) (-1024) (-5512) 0) (f7 0 (-1024) 0 (-1024) 0 (-1024) (-10752)) (f7 (-7560) (-384) (-2088) 0 512 (-512) (-1536)) (f7 0 (-1024) 0 0 (-40) (-1024) (-10752)) (f7 0 (-5520) (-1024) (-1152) (-1024) (-1136) 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1136 1024 0 1024 1144 0) (f7 0 1024 (-2600) (-6184) (-2600) 1024 (-1024)) (f7 1536 512 (-6184) (-9768) (-6184) 0 1024) (f7 (-1160) 1024 (-2600) 1024 (-2600) 1024 (-1024)) (f7 0 2048 1024 (-640) 1024 1144 0) (f7 0 0 0 1536 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1104) (-216) 936 (-216) (-1368) 0) (f7 0 (-216) 0 (-2304) 0 (-216) (-8664)) (f7 (-320) 832 (-2304) 5544 (-2304) 40 (-6256)) (f7 (-8800) (-216) 0 (-2304) 0 (-216) (-8664)) (f7 0 (-3944) (-216) 936 (-216) (-1368) 0) (f7 0 0 0 2088 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1368 216 (-936) 216 1368 0) (f7 0 216 (-4176) (-8016) (-4176) 216 1368) (f7 848 (-936) (-8016) (-11856) (-8016) (-1064) 320) (f7 1368 216 (-4176) (-8016) (-4176) 216 1368) (f7 0 1368 216 (-1704) 216 1104 0) (f7 0 0 0 216 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4480 5888 7280 5888 3704 0) (f7 0 5888 4568 8704 4568 5888 0) (f7 4752 6160 1752 (-1064) 9720 5632 1896) (f7 (-136) 5888 4568 5976 4568 5888 0) (f7 0 4480 5888 4992 5888 3704 0) (f7 0 0 0 9720 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3832 1408 0 1408 3832 0) (f7 0 1408 (-4520) (-8872) 3744 1408 3200) (f7 4088 0 (-1408) (-13224) (-8872) (-384) 3560) (f7 3832 1408 0 (-8872) (-4520) 1408 3832) (f7 0 3832 2424 (-1024) 1408 3832 0) (f7 0 0 0 2440 0 0 0)
private def a0 : Fin 7 → ℤ := f7 (-696) (-504) (-64) 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 15616 16056 16248 16248 16248 16248 16248
private def a2 : Fin 7 → ℤ := f7 11312 11752 11000 11752 11096 11752 11752
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-3464) 3588 3592 3588 3592 3460 3576
private def b1 : Fin 7 → ℤ := f7 (-4564) (-3592) (-4100) (-3760) (-3604) (-3608) (-3604)
private def b2 : Fin 7 → ℤ := f7 8 12 0 (-4) 0 (-4) 0
private def b3 : Fin 7 → ℤ := f7 16 4 0 4 0 4 (-8)
private def a4 : Fin 7 → ℤ := f7 96 88 0 (-8) (-96) (-104) (-192)
private def a5 : Fin 7 → ℤ := f7 96 88 0 (-8) (-96) (-104) (-192)
private def a6 : Fin 7 → ℤ := f7 128 96 0 (-32) (-64) (-160) (-192)
private def a7 : Fin 7 → ℤ := f7 (-32) 0 (-32) 0 (-96) (-128) (-160)
private def b4 : Fin 7 → ℤ := f7 1116 360 (-396) (-1152) (-892) 384 (-372)
private def b5 : Fin 7 → ℤ := f7 1040 1252 496 (-260) 0 1276 520
private def b6 : Fin 7 → ℤ := f7 (-992) (-868) (-496) (-620) (-496) (-868) (-992)
private def b7 : Fin 7 → ℤ := f7 496 124 0 124 0 124 496
private def a8 : Fin 7 → ℤ := f7 0 387 0 (-1177) 0 (-641) 0
private def a9 : Fin 7 → ℤ := f7 641 1028 641 0 641 0 641
private def a10 : Fin 7 → ℤ := f7 384 0 (-384) 0 (-384) 0 (-384)
private def a11 : Fin 7 → ℤ := f7 (-888) (-248) 0 (-128) 0 384 0
private def b8 : Fin 7 → ℤ := f7 512 (-140) 504 392 (-648) 0 648
private def b9 : Fin 7 → ℤ := f7 512 (-140) (-7167) 392 (-648) 0 648
private def b10 : Fin 7 → ℤ := f7 (-264) (-784) (-896) (-768) (-904) (-776) (-512)
private def b11 : Fin 7 → ℤ := f7 (-768) 128 376 504 376 128 (-2712)
private def a12 : Fin 7 → ℤ := f7 5248 5248 5248 5248 5248 5248 5248
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5496)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4504)
private def b13 : Fin 7 → ℤ := f7 (-17904) (-12296) 0 0 (-7416) 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 (-128) 0 0 0
private def a15 : Fin 7 → ℤ := f7 280 280 280 0 280 (-3440) 280
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 24552 24552 24552 24552 24552 24552 24552
private def b16 : Fin 7 → ℤ := f7 0 0 0 (-128) 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 (-3336) (-256) 0 256 512 1280 (-7672)
private def a19 : Fin 7 → ℤ := f7 (-4872) (-4616) (-1536) (-768) (-512) (-256) 0
private def a20 : Fin 7 → ℤ := f7 (-512) 1792 2048 2304 2560 1792 (-5624)
private def b18 : Fin 7 → ℤ := f7 6144 4864 3584 3840 3584 3328 1536
private def b19 : Fin 7 → ℤ := f7 256 0 (-1792) (-2048) (-2304) (-2560) (-8824)
private def b20 : Fin 7 → ℤ := f7 3072 2816 2048 1792 1536 1280 (-5016)
private def a21 : Fin 7 → ℤ := f7 4480 4216 4432 3712 4480 4216 4432
private def a22 : Fin 7 → ℤ := f7 (-768) 0 (-720) (-504) (-768) 0 (-1264)
private def a23 : Fin 7 → ℤ := f7 (-4512) (-672) (-1376) (-1048) (-1312) (-544) (-1264)
private def b21 : Fin 7 → ℤ := f7 128 0 (-376) (-632) (-888) (-120) (-248)
private def b22 : Fin 7 → ℤ := f7 504 248 (-128) (-384) (-512) 256 0
private def b23 : Fin 7 → ℤ := f7 632 376 0 (-256) (-1912) 384 128
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a15 (xIdx s) + b13 (yIdx s) + b15 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m12 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 46 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 44 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 20344 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 3968 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 63 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 50894 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 8312 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 28000 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 2 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -304 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 64 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 4 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5248 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a15, 0, fun _ => 0), (6, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 280 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, 4, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1280 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 3168 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 96 * s ^ 2), (2, b6, 2, fun _ => 0), (38, b7, 0, fun s => 31 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-6), fun _ => 0), (13, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun _ => 0), (6, b16, 2, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 24552 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 5120 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2691183 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 821368 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 46) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 44) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3512551 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 20344 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 3968 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 63 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 50894 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 8312 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 28000 := by
    convert chainVal_zero_le_dpList xq sx0 28000 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (2 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ -304 := by
    convert chainVal_zero_le_dpList xq sx1 (-304) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_46, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (64 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx2 4 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) - (0) ≤ 5248 := by
    convert chainVal_zero_le_dpList xq sx3 5248 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) - (0) ≤ 280 := by
    convert chainVal_zero_le_dpList xq sx4 280 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) - (64 * Sx q 5 ^ 2) ≤ 1280 := by
    convert chainVal_zero_le_dpList xq sx5 1280 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_46, Xf_47, Xf_13, Xf_44, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 3168 := by
    convert chainVal_zero_le_dpList xq sx6 3168 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (96 * Sy q 9 ^ 2 + 31 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) - (0) ≤ 24552 := by
    convert chainVal_zero_le_dpList yq sy4 24552 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) - (64 * Sy q 5 ^ 2) ≤ 5120 := by
    convert chainVal_zero_le_dpList yq sy5 5120 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_46, Yf_47, Yf_13, Yf_44, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_46, Xf_13, Xf_7, Yf_46, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) + (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a16 (xq 6) + b12 (yq 6) + b16 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a15 (xq 13) + b13 (yq 13) + b15 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + 0 + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a23 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 63 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 64 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 96 * Sy q 9 ^ 2 + 31 * Sy q 3 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3200 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-17584) (-14512) 0 0 0 77440 0) (f7 (-8174) 0 0 0 133952 0 0) (f7 81216 0 (-14240) 135616 (-11808) 137280 122304) (f7 85120 (-10016) 231552 0 (-5080) 0 100480) (f7 (-17584) 163904 (-17584) 3569 69696 (-6832) 81280) (f7 233856 (-17584) (-6704) 0 157248 (-17584) 236160) (f7 (-17584) 130624 142272 (-2096) (-17584) 259200 (-11210))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 59936 40160 34224 40432 60208 0) (f7 0 40160 23856 20720 23856 40432 76672) (f7 67808 34088 20720 17584 20720 34736 68792) (f7 75936 40160 23856 20720 23856 40432 76672) (f7 0 60448 40160 34800 40432 60592 0) (f7 0 0 0 0 77450 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-4160) 0 0 (-304) 0) (f7 0 0 (-8904) 0 0 0 0) (f7 (-248) 0 (-4160) 0 (-3888) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-512) (-1272) 0 (-128) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-8904) 0 0 0 0) (f7 (-248) 0 0 0 0 0 0) (f7 0 0 0 (-1336) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-5584) (-4816) (-3536) (-1744) 560 0) (f7 0 (-7376) (-6608) (-5328) (-3536) (-1232) 1584) (f7 (-8912) (-8656) (-7888) (-6608) (-4816) (-2512) 304) (f7 (-9680) (-9424) (-8656) (-7376) (-5584) (-3280) (-464)) (f7 0 (-9680) (-8912) (-7632) (-5840) (-3536) 0) (f7 0 0 0 0 (-5584) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 784 (-1136) (-1776) (-1136) 784 0) (f7 0 (-3696) (-5616) (-6256) (-5616) (-3696) (-496)) (f7 (-3696) (-6896) (-8816) (-9456) (-8816) (-6896) (-3696)) (f7 (-5616) (-8816) (-10736) (-11376) (-10736) (-8816) (-5616)) (f7 0 (-9456) (-11376) (-12016) (-11376) (-9456) 0) (f7 0 0 0 0 (-10736) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 14208 9984 6528 3840 1920 768) (f7 18816 13824 9600 6144 3456 1536 384) (f7 19200 14208 9984 6528 3840 1920 768) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 0 0 0 6912 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 12616 4163 430 14159 10788 0) (f7 0 17559 (-6984) (-13517) (-7762) 3113 12884) (f7 15603 2204 (-12657) 13734 12459 0 12459) (f7 16284 14159 (-6984) (-13517) 12884 12459 12884) (f7 0 13734 12459 1484 12459 12034 0) (f7 0 0 0 0 12884 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 15618 16845 2662 13445 13020 0) (f7 0 4997 (-262) 13445 12170 11745 12170) (f7 16845 14720 13445 (-19904) (-14149) 11320 11745) (f7 15570 13445 12170 (-14231) 12170 2399 12170) (f7 0 13020 11745 0 11745 11320 0) (f7 0 0 0 0 12170 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-4224) 0 752 (-272) (-4496) 0) (f7 0 0 1024 1776 752 (-272) 240) (f7 1480 888 (-1296) 4336 1264 240 (-7896)) (f7 (-9856) 0 752 (-1296) 752 (-272) (-10592)) (f7 0 (-4736) 0 240 (-272) (-4880) 0) (f7 0 0 0 0 (-11370) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1296 272 (-240) 0 384 0) (f7 0 272 (-3584) (-7168) (-3584) 0 (-2640)) (f7 784 (-240) (-7168) (-10752) (-7168) (-888) (-1480)) (f7 (-240) 272 (-3584) (-7168) (-3584) 0 (-456)) (f7 0 1296 272 (-752) 0 0 0) (f7 0 0 0 0 1024 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-4608) (-1152) (-272) (-1424) (-4880) 0) (f7 0 (-1152) 0 (-3472) (-272) (-1424) (-2576)) (f7 (-7040) 0 (-3472) (-5776) (-3472) (-1168) (-8024)) (f7 (-9728) (-1152) 0 (-3472) (-1168) (-1424) (-10464)) (f7 0 (-5120) (-1152) (-384) (-1424) (-5264) 0) (f7 0 0 0 0 (-11242) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2576 1424 384 1152 2304 0) (f7 0 1424 (-3200) (-7040) (-3200) 1152 (-208)) (f7 1680 1168 (-7040) 2304 1152 0 1152) (f7 2576 1424 272 (-7040) (-3200) 1152 2304) (f7 0 2576 1424 (-192) 1152 2304 0) (f7 0 0 0 0 (-986) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1408) 0 (-400) (-144) (-2576) 0) (f7 0 (-384) (-1936) 1008 (-1936) (-656) (-7136)) (f7 (-696) 712 2120 (-7568) (-4752) (-912) (-5208)) (f7 (-304) (-384) (-1936) (-4752) (-1936) (-656) (-7136)) (f7 0 (-2816) (-384) 1024 (-656) (-2960) 0) (f7 0 0 0 0 (-7914) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2064 384 (-2176) 384 1792 0) (f7 0 656 (-6784) (-11136) (-6784) (-896) 304) (f7 2320 912 (-11136) (-15488) (-11136) (-712) 696) (f7 2064 656 (-6784) (-11136) (-712) (-896) 1792) (f7 0 1552 (-624) 400 (-896) 1408 0) (f7 0 0 0 0 (-474) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-11666)
private def a1 : Fin 7 → ℤ := f7 0 0 (-1036) 0 (-580) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-1036) 0 (-580) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-12976) (-12976) (-12976) (-12976) (-12976) (-13592) (-21704)
private def b1 : Fin 7 → ℤ := f7 (-4956) (-4956) (-4956) (-6228) (-5180) (-4956) (-4956)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 512 780 456 196 0 268 (-56)
private def a5 : Fin 7 → ℤ := f7 (-3900) (-3632) (-3956) (-4216) (-4412) (-4144) (-4468)
private def a6 : Fin 7 → ℤ := f7 456 128 0 (-328) (-456) (-784) (-912)
private def a7 : Fin 7 → ℤ := f7 704 832 584 456 128 0 (-328)
private def b4 : Fin 7 → ℤ := f7 888 1072 48 (-360) 0 928 (-96)
private def b5 : Fin 7 → ℤ := f7 344 528 (-496) (-904) (-544) 384 (-640)
private def b6 : Fin 7 → ℤ := f7 (-40) (-48) (-56) (-48) (-56) (-80) (-104)
private def b7 : Fin 7 → ℤ := f7 64 40 16 8 0 8 0
private def a8 : Fin 7 → ℤ := f7 0 389 0 (-471) 0 (-1241) 0
private def a9 : Fin 7 → ℤ := f7 0 (-2557) 0 (-471) 0 (-471) 0
private def a10 : Fin 7 → ℤ := f7 6483 6867 6483 6867 6483 6355 6483
private def a11 : Fin 7 → ℤ := f7 (-7420) (-6524) (-6396) (-6524) (-6396) (-6012) (-5372)
private def b8 : Fin 7 → ℤ := f7 580 1299 1688 2077 2466 2855 3244
private def b9 : Fin 7 → ℤ := f7 (-2275) (-2326) (-8603) (-778) (-389) 0 389
private def b10 : Fin 7 → ℤ := f7 3195 3323 3451 3753 3881 4183 2459
private def b11 : Fin 7 → ℤ := f7 (-4388) (-2724) (-2596) (-2868) (-804) 266 (-6396)
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-6922)
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-10758) (-10792) (-10894) (-10928) (-11312) (-11064) (-11030)
private def b13 : Fin 7 → ℤ := f7 374 340 238 204 102 68 102
private def b14 : Fin 7 → ℤ := f7 (-4430) 170 68 34 (-68) (-102) (-136)
private def a15 : Fin 7 → ℤ := f7 248 (-2582) 248 0 248 (-2966) 248
private def a16 : Fin 7 → ℤ := f7 (-248) 0 (-248) 0 (-248) 0 (-248)
private def a17 : Fin 7 → ℤ := f7 (-992) 248 0 248 0 248 0
private def b15 : Fin 7 → ℤ := f7 7330 7330 7330 (-5478) 7330 7330 7330
private def b16 : Fin 7 → ℤ := f7 (-4634) 0 0 0 0 0 (-5346)
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 (-13488) (-13232) (-12976) (-12720) (-12464) (-13232) (-11952)
private def a19 : Fin 7 → ℤ := f7 (-1024) (-768) (-512) (-256) 0 256 512
private def a20 : Fin 7 → ℤ := f7 (-2304) 0 256 512 768 0 1280
private def b18 : Fin 7 → ℤ := f7 (-6128) 1792 1024 768 0 (-256) (-1024)
private def b19 : Fin 7 → ℤ := f7 13744 12976 12720 11952 11184 10416 3792
private def b20 : Fin 7 → ℤ := f7 (-19360) (-12840) (-12208) (-12464) (-13232) (-13488) (-15280)
private def a21 : Fin 7 → ℤ := f7 (-13232) (-12464) (-12784) (-13552) (-12784) (-13040) (-13296)
private def a22 : Fin 7 → ℤ := f7 (-512) 256 (-512) (-832) (-64) (-128) (-384)
private def a23 : Fin 7 → ℤ := f7 (-1216) (-448) (-448) (-704) (-768) 0 (-768)
private def b21 : Fin 7 → ℤ := f7 (-5296) 1224 456 0 (-192) 576 528
private def b22 : Fin 7 → ℤ := f7 888 696 (-72) (-528) (-344) 424 0
private def b23 : Fin 7 → ℤ := f7 (-232) (-456) (-1224) (-1648) (-1464) (-696) (-1152)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a15 (xIdx s) + b13 (yIdx s) + b15 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m12 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 45 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 44 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -9936 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -12016 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 106 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 24217 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 33 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -4404 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 21 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 12 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a15, 0, fun _ => 0), (6, a16, 0, fun _ => 0), (48, a17, 0, fun s => 62 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 248 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, 4, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -12976 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -13296 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -17932 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 96 * s ^ 2), (2, b6, 0, fun _ => 0), (38, b7, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 21 * s ^ 2), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2867 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-6), fun _ => 0), (13, b13, 0, fun _ => 0), (48, b14, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -10784 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun _ => 0), (6, b16, 2, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 7330 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-2), fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2369009 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1340618 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 45) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 44) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3709627 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -9936 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -12016 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 106 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 24217 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (33 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ -4404 := by
    convert chainVal_zero_le_dpList xq sx1 (-4404) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_45, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (21 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx2 12 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) - (62 * Sx q 7 ^ 2) ≤ 248 := by
    convert chainVal_zero_le_dpList xq sx4 248 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_44, Xf_42]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) - (64 * Sx q 5 ^ 2) ≤ -12976 := by
    convert chainVal_zero_le_dpList xq sx5 (-12976) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_45, Xf_47, Xf_13, Xf_44, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -13296 := by
    convert chainVal_zero_le_dpList xq sx6 (-13296) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ -17932 := by
    convert chainVal_zero_le_dpList yq sy0 (-17932) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (96 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_45, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (21 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 2867 := by
    convert chainVal_zero_le_dpList yq sy2 2867 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) - (8 * Sy q 7 ^ 2) ≤ -10784 := by
    convert chainVal_zero_le_dpList yq sy3 (-10784) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_44, Yf_42]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) - (0) ≤ 7330 := by
    convert chainVal_zero_le_dpList yq sy4 7330 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) - (64 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_45, Yf_47, Yf_13, Yf_44, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 32 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_45, Xf_13, Xf_7, Yf_45, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) + (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a16 (xq 6) + b12 (yq 6) + b16 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a15 (xq 13) + b13 (yq 13) + b15 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + 0 + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a23 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 106 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 33 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 21 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 62 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 96 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2 + 21 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 8 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 2688 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-416) (-224) 0 317 (-161) 4840 0) (f7 560 1 0 0 8372 0 0) (f7 1 1 (-133) 8476 (-96) 8580 7644) (f7 5320 32 14472 0 398 1 6280) (f7 (-416) 10244 (-416) 1524 4356 214 5080) (f7 14616 (-416) 360 1015 9828 (-416) 14760) (f7 (-416) 8164 8892 640 (-416) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3104 1820 1488 1820 3104 0) (f7 0 1820 808 612 808 1820 4072) (f7 3577 1456 612 416 612 1456 3564) (f7 4085 1820 808 612 808 1820 4072) (f7 0 3104 1820 1488 1820 3130 0) (f7 0 0 0 3566 4097 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 715 652 429 567 578 0) (f7 0 652 269 0 245 557 578) (f7 652 588 (-3) (-273) 567 546 567) (f7 631 567 274 567 588 567 588) (f7 0 588 567 556 578 556 0) (f7 0 0 0 578 599 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6 63 (-149) (-21) 0 0) (f7 0 74 (-333) (-21) (-42) (-21) 0) (f7 74 10 (-606) 0 (-21) 0 (-11)) (f7 53 (-11) (-32) (-11) 0 (-11) 10) (f7 0 10 (-11) 10 (-11) 10 0) (f7 0 0 0 (-1) 10 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1055 1103 1183 1295 1439 0) (f7 0 943 991 1071 1183 1327 1503) (f7 847 863 911 991 1103 1247 1423) (f7 799 815 863 943 1055 1199 1375) (f7 0 799 847 927 1039 1183 0) (f7 0 0 0 943 1055 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 736 616 576 616 736 0) (f7 0 456 336 296 336 456 656) (f7 456 256 136 96 136 256 456) (f7 336 136 16 (-24) 16 136 336) (f7 0 96 (-24) (-64) (-24) 96 0) (f7 0 0 0 (-24) 16 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 960 696 480 312 192 0) (f7 0 888 624 408 240 120 48) (f7 1176 864 600 384 216 96 24) (f7 1200 888 624 408 240 120 48) (f7 0 960 696 480 312 192 0) (f7 0 0 0 600 432 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1203 264 819 723 691 0) (f7 0 38 (-699) 723 (-724) 0 627) (f7 979 (-154) (-1059) (-1460) 595 (-192) 595) (f7 691 38 (-699) 595 (-724) 595 627) (f7 0 691 227 563 595 627 0) (f7 0 0 0 595 627 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 69 529 (-652) 273 241 0) (f7 0 (-412) 369 273 177 (-454) 177) (f7 385 369 (-968) (-1901) 145 (-646) 145) (f7 433 (-412) 177 145 113 145 177) (f7 0 68 145 (-653) 145 0 0) (f7 0 0 0 145 177 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-130) (-66) (-2) (-66) (-378) 0) (f7 0 (-66) (-2) 62 (-2) (-66) (-698)) (f7 (-2) (-10) (-155) 126 38 (-26) (-514)) (f7 (-711) (-66) (-2) (-155) (-2) (-66) (-26)) (f7 0 (-378) (-66) (-2) (-66) (-405) 0) (f7 0 0 0 62 (-2) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 130 66 2 66 130 0) (f7 0 66 2 (-406) (-182) 66 (-86)) (f7 90 26 (-406) (-630) (-406) 10 2) (f7 130 66 2 (-406) 2 66 (-86)) (f7 0 130 66 2 66 130 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-22) (-24) 48 (-24) (-288) 0) (f7 0 (-24) 48 (-24) (-32) (-24) (-576)) (f7 (-24) 48 (-176) 48 120 0 (-408)) (f7 48 (-24) (-32) (-176) 48 (-24) 0) (f7 0 (-288) (-24) (-32) (-24) (-314) 0) (f7 0 0 0 120 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 0 (-72) 0 72 0) (f7 0 0 (-296) 0 8 0 (-72)) (f7 48 (-72) (-144) (-776) (-536) (-72) 0) (f7 72 0 (-296) 0 (-296) 0 72) (f7 0 72 0 (-104) 0 (-2) 0) (f7 0 0 0 0 72 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-54) 34 0 8 (-80) 0) (f7 0 34 0 (-88) (-80) 8 (-35)) (f7 (-88) 0 (-272) 0 (-272) 0 (-248)) (f7 (-80) 8 (-96) 8 (-96) 8 0) (f7 0 (-160) 8 96 8 (-80) 0) (f7 0 0 0 184 (-409) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-88) (-176) (-88) 0 0) (f7 0 (-88) 0 (-784) (-512) (-88) 0) (f7 8 (-224) 8 0 8 (-80) 8) (f7 (-45) (-88) 0 8 (-512) (-114) (-32)) (f7 0 0 (-88) (-256) (-114) (-26) 0) (f7 0 0 0 8 (-26) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 (-25) 0 (-27) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-664) (-163) (-163) (-163) (-163) (-163) (-163)
private def b1 : Fin 7 → ℤ := f7 (-133) (-133) (-157) (-133) (-133) (-133) (-133)
private def b2 : Fin 7 → ℤ := f7 (-302) (-302) (-587) (-302) (-302) (-302) (-302)
private def b3 : Fin 7 → ℤ := f7 435 435 435 435 417 435 435
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 2 0 (-2) (-2) (-4) (-5) (-6)
private def a6 : Fin 7 → ℤ := f7 6 5 (-22) 2 (-27) 0 (-2)
private def a7 : Fin 7 → ℤ := f7 8 6 5 3 3 1 0
private def a8 : Fin 7 → ℤ := f7 9 8 7 5 4 3 (-2)
private def a9 : Fin 7 → ℤ := f7 (-1) 0 (-1) (-2) (-4) (-5) (-6)
private def b5 : Fin 7 → ℤ := f7 (-11) (-3) (-6) (-9) (-6) 3 0
private def b6 : Fin 7 → ℤ := f7 (-92) 3 0 (-3) 0 9 6
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 (-259) (-235) 0 (-24) 0 (-197) 1
private def a11 : Fin 7 → ℤ := f7 (-235) (-1) 24 0 24 0 25
private def a12 : Fin 7 → ℤ := f7 (-357) 22 (-1) 23 (-1) 23 0
private def a13 : Fin 7 → ℤ := f7 (-88) (-48) (-24) (-32) (-24) 0 (-282)
private def b10 : Fin 7 → ℤ := f7 1025 1042 1050 1068 1076 1080 1101
private def b11 : Fin 7 → ℤ := f7 (-265) (-55) (-588) (-39) (-21) (-13) 4
private def b12 : Fin 7 → ℤ := f7 197 205 213 230 238 256 264
private def b13 : Fin 7 → ℤ := f7 (-370) (-173) (-149) (-109) (-53) (-45) (-69)
private def b14 : Fin 7 → ℤ := f7 0 0 0 (-32) 0 0 0
private def b15 : Fin 7 → ℤ := f7 240 240 240 240 240 0 240
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-288)
private def b17 : Fin 7 → ℤ := f7 960 960 960 960 960 960 960
private def b18 : Fin 7 → ℤ := f7 (-301) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 3015 1636 2263 1982 1766 1614 1140
private def a15 : Fin 7 → ℤ := f7 16 23 31 39 47 23 (-354)
private def a16 : Fin 7 → ℤ := f7 42 50 58 65 73 81 89
private def a17 : Fin 7 → ℤ := f7 (-296) (-120) (-128) (-104) (-97) (-89) (-498)
private def b20 : Fin 7 → ℤ := f7 244 93 (-30) (-548) (-315) 66 199
private def b21 : Fin 7 → ℤ := f7 62 27 19 10 19 27 0
private def b22 : Fin 7 → ℤ := f7 43 16 0 (-98) (-241) (-3) (-520)
private def b23 : Fin 7 → ℤ := f7 (-53) 27 0 (-8) 0 8 (-104)
private def a18 : Fin 7 → ℤ := f7 (-38) (-14) (-24) 0 (-5) (-14) (-392)
private def a19 : Fin 7 → ℤ := f7 (-48) (-24) (-34) (-38) (-48) (-24) 0
private def a20 : Fin 7 → ℤ := f7 (-512) (-368) (-395) (-354) (-392) (-368) (-344)
private def b24 : Fin 7 → ℤ := f7 (-104) (-96) (-104) (-114) (-104) (-96) (-106)
private def b25 : Fin 7 → ℤ := f7 1 10 1 (-8) 0 10 0
private def b26 : Fin 7 → ℤ := f7 (-11) (-1) (-49) (-19) (-11) (-6) (-11)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a15 (xIdx s) + b21 (yIdx s)
  | 6 => b14 (yIdx s) + b18 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a16 (xIdx s) + b22 (yIdx s)
  | 10 => m3 s
  | 12 => a18 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + b15 (yIdx s) + b17 (yIdx s)
  | 14 => a2 (xIdx s) + a8 (xIdx s) + a14 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b20 (yIdx s)
  | 15 => m5 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a17 (xIdx s) + b23 (yIdx s)
  | 25 => a19 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m6 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m8 s
  | 37 => m10 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a20 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b26 (yIdx s)
  | 45 => m12 s
  | 48 => b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 44 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 14 && s.val == 45)) && (!(i.val == 14 && s.val == 46))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 5 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 565 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 4 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 783 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 6 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 740 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -24 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -80 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-16), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun _ => 0), (2, a7, (-12), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 25 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun _ => 0), (7, a12, 0, fun s => 4 * s ^ 2), (3, a13, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a14, (-8), fun s => 8 * s ^ 2), (4, a15, 6, fun _ => 0), (9, a16, 0, fun _ => 0), (24, a17, 0, fun s => 4 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1479 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 12 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -392 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -163 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun _ => 0), (2, b7, 0, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 12 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun _ => 0), (7, b12, 2, fun s => 4 * s ^ 2), (3, b13, 8, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1080 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, (-6), fun _ => 0), (13, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 240 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-8), fun _ => 0), (6, b18, 2, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 960 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b20, 0, fun s => 8 * s ^ 2), (4, b21, (-2), fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun s => 4 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 12 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -105 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 157662 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 66019 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 44) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_14_45 : q 14 ≠ 45) (hne_14_46 : q 14 ≠ 46) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 14 && (q i).val == 45)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 45) = false := beq_false_of_ne (fun e => hne_14_45 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 14 && (q i).val == 46)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 46) = false := beq_false_of_ne (fun e => hne_14_46 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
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
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 223681 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 565 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 783 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -64 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 740 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -24 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -80 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (0) ≤ 25 := by
    convert chainVal_zero_le_dpList xq sx1 25 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_5 : (a14 (xq 14) + a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 1479 := by
    convert chainVal_zero_le_dpList xq sx5 1479 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_44, Xf_1, Xf_7]; ring
  have hcx_6 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -392 := by
    convert chainVal_zero_le_dpList xq sx6 (-392) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ -163 := by
    convert chainVal_zero_le_dpList yq sy0 (-163) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (0) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy1 12 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 1080 := by
    convert chainVal_zero_le_dpList yq sy2 1080 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) - (0) ≤ 240 := by
    convert chainVal_zero_le_dpList yq sy3 240 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) - (0) ≤ 960 := by
    convert chainVal_zero_le_dpList yq sy4 960 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_44, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -105 := by
    convert chainVal_zero_le_dpList yq sy6 (-105) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 14) + a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) + (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a15 (xq 4) + b21 (yq 4)) + 0 + (b14 (yq 6) + b18 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a16 (xq 9) + b22 (yq 9)) + (m3 (q 10)) + 0 + (a18 (xq 12) + b24 (yq 12)) + (m4 (q 13) + b15 (yq 13) + b17 (yq 13)) + (a2 (xq 14) + a8 (xq 14) + a14 (xq 14) + b2 (yq 14) + b8 (yq 14) + b20 (yq 14)) + (m5 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a17 (xq 24) + b23 (yq 24)) + (a19 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m8 (q 33)) + 0 + 0 + 0 + (m10 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a20 (xq 38) + b4 (yq 38) + b9 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 136 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 5760 6528 0 9280 7792 19360 0) (f7 9184 1 0 0 33488 0 0) (f7 0 0 6592 33904 7040 34320 30576) (f7 21280 7792 57888 6304 0 9142 25120) (f7 5760 40976 5760 0 17424 8512 18288) (f7 58464 5760 8704 0 39312 5760 59040) (f7 5760 32656 35568 9552 5760 64800 7264)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4896 (-176) (-1728) (-176) 4864 0) (f7 0 (-144) (-4192) (-4976) (-4192) (-80) 8608) (f7 0 (-1600) (-4976) (-5760) (-4976) (-1440) 6704) (f7 8800 (-144) (-4192) (-4976) (-4192) (-80) 8672) (f7 0 4992 (-48) (-1408) 0 4896 0) (f7 0 0 8832 6832 9120 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 389 149 69 0 (-80) 0) (f7 0 149 (-91) (-2507) (-1152) (-160) (-91)) (f7 0 (-80) (-171) (-3547) (-171) (-91) (-11)) (f7 80 (-160) (-1232) (-171) (-91) (-11) 69) (f7 0 (-80) (-160) (-80) 0 80 0) (f7 0 0 (-80) (-11) 69 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 469 229 0 (-80) 0 0) (f7 0 229 (-1280) (-2427) (-1429) (-80) (-11)) (f7 0 (-576) (-91) (-171) (-91) (-11) 69) (f7 160 (-176) (-1248) (-2395) (-11) 69 149) (f7 0 0 (-80) (-651) 80 160 0) (f7 0 0 0 69 (-11) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 11536 11728 12048 12496 13072 0) (f7 0 11088 11280 11600 12048 12624 13328) (f7 0 10768 10960 11280 11728 12304 13008) (f7 10512 10576 10768 11088 11536 12112 12816) (f7 0 10512 10704 11024 11472 12048 0) (f7 0 0 10768 11088 11536 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 10304 9824 9664 9824 10304 0) (f7 0 9184 8704 8544 8704 9184 9984) (f7 0 8384 7904 7744 7904 8384 9184) (f7 8704 7904 7424 7264 7424 7904 8704) (f7 0 7744 7264 7104 7264 7744 0) (f7 0 0 7424 7264 7424 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3840 2784 1920 1248 768 0) (f7 0 3552 2496 1632 960 480 192) (f7 0 3456 2400 1536 864 384 96) (f7 4800 3552 2496 1632 960 480 192) (f7 0 3840 2784 1920 1248 768 0) (f7 0 0 3264 2400 1728 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 23781 23781 23781 23781 23781 0) (f7 0 23781 23781 23781 23781 23781 23781) (f7 0 23781 23781 23781 23781 23781 23781) (f7 23781 23781 23781 23781 23781 23781 23781) (f7 0 23781 23781 23781 23781 23781 0) (f7 0 0 23781 23781 23781 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6848 6308 5984 5660 5552 0) (f7 0 2532 (-352) 5444 (-64) 5228 5336) (f7 0 1784 (-1772) (-3096) (-1484) 5120 5228) (f7 5984 5444 (-288) 5012 0 2876 5336) (f7 0 4456 5012 4904 5012 5120 0) (f7 0 0 5120 5012 5120 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 272 1620 1080 756 648 0) (f7 0 (-2372) 1080 (-6580) (-4968) 324 432) (f7 0 (-3120) (-6676) 432 324 216 324) (f7 1080 (-2308) (-5192) (-6516) (-4904) 324 432) (f7 0 432 (-2340) 0 108 432 0) (f7 0 0 216 108 216 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-192) 64 320 64 (-192) 0) (f7 0 32 288 576 224 (-32) 0) (f7 0 288 0 704 0 32 0) (f7 (-2432) 32 192 256 192 (-32) (-2304)) (f7 0 (-64) (-64) 0 (-64) (-32) 0) (f7 0 0 192 0 192 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 32 64 0 64 64 0) (f7 0 32 (-192) (-448) (-960) (-32) (-320)) (f7 0 (-32) (-1856) (-320) (-1856) (-288) (-32)) (f7 0 32 (-960) (-1856) (-960) (-32) 224) (f7 0 192 (-64) (-384) (-64) 192 0) (f7 0 0 192 (-64) 192 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1056) (-64) 128 (-64) (-352) 0) (f7 0 (-96) 192 96 128 (-160) (-2048)) (f7 0 0 (-704) 448 (-704) (-160) (-160)) (f7 (-2240) (-96) 96 96 (-128) (-160) (-2112)) (f7 0 (-1152) (-192) (-192) (-240) (-1056) 0) (f7 0 0 96 96 (-2560) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 448 192 192 192 384 0) (f7 0 160 128 (-160) (-96) 96 384) (f7 0 160 (-1984) 192 (-160) 0 288) (f7 448 160 (-128) (-1984) (-192) 96 64) (f7 0 352 64 (-320) 64 352 0) (f7 0 0 352 160 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-784) (-176) (-112) (-176) (-528) 0) (f7 0 (-208) 144 528 176 (-176) (-368)) (f7 0 (-240) 0 0 0 176 (-16)) (f7 (-1712) (-208) 0 (-352) 0 (-272) 80) (f7 0 (-560) (-208) 0 (-352) (-624) 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 624 352 0 208 560 0) (f7 0 (-48) (-1616) 352 0 (-112) 560) (f7 0 (-176) (-2704) (-3792) (-2704) 240 592) (f7 368 176 (-1616) (-2704) (-1616) 208 560) (f7 0 528 176 (-656) 176 528 0) (f7 0 0 528 464 48 0 0)
private def a0 : Fin 7 → ℤ := f7 64 64 0 64 64 64 (-1728)
private def a1 : Fin 7 → ℤ := f7 8864 8864 8768 8864 8768 8864 8864
private def a2 : Fin 7 → ℤ := f7 (-8928) (-8928) (-8928) (-8928) (-8928) (-8928) (-8928)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 6688 6688 6688 6688 6688 6517 4885
private def b1 : Fin 7 → ℤ := f7 357 357 197 357 0 357 357
private def b2 : Fin 7 → ℤ := f7 (-357) (-357) (-357) (-357) (-357) (-357) (-357)
private def b3 : Fin 7 → ℤ := f7 0 0 (-160) 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 288 208 128 80 0 16 (-64)
private def a6 : Fin 7 → ℤ := f7 288 208 32 80 0 16 (-64)
private def a7 : Fin 7 → ℤ := f7 256 224 128 96 64 (-32) (-64)
private def a8 : Fin 7 → ℤ := f7 (-960) 160 128 96 64 32 0
private def a9 : Fin 7 → ℤ := f7 96 128 160 128 32 0 (-32)
private def b5 : Fin 7 → ℤ := f7 64 59 11 5 0 (-5) (-11)
private def b6 : Fin 7 → ℤ := f7 64 59 11 5 0 (-5) (-11)
private def b7 : Fin 7 → ℤ := f7 (-2656) (-64) (-32) (-64) (-32) (-53) (-85)
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 32 0 (-32)
private def b9 : Fin 7 → ℤ := f7 21 (-11) (-32) 0 (-32) 0 0
private def a10 : Fin 7 → ℤ := f7 (-12) (-48) 116 0 52 16 180
private def a11 : Fin 7 → ℤ := f7 14040 13444 14168 14052 14104 14068 14232
private def a12 : Fin 7 → ℤ := f7 0 64 (-32) 0 (-96) (-32) 192
private def a13 : Fin 7 → ℤ := f7 (-32) 0 0 (-32) 0 96 256
private def b10 : Fin 7 → ℤ := f7 8708 9096 9068 8856 8780 8752 9140
private def b11 : Fin 7 → ℤ := f7 (-784) (-52) (-80) (-292) (-368) (-396) (-8)
private def b12 : Fin 7 → ℤ := f7 1472 1344 1184 1216 1248 1472 1600
private def b13 : Fin 7 → ℤ := f7 (-1728) (-1376) (-1344) (-1344) (-1344) (-1440) (-1984)
private def b14 : Fin 7 → ℤ := f7 17472 19648 19648 19648 19648 19648 19648
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 384 (-96) 128 0 64 (-128) (-320)
private def a15 : Fin 7 → ℤ := f7 416 352 160 96 64 32 (-160)
private def a16 : Fin 7 → ℤ := f7 480 288 96 32 0 (-32) (-224)
private def b17 : Fin 7 → ℤ := f7 13024 12736 12448 12352 12256 11488 12352
private def b18 : Fin 7 → ℤ := f7 (-11776) (-12064) (-12352) (-12448) (-12400) (-12352) (-12448)
private def b19 : Fin 7 → ℤ := f7 480 192 96 0 48 96 (-192)
private def a17 : Fin 7 → ℤ := f7 5120 3456 2048 896 0 (-640) (-1024)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 (-64) (-896)
private def b20 : Fin 7 → ℤ := f7 1584 800 224 0 (-64) 176 672
private def b21 : Fin 7 → ℤ := f7 (-192) (-336) (-480) (-624) (-816) (-912) (-1104)
private def b22 : Fin 7 → ℤ := f7 688 496 400 80 (-656) (-128) (-224)
private def b23 : Fin 7 → ℤ := f7 624 816 1008 864 672 576 (-768)
private def a21 : Fin 7 → ℤ := f7 32 96 (-96) (-64) 0 64 (-64)
private def a22 : Fin 7 → ℤ := f7 9152 9216 9024 9056 9120 9184 9056
private def a23 : Fin 7 → ℤ := f7 9632 9824 9792 9664 9675 9792 9824
private def b24 : Fin 7 → ℤ := f7 4800 7104 7008 7072 7136 7136 7200
private def b25 : Fin 7 → ℤ := f7 (-224) (-160) (-320) (-192) (-139) (-128) (-64)
private def b26 : Fin 7 → ℤ := f7 192 203 160 224 (-160) 288 352
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a18 (xIdx s) + b21 (yIdx s)
  | 6 => a15 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b22 (yIdx s)
  | 10 => m3 s
  | 12 => a21 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a14 (xIdx s) + b15 (yIdx s) + b17 (yIdx s)
  | 14 => m5 s + a2 (xIdx s) + a8 (xIdx s) + a17 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b20 (yIdx s)
  | 15 => m6 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a20 (xIdx s) + b23 (yIdx s)
  | 25 => a22 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m7 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m9 s
  | 37 => m11 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a23 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b26 (yIdx s)
  | 45 => m13 s
  | 48 => a16 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 21 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 20 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -91 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 10448 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 7104 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 0 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 23781 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 27 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5336 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-16), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 4 * s ^ 2), (2, a7, (-12), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 160 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 5 * s ^ 2), (7, a12, 0, fun s => 16 * s ^ 2), (3, a13, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 14232 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a14, 0, fun _ => 0), (6, a15, (-6), fun _ => 0), (48, a16, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 128 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, (-8), fun s => 32 * s ^ 2), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1152 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 18944 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 6688 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 4 * s ^ 2), (2, b7, 0, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 5 * s ^ 2), (7, b12, 2, fun s => 16 * s ^ 2), (3, b13, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 8752 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, (-10), fun _ => 0), (13, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 19648 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-8), fun _ => 0), (6, b18, (-2), fun _ => 0), (48, b19, 0, fun s => 24 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b20, 0, fun s => 32 * s ^ 2), (4, b21, (-6), fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 96 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 7200 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 766471 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 27760 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 21) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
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
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 794231 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -91 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 10448 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 7104 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 23781 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 5336 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (4 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 160 := by
    convert chainVal_zero_le_dpList xq sx1 160 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 14232 := by
    convert chainVal_zero_le_dpList xq sx2 14232 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_4 : (a14 (xq 13) + a15 (xq 6) + a16 (xq 48)) - (16 * Sx q 7 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList xq sx4 128 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_21, Xf_42]; ring
  have hcx_5 : (a17 (xq 14) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ -1152 := by
    convert chainVal_zero_le_dpList xq sx5 (-1152) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_21, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 18944 := by
    convert chainVal_zero_le_dpList xq sx6 18944 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ 6688 := by
    convert chainVal_zero_le_dpList yq sy0 6688 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (4 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 8752 := by
    convert chainVal_zero_le_dpList yq sy2 8752 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) - (0) ≤ 19648 := by
    convert chainVal_zero_le_dpList yq sy3 19648 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_21, Yf_42]; ring
  have hcy_5 : (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList yq sy5 96 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_21, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 7200 := by
    convert chainVal_zero_le_dpList yq sy6 7200 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 13) + a15 (xq 6) + a16 (xq 48)) + (a17 (xq 14) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) + (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a18 (xq 4) + b21 (yq 4)) + 0 + (a15 (xq 6) + b14 (yq 6) + b18 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b22 (yq 9)) + (m3 (q 10)) + 0 + (a21 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a14 (xq 13) + b15 (yq 13) + b17 (yq 13)) + (m5 (q 14) + a2 (xq 14) + a8 (xq 14) + a17 (xq 14) + b2 (yq 14) + b8 (yq 14) + b20 (yq 14)) + (m6 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a20 (xq 24) + b23 (yq 24)) + (a22 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m9 (q 33)) + 0 + 0 + 0 + (m11 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a23 (xq 38) + b4 (yq 38) + b9 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a16 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 16 * Sx q 7 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 4 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 544 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-34467) (-22179) 0 0 1 309760 0) (f7 44361 1 0 0 535808 0 340480) (f7 360960 0 (-19340) 542464 (-21154) 549120 489216) (f7 340480 40730 926208 3271 19737 21349 401920) (f7 (-34467) 655616 (-34467) 91125 278784 8986 1) (f7 935424 (-34467) 21040 32403 628992 (-34467) 944640) (f7 (-34467) 522496 569088 (-17058) (-34467) 1036800 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 206356 123299 100409 122960 203879 0) (f7 0 125347 59555 47011 59555 122704 0) (f7 234772 101027 47011 34467 47011 100726 234471) (f7 269625 125731 59555 47011 59555 123088 267276) (f7 0 208833 125475 104912 125136 206055 0) (f7 0 0 269731 239267 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6502 2622 (-8418) 2622 1329 0) (f7 0 2622 (-1257) (-2551) (-1257) 36 0) (f7 6466 1329 (-38488) (-3844) (-2551) 1329 1259) (f7 5173 1293 (-18861) (-2551) (-1257) 2622 1329) (f7 0 0 (-1293) (-1257) 36 3915 0) (f7 0 0 0 36 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 5173 1293 0 1293 0 0) (f7 0 (-5736) (-24595) (-3880) (-2586) (-1293) 0) (f7 3880 0 (-3880) (-5173) (-3880) 0 36) (f7 2586 (-1293) (-2586) (-3880) (-21715) 1293 (-1257)) (f7 0 (-1224) (-2517) (-2586) (-1293) 2586 0) (f7 0 0 (-1224) (-1293) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 49968 53040 58160 65328 74544 0) (f7 0 42800 45872 50992 58160 67376 0) (f7 36656 37680 40752 45872 53040 62256 73520) (f7 33584 34608 37680 42800 49968 59184 70448) (f7 0 33584 36656 41776 48944 58160 0) (f7 0 0 37680 42800 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 37424 29744 27184 29744 37424 0) (f7 0 19504 11824 9264 11824 19504 0) (f7 19504 6704 (-976) (-3536) (-976) 6704 19504) (f7 11824 (-976) (-8656) (-11216) (-8656) (-976) 11824) (f7 0 (-3536) (-11216) (-13776) (-11216) (-3536) 0) (f7 0 0 (-8656) (-11216) 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 85970 55794 95057 63301 91869 0) (f7 0 41855 (-5586) (-25100) 85492 87086 0) (f7 81260 28439 (-30778) 81222 80709 32162 83898) (f7 82561 82817 (-7168) 76440 0 45954 85492) (f7 0 81222 39471 74845 76440 81222 0) (f7 0 0 78034 76440 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-3267) (-33444) 18618 17023 15429 0) (f7 0 (-34584) (-82025) (-101540) 9052 (-28520) 0) (f7 4820 11160 6377 4783 (-100050) (-44278) 7458) (f7 6121 (-36550) (-83608) (-103122) (-76440) (-30486) 9052) (f7 0 (-7094) (-36969) (-48464) 0 4783 0) (f7 0 0 1594 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-21128) (-279) 1875 60 (-18650) 0) (f7 0 (-2327) 1257 (-6935) 1257 316 0) (f7 (-28808) 1385 (-6935) (-15127) (-6935) 1559 (-28506)) (f7 (-42925) (-2711) 1385 (-6935) 1257 (-68) (-40576)) (f7 0 (-23605) (-2455) 1641 (-2116) (-20826) 0) (f7 0 0 (-43031) (-33303) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-301) 2116 (-1875) 2455 6551 0) (f7 0 68 (-1257) (-29116) (-14780) 2711 0) (f7 2537 (-2492) (-29116) (-43452) (-29116) (-2191) (-1536)) (f7 (-9811) (-316) (-14780) (-29116) (-14780) 2327 0) (f7 0 (-2778) (-60) (-6377) 279 0 0) (f7 0 0 (-9916) 2221 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3863 6656 11264 6995 (-8644) 0) (f7 0 4608 5120 (-4096) 5120 7251 0) (f7 (-17777) 8832 (-4096) (-13312) 15059 7469 (-17476)) (f7 (-30871) 4224 5120 (-4096) 5120 6867 9284) (f7 0 (-13598) 4480 3283 4819 (-10820) 0) (f7 0 0 (-30976) (-22272) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2259) (-4819) (-9833) (-4480) 128 0) (f7 0 (-6867) (-24787) (-40147) (-5120) (-4224) 0) (f7 (-4676) (-10451) (-40147) (-10451) (-40147) (-10150) (-4224)) (f7 (-2643) (-7251) (-24787) (-40147) (-5120) (-4608) 0) (f7 0 (-6641) (-6995) (-11264) (-6656) (-3863) 0) (f7 0 0 (-2387) (-6656) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-56621) (-44988) (-45907) (-42210) (-54144) 0) (f7 0 (-44988) (-52668) (-63932) (-52668) (-44393) 0) (f7 (-61229) (-46524) (-63932) (-75196) (-63932) (-46223) (-51855)) (f7 (-46524) (-47164) (-52668) (-63932) (-39145) (-44777) (-46223)) (f7 0 (-59098) (-47164) (-50409) (-46825) (-56320) 0) (f7 0 0 (-72380) (-65724) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 50409 43520 36457 47164 52796 0) (f7 0 44777 17408 0 17408 44115 0) (f7 51855 46223 44777 50409 0 36141 52156) (f7 50025 41088 17408 0 17408 44988 50620) (f7 0 47842 41344 31955 44988 50620 0) (f7 0 0 47842 47360 0 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 (-512) 0
private def a1 : Fin 7 → ℤ := f7 0 0 (-1540) 0 (-2515) 0 0
private def a2 : Fin 7 → ℤ := f7 (-512) (-512) (-512) (-512) (-512) (-512) (-512)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-21561) (-21561) (-21561) (-23097) (-21561) (-21561) (-51272)
private def b1 : Fin 7 → ℤ := f7 21561 21561 21561 21561 20899 21561 21561
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-663) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 755 0 (-1240) (-1995) (-3236) (-3991) (-5231)
private def a5 : Fin 7 → ℤ := f7 3991 3236 1995 1240 0 (-755) (-1995)
private def a6 : Fin 7 → ℤ := f7 6957 5474 3991 3479 2967 1483 (-971)
private def a7 : Fin 7 → ℤ := f7 (-1483) (-971) (-8440) (-971) (-2455) (-2967) (-3479)
private def b4 : Fin 7 → ℤ := f7 1035 924 328 111 0 559 448
private def b5 : Fin 7 → ℤ := f7 (-147) (-363) (-960) (-1071) (-1182) (-623) (-840)
private def b6 : Fin 7 → ℤ := f7 (-512) 0 512 158 655 301 (-53)
private def b7 : Fin 7 → ℤ := f7 211 (-143) (-512) 0 (-354) 158 670
private def a8 : Fin 7 → ℤ := f7 1666 2632 16396 17012 17978 16779 19560
private def a9 : Fin 7 → ℤ := f7 (-16312) (-2548) (-1582) (-966) 0 (-1199) 1582
private def a10 : Fin 7 → ℤ := f7 (-41361) (-1536) (-4096) (-3584) (-3072) (-4013) 325
private def a11 : Fin 7 → ℤ := f7 (-1536) 2048 512 0 128 2048 (-512)
private def b8 : Fin 7 → ℤ := f7 1036 2002 3875 (-1187) (-3293) (-1420) 454
private def b9 : Fin 7 → ℤ := f7 4329 5295 7168 2106 0 1873 3747
private def b10 : Fin 7 → ℤ := f7 3235 (-1373) (-3933) (-3421) (-187) 3048 3536
private def b11 : Fin 7 → ℤ := f7 (-8355) (-1699) (-1187) (-675) 861 3421 7005
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 45202 45202 45202 45202 45202 45202 45202
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 (-14825) 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 7552 3328 384 1408 0 (-512) (-4736)
private def a16 : Fin 7 → ℤ := f7 1408 0 (-4224) (-5632) (-6144) (-7552) (-8064)
private def a17 : Fin 7 → ℤ := f7 7552 3328 384 1408 0 (-512) (-4736)
private def b15 : Fin 7 → ℤ := f7 (-10787) (-9251) (-8483) (-9680) (-8144) (-6608) (-7805)
private def b16 : Fin 7 → ℤ := f7 (-1446) (-2643) (-17679) (-339) (-768) 0 768
private def b17 : Fin 7 → ℤ := f7 (-13859) (-9251) (-8483) (-9680) (-8144) (-6608) (-26215)
private def a18 : Fin 7 → ℤ := f7 (-15872) 602 0 218 (-384) (-1574) (-768)
private def a19 : Fin 7 → ℤ := f7 384 602 0 16474 16693 14509 16309
private def a20 : Fin 7 → ℤ := f7 (-34071) (-17596) (-18199) (-17980) (-18583) (-18364) (-18146)
private def a21 : Fin 7 → ℤ := f7 12642 17762 0 17762 17980 17378 17596
private def b18 : Fin 7 → ℤ := f7 (-39150) (-14205) (-14996) (-13972) (-14762) (-13904) (-14928)
private def b19 : Fin 7 → ℤ := f7 98 (-926) (-68) (-10376) (-28589) (-1024) 0
private def b20 : Fin 7 → ℤ := f7 (-24222) 723 (-173) 956 166 1024 0
private def b21 : Fin 7 → ℤ := f7 (-98) (-1122) (-264) (-1054) (-2010) (-986) 38
private def a22 : Fin 7 → ℤ := f7 (-11961) (-11389) (-13264) (-12692) (-13128) (-13565) (-12993)
private def a23 : Fin 7 → ℤ := f7 (-2342) (-1769) (-3644) (-3072) (-3509) (-3945) (-3373)
private def a24 : Fin 7 → ℤ := f7 (-6144) 3072 0 1769 399 896 1468
private def b22 : Fin 7 → ℤ := f7 (-1664) (-1295) (-2680) (-1980) (-2771) 23 (-1363)
private def b23 : Fin 7 → ℤ := f7 (-301) (-1092) (-1318) (-1777) (-1408) 1385 0
private def b24 : Fin 7 → ℤ := f7 1385 595 1295 (-90) 0 3072 1227
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 34 => a13 (xIdx s) + a16 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b21 (yIdx s)
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b24 (yIdx s)
  | 45 => m11 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 20 && s.val != 46 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 323 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -1248 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 256 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 32560 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 640 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -13776 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 398 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 83920 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -512 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 60 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 128 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -2739 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 113 * s ^ 2), (7, a10, 0, fun s => 256 * s ^ 2), (3, a11, 2, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 16562 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-8), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 45202 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-8), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 352 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -6656 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 256 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 16693 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 768 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -13565 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 60 * s ^ 2), (2, b6, 2, fun _ => 0), (38, b7, 0, fun s => 128 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 11 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 113 * s ^ 2), (7, b10, 2, fun s => 256 * s ^ 2), (3, b11, 8, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 44 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 384 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -17734 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, 2, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 256 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -13903 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 768 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 10330261 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 4201810 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 46) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 14532071 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 323 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -1248 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 32560 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -13776 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 398 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 83920 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -512 := by
    convert chainVal_zero_le_dpList xq sx0 (-512) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (60 * Sx q 9 ^ 2 + 128 * Sx q 3 ^ 2) ≤ -2739 := by
    convert chainVal_zero_le_dpList xq sx1 (-2739) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_46, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (113 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ 16562 := by
    convert chainVal_zero_le_dpList xq sx2 16562 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (0) ≤ 45202 := by
    convert chainVal_zero_le_dpList xq sx3 45202 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (352 * Sx q 7 ^ 2) ≤ -6656 := by
    convert chainVal_zero_le_dpList xq sx4 (-6656) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (256 * Sx q 5 ^ 2) ≤ 16693 := by
    convert chainVal_zero_le_dpList xq sx5 16693 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_46, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ -13565 := by
    convert chainVal_zero_le_dpList xq sx6 (-13565) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (60 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList yq sy1 11 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (113 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList yq sy2 44 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (384 * Sy q 7 ^ 2) ≤ -17734 := by
    convert chainVal_zero_le_dpList yq sy4 (-17734) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (256 * Sy q 5 ^ 2) ≤ -13903 := by
    convert chainVal_zero_le_dpList yq sy5 (-13903) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_46, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_20, Xf_2, Xf_42, Yf_20, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_46, Xf_13, Xf_7, Yf_46, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a15 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + (a13 (xq 34) + a16 (xq 34) + a21 (xq 34) + b13 (yq 34) + b16 (yq 34) + b21 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a24 (xq 38) + b3 (yq 38) + b7 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (323 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 398 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 60 * Sx q 9 ^ 2 + 128 * Sx q 3 ^ 2 + 113 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 352 * Sx q 7 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 60 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2 + 113 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 384 * Sy q 7 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 15872 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-10011) (-8475) 0 (-5979) 0 38720 0) (f7 0 0 0 0 66976 0 42560) (f7 45120 0 (-7451) 67808 (-7707) 68640 61152) (f7 42560 (-7099) 115776 (-7675) (-2835) 0 50240) (f7 (-10011) 81952 (-10011) 4174 34848 (-5147) 1253) (f7 116928 (-10011) (-3611) (-3395) 78624 (-10011) 118080) (f7 (-10011) 65312 71136 (-1051) (-10011) 129600 (-6555))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 31163 21051 18171 20923 30843 0) (f7 0 21243 13147 11579 13147 20923 38659) (f7 35067 18427 11579 10011 11579 18299 34747) (f7 39547 21435 13147 11579 13147 21115 0) (f7 0 31931 21435 18587 21307 31259 0) (f7 0 0 39515 35707 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2744 2468 2376 2468 2496 0) (f7 0 2468 2192 (-2156) 0 2404 2496) (f7 2820 1264 2100 (-4392) 2100 2312 2588) (f7 2544 2268 (-388) 2100 2192 2064 0) (f7 0 2176 2084 2176 2452 2680 0) (f7 0 0 2176 2268 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 552 276 (-912) 276 320 0) (f7 0 276 0 (-92) 0 228 320) (f7 644 184 (-4652) (-184) (-4412) 136 412) (f7 368 92 0 (-92) 0 228 0) (f7 0 0 (-92) 0 276 488 0) (f7 0 0 0 92 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2949 3333 3973 4869 6021 0) (f7 0 2053 2437 3077 3973 5125 6533) (f7 1285 1413 1797 2437 3333 4485 5893) (f7 901 1029 1413 2053 2949 4101 0) (f7 0 901 1285 1925 2821 3973 0) (f7 0 0 1413 2053 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-795) (-1755) (-2075) (-1755) (-795) 0) (f7 0 (-3035) (-3995) (-4315) (-3995) (-3035) (-1435)) (f7 (-3035) (-4635) (-5595) (-5915) (-5595) (-4635) (-3035)) (f7 (-3995) (-5595) (-6555) (-6875) (-6555) (-5595) 0) (f7 0 (-5915) (-6875) (-7195) (-6875) (-5915) 0) (f7 0 0 (-6555) (-6875) 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3349 2364 (-6284) 1576 985 0) (f7 0 2364 1379 (-13883) (-10235) (-4679) 197) (f7 3152 1773 788 197 (-12776) 197 0) (f7 2561 (-3854) (-10013) (-12450) (-8802) (-3438) 0) (f7 0 985 394 197 0 197 0) (f7 0 0 197 0 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3349 (-5159) 1773 1576 985 0) (f7 0 (-5095) 1379 788 (-10235) (-4679) 197) (f7 3152 (-6388) (-13987) (-16424) (-12776) 197 0) (f7 2561 1576 591 0 (-7500) 0 0) (f7 0 985 (-4652) 197 0 197 0) (f7 0 0 197 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2976) (-640) (-128) (-512) (-96) 0) (f7 0 (-832) (-512) 0 0 (-512) (-192)) (f7 (-1120) (-608) (-1536) (-2560) 0 (-192) (-704)) (f7 (-1536) (-1024) (-512) (-1536) (-512) (-704) 0) (f7 0 (-3744) (-1024) (-768) (-896) (-3072) 0) (f7 0 0 (-512) (-4928) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1216 896 768 1024 1536 0) (f7 0 704 512 0 512 1024 1536) (f7 704 192 (-3072) 512 1024 608 1120) (f7 (-800) 512 0 0 512 832 0) (f7 0 96 512 128 640 768 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-320) 256 832 384 (-192) 0) (f7 0 64 640 (-1152) 0 384 (-192)) (f7 (-256) 160 576 (-2304) (-1152) 288 64) (f7 (-4640) (-128) 0 (-1152) 0 192 0) (f7 0 (-2464) (-128) 0 0 (-1792) 0) (f7 0 0 (-4608) (-3520) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 384 0 0 128 704 0) (f7 0 (-192) (-2560) 576 (-2560) 128 704) (f7 (-64) (-864) 288 (-6400) (-4480) (-736) 256) (f7 192 (-384) 0 (-4480) (-2560) (-64) 0) (f7 0 192 (-384) (-1024) (-256) 320 0) (f7 0 0 (-1024) (-704) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 256 960 1664 1056 928 0) (f7 0 960 1664 960 1664 1056 704) (f7 0 576 (-1504) (-2912) 960 704 0) (f7 (-2688) 544 416 (-288) 416 864 0) (f7 0 (-160) 544 416 864 0 0) (f7 0 0 0 2528 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-160) (-1280) (-1824) (-1120) 160 0) (f7 0 (-1472) (-416) 288 (-4608) (-544) 160) (f7 0 (-2400) (-960) (-256) (-6784) (-2272) 0) (f7 (-1056) (-1056) (-4608) (-960) (-4608) (-1344) 0) (f7 0 (-928) (-1664) (-2560) (-1536) (-256) 0) (f7 0 0 (-352) (-960) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 (-12822) (-12822) (-12822) (-12822) (-12822) (-12918) (-12822)
private def a1 : Fin 7 → ℤ := f7 0 0 (-448) 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-356) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 5019 5019 5019 5019 5019 5019 5019
private def b1 : Fin 7 → ℤ := f7 (-5019) (-5019) (-5019) (-5019) (-5139) (-5019) (-5019)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-136) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 104 0 (-196) (-392) (-496) (-600) (-780)
private def a5 : Fin 7 → ℤ := f7 (-2931) (-3051) (-3695) (-3427) (-3531) (-3635) (-3831)
private def a6 : Fin 7 → ℤ := f7 128 32 96 0 (-96) (-288) (-384)
private def a7 : Fin 7 → ℤ := f7 288 352 288 352 160 64 (-32)
private def b4 : Fin 7 → ℤ := f7 (-4) (-72) (-140) (-208) (-260) 96 44
private def b5 : Fin 7 → ℤ := f7 188 120 52 0 (-52) 304 236
private def b6 : Fin 7 → ℤ := f7 (-192) (-128) (-64) (-32) (-64) (-128) (-96)
private def b7 : Fin 7 → ℤ := f7 32 (-32) (-96) (-32) 0 64 128
private def a8 : Fin 7 → ℤ := f7 6402 6673 6944 6413 5511 5782 6053
private def a9 : Fin 7 → ℤ := f7 2193 2464 2735 2204 0 1573 1844
private def a10 : Fin 7 → ℤ := f7 (-2195) 984 472 0 (-355) (-160) 288
private def a11 : Fin 7 → ℤ := f7 96 288 192 64 0 (-96) 232
private def b8 : Fin 7 → ℤ := f7 83 108 635 0 (-576) 12 600
private def b9 : Fin 7 → ℤ := f7 118 143 670 35 (-541) 47 635
private def b10 : Fin 7 → ℤ := f7 (-219) (-795) (-1083) (-1019) (-699) 5 298
private def b11 : Fin 7 → ℤ := f7 (-128) 64 160 224 416 384 (-896)
private def a12 : Fin 7 → ℤ := f7 384 288 192 96 0 (-96) (-192)
private def a13 : Fin 7 → ℤ := f7 480 384 288 192 96 0 (-96)
private def a14 : Fin 7 → ℤ := f7 96 192 96 0 (-96) (-192) (-480)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2112)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2368)
private def b15 : Fin 7 → ℤ := f7 (-6971) (-6875) (-6779) (-6747) (-6651) (-6555) (-6523)
private def b16 : Fin 7 → ℤ := f7 (-320) (-288) (-192) (-96) (-64) 32 128
private def b17 : Fin 7 → ℤ := f7 (-512) (-224) (-128) (-96) 0 96 (-192)
private def a18 : Fin 7 → ℤ := f7 288 192 96 0 (-96) (-192) (-288)
private def a19 : Fin 7 → ℤ := f7 (-96) (-192) (-288) (-384) (-480) (-576) (-672)
private def a20 : Fin 7 → ℤ := f7 384 288 192 96 0 (-96) (-192)
private def a21 : Fin 7 → ℤ := f7 (-768) 384 288 192 96 0 (-96)
private def b18 : Fin 7 → ℤ := f7 (-7643) (-7547) (-7611) (-7483) (-7515) (-7419) (-7547)
private def b19 : Fin 7 → ℤ := f7 32 (-96) 0 (-32) (-64) 32 0
private def b20 : Fin 7 → ℤ := f7 (-64) 32 0 96 64 160 32
private def b21 : Fin 7 → ℤ := f7 (-32) (-160) (-64) (-96) 0 (-32) 64
private def a22 : Fin 7 → ℤ := f7 416 416 32 0 0 0 (-32)
private def a23 : Fin 7 → ℤ := f7 (-104) (-104) (-488) (-520) (-520) (-520) (-552)
private def a24 : Fin 7 → ℤ := f7 136 520 0 104 104 104 72
private def b22 : Fin 7 → ℤ := f7 (-7643) (-7547) (-7627) (-7707) (-7707) (-7323) (-7227)
private def b23 : Fin 7 → ℤ := f7 (-320) (-320) (-400) (-480) (-384) 0 0
private def b24 : Fin 7 → ℤ := f7 1536 1456 1376 1376 1472 1856 1760
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 34 => a13 (xIdx s) + a16 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b21 (yIdx s)
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b24 (yIdx s)
  | 45 => m11 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 34 && s.val != 46 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 23 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 2496 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 773 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 80 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -7195 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 49 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 18 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -12822 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 25 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -4027 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 14 * s ^ 2), (7, a10, 0, fun s => 32 * s ^ 2), (3, a11, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 8741 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-4), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 24 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 96 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-4), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -192 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 25 * s ^ 2), (2, b6, 2, fun _ => 0), (38, b7, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 14 * s ^ 2), (7, b10, 2, fun s => 32 * s ^ 2), (3, b11, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 75 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 24 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6971 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, 2, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -7387 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -6171 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1164402 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 700269 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 46) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1864671 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 23 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 2496 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 773 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -7195 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 49 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 18 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -12822 := by
    convert chainVal_zero_le_dpList xq sx0 (-12822) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (25 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ -4027 := by
    convert chainVal_zero_le_dpList xq sx1 (-4027) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_46, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (14 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 8741 := by
    convert chainVal_zero_le_dpList xq sx2 8741 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx3 96 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ -192 := by
    convert chainVal_zero_le_dpList xq sx5 (-192) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_46, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (25 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (14 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 75 := by
    convert chainVal_zero_le_dpList yq sy2 75 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ -6971 := by
    convert chainVal_zero_le_dpList yq sy4 (-6971) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ -7387 := by
    convert chainVal_zero_le_dpList yq sy5 (-7387) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_46, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -6171 := by
    convert chainVal_zero_le_dpList yq sy6 (-6171) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_46, Xf_13, Xf_7, Yf_46, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a15 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + (a13 (xq 34) + a16 (xq 34) + a21 (xq 34) + b13 (yq 34) + b16 (yq 34) + b21 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a24 (xq 38) + b3 (yq 38) + b7 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (23 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 49 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 25 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 25 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2 + 14 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1984 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-1792) (-1024) 1 305 0 19360 1) (f7 3506 1 0 0 33488 0 1) (f7 22560 1 (-1149) 33904 (-1598) 34320 30576) (f7 21280 (-794) 57888 (-464) 1529 (-333) 25120) (f7 (-1792) 40976 (-1792) 6851 17424 0 5102) (f7 58464 (-1792) 2376 2397 39312 (-1792) 59040) (f7 (-1792) 32656 35568 3086 (-1792) 64800 52)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 12400 7295 5840 7255 12295 0) (f7 0 7369 3360 2576 3360 7239 16013) (f7 14273 5992 2576 1792 2576 5927 14493) (f7 16513 7504 3360 2576 3360 7373 16238) (f7 0 12699 7488 6065 7448 12478 0) (f7 0 0 16507 14654 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 277 171 136 71 35 0) (f7 0 171 65 29 (-1315) 0 35) (f7 312 136 29 (-6) (-2117) (-322) 0) (f7 277 171 (-1044) 29 (-1090) 71 35) (f7 0 206 171 136 171 177 0) (f7 0 0 136 171 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2284 2178 2142 2077 2042 0) (f7 0 2178 738 2036 803 1960 2042) (f7 2319 2142 2036 (-1080) 0 2042 2007) (f7 2284 2178 2072 2036 1027 2077 2042) (f7 0 2213 2178 2142 2178 2184 0) (f7 0 0 2142 2178 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4545 4737 5057 5505 6081 0) (f7 0 4097 4289 4609 5057 5633 6337) (f7 3713 3777 3969 4289 4737 5313 6017) (f7 3521 3585 3777 4097 4545 5121 5825) (f7 0 3521 3713 4033 4481 5057 0) (f7 0 0 3777 4097 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2831 2351 2191 2351 2831 0) (f7 0 1711 1231 1071 1231 1711 2511) (f7 1711 911 431 271 431 911 1711) (f7 1231 431 (-49) (-209) (-49) 431 1231) (f7 0 271 (-209) (-369) (-209) 271 0) (f7 0 0 (-49) (-209) 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3840 2784 1920 1248 768 0) (f7 0 3552 2496 1632 960 480 0) (f7 4704 3456 2400 1536 864 384 96) (f7 4800 3552 2496 1632 960 480 0) (f7 0 3840 2784 1920 1248 768 0) (f7 0 0 3264 2400 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-409) (-2421) (-2924) (-1696) 739 0) (f7 0 (-2495) (-5603) (-6777) (-4918) (-2172) 317) (f7 135 (-3296) (-6997) (-8172) (-6313) 106 211) (f7 298 (-2405) (-5378) (-147) (-106) 0 317) (f7 0 (-243) (-2149) (-2684) (-147) 170 0) (f7 0 0 (-42) (-147) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-726) (-2738) (-3241) (-2012) (-428) 0) (f7 0 (-2812) (-5919) (-7094) (-5235) (-2489) 0) (f7 (-182) 275 (-41) (-211) (-6629) (-3356) (-106)) (f7 (-19) (-2722) (-5695) (-464) (-422) (-317) 0) (f7 0 (-560) (-2466) (-570) (-464) (-147) 0) (f7 0 0 (-358) (-464) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-883) 335 591 375 (-777) 0) (f7 0 260 516 (-131) 381 391 (-1904)) (f7 (-1459) 381 (-131) 893 637 407 (-1680)) (f7 (-2403) 125 381 637 437 256 512) (f7 0 (-115) 141 397 181 0 0) (f7 0 0 (-2397) (-1841) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1287 1106 889 1145 1401 0) (f7 0 1031 0 (-896) 905 1161 1417) (f7 847 880 649 905 (-896) 905 1161) (f7 1152 896 0 (-896) 0 1027 562) (f7 0 741 912 655 952 962 0) (f7 0 0 293 952 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 902 1104 1198 1144 184 0) (f7 0 1029 958 382 1432 1160 872) (f7 (-435) 1047 1470 (-194) 382 1112 (-655)) (f7 949 894 1182 1486 1239 1025 (-1040)) (f7 0 622 910 1198 951 0 0) (f7 0 0 (-1309) 1486 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-737) (-951) (-1198) (-910) (-622) 0) (f7 0 (-1025) (-2248) (-3208) (-2248) (-894) (-949)) (f7 (-824) (-1112) (-1144) (-4168) (-3208) (-1182) (-759)) (f7 (-872) (-1160) (-2248) (-3208) (-2248) (-1029) (-741)) (f7 0 (-872) (-1144) (-1464) (-1104) (-902) 0) (f7 0 0 (-856) (-910) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 588 940 1244 996 644 0) (f7 0 940 540 (-293) 411 996 (-339)) (f7 731 1083 (-293) (-997) (-293) 820 468) (f7 379 731 540 (-293) 411 861 820) (f7 0 0 747 682 861 509 0) (f7 0 0 1099 (-467) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-509) (-1021) (-1437) (-747) (-395) 0) (f7 0 (-861) (-2701) (-330) (-2701) (-731) (-379)) (f7 (-468) (-1589) (-3789) 164 (-3789) (-1524) (-731)) (f7 (-644) (-1229) (-2701) (-3789) (-2701) (-1099) (-604)) (f7 0 (-644) (-996) (-1244) (-940) (-588) 0) (f7 0 0 (-644) (-892) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 (-176) (-176) (-112) 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-64) 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-176) 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-674) (-667) (-661) (-655) (-648) (-642) (-636)
private def b1 : Fin 7 → ℤ := f7 (-32) (-25) (-19) (-13) (-6) 0 6
private def b2 : Fin 7 → ℤ := f7 0 6 13 19 (-85) 32 38
private def b3 : Fin 7 → ℤ := f7 (-19) (-13) (-6) 0 (-304) 13 (-6)
private def a4 : Fin 7 → ℤ := f7 1536 1625 1436 1246 1211 1300 1111
private def a5 : Fin 7 → ℤ := f7 100 189 0 (-189) (-225) (-136) (-325)
private def a6 : Fin 7 → ℤ := f7 173 129 0 (-96) (-140) (-269) (-365)
private def a7 : Fin 7 → ℤ := f7 0 32 (-64) (-108) (-237) (-333) (-376)
private def b4 : Fin 7 → ℤ := f7 184 28 44 61 77 253 269
private def b5 : Fin 7 → ℤ := f7 (-85) (-241) (-225) (-208) (-192) (-16) 0
private def b6 : Fin 7 → ℤ := f7 (-70) (-44) 33 46 20 (-5) (-2098)
private def b7 : Fin 7 → ℤ := f7 (-40) (-64) (-90) (-77) (-51) 26 (-13)
private def a8 : Fin 7 → ℤ := f7 64 (-16) 141 0 (-84) (-481) (-7)
private def a9 : Fin 7 → ℤ := f7 (-77) (-157) 0 (-141) (-225) (-622) (-148)
private def a10 : Fin 7 → ℤ := f7 (-85) 139 33 (-86) (-192) (-160) 64
private def a11 : Fin 7 → ℤ := f7 (-224) 0 (-42) (-216) (-177) 31 (-1054)
private def b8 : Fin 7 → ℤ := f7 6473 6585 6741 6380 6057 6393 6729
private def b9 : Fin 7 → ℤ := f7 80 192 349 (-13) (-336) 0 336
private def b10 : Fin 7 → ℤ := f7 (-269) (-557) (-717) (-685) (-461) (-237) (-192)
private def b11 : Fin 7 → ℤ := f7 (-96) 128 160 63 288 259 291
private def a12 : Fin 7 → ℤ := f7 (-22) (-11) 0 (-11) 0 11 0
private def a13 : Fin 7 → ℤ := f7 (-11) (-664) (-1636) 0 (-11) 0 11
private def a14 : Fin 7 → ℤ := f7 (-11) 0 (-11) 0 11 0 11
private def a15 : Fin 7 → ℤ := f7 (-55) 0 11 0 11 22 (-11)
private def b12 : Fin 7 → ℤ := f7 (-84) (-84) (-84) (-84) (-84) (-84) (-1458)
private def b13 : Fin 7 → ℤ := f7 0 0 (-2678) 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-1373) (-1373) (-1373) (-1373) (-1373) (-1373) (-1373)
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 202 135 67 0 (-1693) (-135) (-202)
private def a17 : Fin 7 → ℤ := f7 202 135 67 0 (-67) (-135) (-202)
private def a18 : Fin 7 → ℤ := f7 337 269 202 135 67 0 (-67)
private def a19 : Fin 7 → ℤ := f7 (-269) 67 0 (-67) (-135) (-202) (-269)
private def b16 : Fin 7 → ℤ := f7 4339 4360 4378 4451 4418 4490 4563
private def b17 : Fin 7 → ℤ := f7 (-145) (-72) 0 (-33) 40 58 79
private def b18 : Fin 7 → ℤ := f7 (-72) (-51) (-33) 40 7 79 152
private def b19 : Fin 7 → ℤ := f7 (-1153) (-152) (-79) (-112) (-40) (-21) 0
private def a20 : Fin 7 → ℤ := f7 160 112 48 0 (-64) (-112) (-176)
private def a21 : Fin 7 → ℤ := f7 176 112 64 0 (-48) (-112) (-160)
private def a22 : Fin 7 → ℤ := f7 48 0 (-64) (-112) (-176) (-224) (-288)
private def a23 : Fin 7 → ℤ := f7 (-304) 272 224 (-232) 112 23 0
private def b20 : Fin 7 → ℤ := f7 (-601) (-552) (-576) (-512) (-536) (-487) (-2253)
private def b21 : Fin 7 → ℤ := f7 14 (-50) 0 (-591) 25 (-1423) 51
private def b22 : Fin 7 → ℤ := f7 (-25) 24 0 64 40 89 25
private def b23 : Fin 7 → ℤ := f7 (-40) (-104) (-142) (-78) (-1047) (-53) 11
private def a24 : Fin 7 → ℤ := f7 (-423) (-423) (-599) (-606) (-606) (-606) (-782)
private def a25 : Fin 7 → ℤ := f7 184 184 8 0 0 0 (-176)
private def a26 : Fin 7 → ℤ := f7 (-768) 192 310 258 258 258 250
private def b24 : Fin 7 → ℤ := f7 109 55 0 23 (-32) 160 105
private def b25 : Fin 7 → ℤ := f7 (-105) (-160) (-215) (-192) (-247) (-55) (-109)
private def b26 : Fin 7 → ℤ := f7 87 32 55 0 (-55) 137 83
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 6 => a12 (xIdx s) + a17 (xIdx s) + b12 (yIdx s) + b17 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a16 (xIdx s) + b13 (yIdx s) + b16 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 34 => a14 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b26 (yIdx s)
  | 45 => m12 s
  | 48 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 46 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 13 && s.val == 20)) && (!(i.val == 13 && s.val == 34)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 2208 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 3457 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -369 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -240 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1287 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 15 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 736 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 5 * s ^ 2), (7, a10, 0, fun s => 16 * s ^ 2), (3, a11, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -232 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-6), fun _ => 0), (13, a13, 0, fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun s => 2 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 25 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a16, 0, fun _ => 0), (6, a17, (-6), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -130 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -164 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -639 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 15 * s ^ 2), (2, b6, 2, fun _ => 0), (38, b7, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 8 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 5 * s ^ 2), (7, b10, 2, fun s => 16 * s ^ 2), (3, b11, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 6430 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-4), fun _ => 0), (13, b13, 0, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1457 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b16, (-8), fun _ => 0), (6, b17, 4, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 18 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 4492 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -487 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 634039 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 266894 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 46) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_13_20 : q 13 ≠ 20) (hne_13_34 : q 13 ≠ 34) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 13 && (q i).val == 20)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 20) = false := beq_false_of_ne (fun e => hne_13_20 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 13 && (q i).val == 34)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 34) = false := beq_false_of_ne (fun e => hne_13_34 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 900933 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 2208 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 3457 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -369 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -240 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 1287 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (15 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 736 := by
    convert chainVal_zero_le_dpList xq sx1 736 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_46, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ -232 := by
    convert chainVal_zero_le_dpList xq sx2 (-232) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) - (2 * Sx q 7 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList xq sx3 25 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (16 * Sx q 7 ^ 2) ≤ -130 := by
    convert chainVal_zero_le_dpList xq sx4 (-130) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_46, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -164 := by
    convert chainVal_zero_le_dpList xq sx6 (-164) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ -639 := by
    convert chainVal_zero_le_dpList yq sy0 (-639) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (15 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy1 8 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_46, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 6430 := by
    convert chainVal_zero_le_dpList yq sy2 6430 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) - (0) ≤ -1457 := by
    convert chainVal_zero_le_dpList yq sy3 (-1457) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (18 * Sy q 7 ^ 2) ≤ 4492 := by
    convert chainVal_zero_le_dpList yq sy4 4492 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -487 := by
    convert chainVal_zero_le_dpList yq sy5 (-487) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_46, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_46, Xf_13, Xf_7, Yf_46, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + 0 + (a12 (xq 6) + a17 (xq 6) + b12 (yq 6) + b17 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a21 (xq 9) + b21 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a16 (xq 13) + b13 (yq 13) + b16 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + (a14 (xq 34) + a18 (xq 34) + a23 (xq 34) + b14 (yq 34) + b18 (yq 34) + b23 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a26 (xq 38) + b3 (yq 38) + b7 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a15 (xq 48) + a19 (xq 48) + b15 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 15 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 2 * Sx q 7 ^ 2 + 16 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 15 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 18 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 800 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-5707) (-2635) 0 0 0 77440 1) (f7 16088 1 0 0 133952 0 0) (f7 81216 1 (-1504) 135616 224 137280 122304) (f7 85120 1899 231552 0 6955 1 100480) (f7 (-5707) 163904 (-5707) 27728 69696 4907 16918) (f7 233856 (-5707) 5739 1 157248 (-5707) 236160) (f7 (-5707) 130624 142272 10464 (-5707) 259200 833)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 48032 28128 22187 27669 47445 0) (f7 0 28288 11979 8843 11979 27669 63936) (f7 56064 22283 8843 5707 8843 22325 56149) (f7 64192 28448 11979 8843 11979 27861 64096) (f7 0 48480 28448 22635 27989 47904 0) (f7 0 0 63776 0 64288 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 32 16 11 16 32 0) (f7 0 16 0 (-5) 0 16 21) (f7 (-869) 0 (-5) (-11) (-5) 11 27) (f7 11 (-5) (-11) (-5) 0 16 21) (f7 0 (-11) (-16) (-11) 5 21 0) (f7 0 0 (-11) 0 (-11) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 16 0 (-5) 0 16 0) (f7 0 0 (-16) (-21) (-16) 0 5) (f7 0 (-16) (-21) (-27) (-21) (-5) 11) (f7 (-5) (-21) (-27) (-21) (-16) 0 5) (f7 0 (-27) (-32) (-27) (-11) 5 0) (f7 0 0 (-27) 0 (-27) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 19584 20352 21632 23424 25728 0) (f7 0 17792 18560 19840 21632 23936 26752) (f7 16256 16512 17280 18560 20352 22656 25472) (f7 15488 15744 16512 17792 19584 21888 24704) (f7 0 15488 16256 17536 19328 21632 0) (f7 0 0 16512 0 19584 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 12949 11029 10389 11029 12949 0) (f7 0 8469 6549 5909 6549 8469 11669) (f7 8469 5269 3349 2709 3349 5269 8469) (f7 6549 3349 1429 789 1429 3349 6549) (f7 0 2709 789 149 789 2709 0) (f7 0 0 1429 0 1429 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 14208 9984 6528 3840 1920 768) (f7 18816 13824 9600 6144 3456 1536 384) (f7 19200 14208 9984 6528 3840 1920 768) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 0 13056 0 6912 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 28216 32755 30544 29218 28776 0) (f7 0 32733 5636 29218 6148 27450 27892) (f7 32733 30523 195 27892 27450 14795 27450) (f7 31407 29197 27871 27429 6308 27450 27892) (f7 0 28755 27429 26987 27429 27871 0) (f7 0 0 27871 0 27871 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4124 5326 (-10046) 1789 1347 0) (f7 0 5304 3116 1789 463 21 463) (f7 673 (-8879) (-26885) (-32319) 21 (-421) 21) (f7 3978 1768 442 0 (-421) 21 463) (f7 0 1326 0 (-12844) 0 442 0) (f7 0 0 442 0 442 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1728) (-704) 320 (-245) (-1269) 0) (f7 0 (-832) 0 (-245) 779 (-245) (-85)) (f7 (-1024) 0 (-1024) 0 939 (-85) (-7989)) (f7 (-2048) (-1024) 0 1024 (-107) (-437) (-10752)) (f7 0 (-1408) (-1024) 0 (-565) (-1461) 0) (f7 0 0 0 0 459 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1461 565 0 1024 1408 0) (f7 0 437 (-3445) (-1024) 0 1024 2048) (f7 1109 85 (-7029) (-10613) 1024 (-352) 1024) (f7 85 245 (-779) 245 (-3445) 832 1856) (f7 0 1269 245 (-320) 704 1728 0) (f7 0 0 1269 0 1728 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2304) (-1152) 0 (-693) (-1845) 0) (f7 0 (-1312) (-160) 1152 459 (-693) (-9760)) (f7 (-1312) (-320) (-3627) 3819 (-3627) (-789) (-1941)) (f7 (-2464) (-1472) (-320) 363 139 (-885) (-9920)) (f7 0 (-2624) (-1472) (-789) (-1013) (-2037) 0) (f7 0 0 (-320) 0 (-10112) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2037 1013 789 1472 2624 0) (f7 0 885 (-3765) (-2667) (-3765) 1472 2464) (f7 1941 789 (-7605) (-11445) (-7605) (-160) 896) (f7 1845 693 (-1515) (-2667) (-3765) 1312 2464) (f7 0 1845 693 0 1152 2304 0) (f7 0 0 1845 0 2304 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1536) (-128) 1280 192 (-1216) 0) (f7 0 (-128) 1280 (-128) (-1216) 192 (-1216)) (f7 (-779) 629 (-4789) 1280 192 (-416) (-1824)) (f7 (-480) (-587) 821 683 1408 0 (-416)) (f7 0 (-1995) (-587) (-725) 0 (-1408) 0) (f7 0 0 821 0 1408 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1408 0 725 587 1995 0) (f7 0 0 (-1408) (-683) (-7467) 587 480) (f7 1824 416 (-11819) 725 (-11819) (-2837) 779) (f7 1216 (-192) 1216 128 (-7467) 128 320) (f7 0 1216 (-192) (-1280) 128 1536 0) (f7 0 0 1216 0 1536 0 0)
private def a0 : Fin 7 → ℤ := f7 (-981) (-725) (-981) (-725) (-725) (-725) (-725)
private def a1 : Fin 7 → ℤ := f7 8011 8267 7349 8267 8267 8267 8267
private def a2 : Fin 7 → ℤ := f7 6725 6725 6725 6725 6725 6725 6725
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-96) 0 0 (-8000)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-661) 603 0 (-507) (-1109) 155 (-448)
private def a5 : Fin 7 → ℤ := f7 448 1712 1109 603 0 1264 661
private def a6 : Fin 7 → ℤ := f7 (-117) (-245) (-629) (-757) (-885) (-1173) (-1301)
private def a7 : Fin 7 → ℤ := f7 928 1056 672 544 256 128 0
private def b4 : Fin 7 → ℤ := f7 981 (-59) (-544) (-2629) (-896) 485 0
private def b5 : Fin 7 → ℤ := f7 1429 389 (-96) (-581) (-448) 933 448
private def b6 : Fin 7 → ℤ := f7 (-7925) 107 0 96 0 (-107) (-11)
private def b7 : Fin 7 → ℤ := f7 96 0 96 (-11) (-117) (-11) (-117)
private def a8 : Fin 7 → ℤ := f7 334 (-1981) 702 0 542 368 911
private def a9 : Fin 7 → ℤ := f7 (-34) (-2350) 334 (-717) 174 0 542
private def a10 : Fin 7 → ℤ := f7 (-56) 168 (-216) 8 (-376) (-152) 552
private def a11 : Fin 7 → ℤ := f7 (-960) (-64) (-96) (-224) (-256) 288 928
private def b8 : Fin 7 → ℤ := f7 (-296) (-27) 243 (-12870) (-269) 0 269
private def b9 : Fin 7 → ℤ := f7 (-227) (-3293) 312 (-397) (-200) 70 339
private def b10 : Fin 7 → ℤ := f7 (-2464) (-2336) (-2976) (-2848) (-2369) (-1749) (-1270)
private def b11 : Fin 7 → ℤ := f7 2464 2848 2976 2709 4000 3467 (-53)
private def a12 : Fin 7 → ℤ := f7 1269 1451 1109 1291 949 1131 789
private def a13 : Fin 7 → ℤ := f7 (-544) (-2496) 0 (-341) (-160) (-501) (-320)
private def a14 : Fin 7 → ℤ := f7 (-384) (-203) 160 (-181) 0 (-341) (-160)
private def a15 : Fin 7 → ℤ := f7 (-1365) 341 0 181 (-160) 21 (-320)
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 (-2453) 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 19115 19456 19797 19616 19733 20075 20416
private def b13 : Fin 7 → ℤ := f7 (-619) (-277) (-459) (-341) 0 341 160
private def b14 : Fin 7 → ℤ := f7 (-117) 0 (-181) 160 501 619 437
private def b15 : Fin 7 → ℤ := f7 (-341) 0 (-181) (-64) 277 619 437
private def a20 : Fin 7 → ℤ := f7 224 192 96 0 (-96) (-128) (-224)
private def a21 : Fin 7 → ℤ := f7 224 128 32 (-64) (-96) (-192) (-288)
private def a22 : Fin 7 → ℤ := f7 0 (-32) (-128) (-224) (-320) (-352) (-448)
private def a23 : Fin 7 → ℤ := f7 320 224 128 0 0 (-96) (-192)
private def b16 : Fin 7 → ℤ := f7 (-619) (-523) (-715) (-619) (-661) (-565) (-789)
private def b17 : Fin 7 → ℤ := f7 416 224 0 96 53 149 (-43)
private def b18 : Fin 7 → ℤ := f7 (-395) (-299) (-491) (-395) (-437) (-341) (-565)
private def b19 : Fin 7 → ℤ := f7 288 64 (-128) (-6763) (-75) 21 (-171)
private def a24 : Fin 7 → ℤ := f7 448 256 (-512) (-704) 0 (-192) (-384)
private def a25 : Fin 7 → ℤ := f7 (-64) 640 (-128) (-320) (-512) 192 0
private def a26 : Fin 7 → ℤ := f7 10144 10912 10421 10869 10677 11381 11189
private def b20 : Fin 7 → ℤ := f7 (-544) 181 (-587) (-683) (-587) 139 0
private def b21 : Fin 7 → ℤ := f7 85 181 (-149) (-683) 43 768 0
private def b22 : Fin 7 → ℤ := f7 (-181) (-85) (-181) (-949) (-224) 501 (-32)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a20 (xIdx s) + b16 (yIdx s)
  | 6 => a12 (xIdx s) + a17 (xIdx s) + b13 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a21 (xIdx s) + b17 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b20 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a16 (xIdx s) + b12 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a22 (xIdx s) + b18 (yIdx s)
  | 25 => a25 (xIdx s) + b21 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 34 => a14 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b19 (yIdx s)
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b22 (yIdx s)
  | 45 => m12 s
  | 48 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 45 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 1 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 5 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 15232 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 149 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 110 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 27477 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 14267 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 94 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 17 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 721 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-6), fun _ => 0), (13, a13, 0, fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun s => 85 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 972 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a16, 0, fun _ => 0), (6, a17, (-6), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -224 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 11317 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 94 * s ^ 2), (2, b6, 0, fun _ => 0), (38, b7, 0, fun s => 26 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 13 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 17 * s ^ 2), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 49 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b12, (-8), fun _ => 0), (6, b13, 4, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun s => 85 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 20578 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b16, 0, fun _ => 0), (9, b17, 0, fun _ => 0), (24, b18, 0, fun _ => 0), (34, b19, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -618 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b20, 0, fun _ => 0), (25, b21, 0, fun _ => 0), (38, b22, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2545592 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1027287 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 45) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3572879 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 5 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 15232 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 149 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 27477 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 14267 := by
    convert chainVal_zero_le_dpList xq sx0 14267 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (94 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_45, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 721 := by
    convert chainVal_zero_le_dpList xq sx2 721 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) - (85 * Sx q 7 ^ 2) ≤ 972 := by
    convert chainVal_zero_le_dpList xq sx3 972 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ -224 := by
    convert chainVal_zero_le_dpList xq sx5 (-224) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_45, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 11317 := by
    convert chainVal_zero_le_dpList xq sx6 11317 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (94 * Sy q 9 ^ 2 + 26 * Sy q 3 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy1 13 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_45, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 49 := by
    convert chainVal_zero_le_dpList yq sy2 49 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_4 : (b12 (yq 13) + b13 (yq 6) + b14 (yq 34) + b15 (yq 48)) - (85 * Sy q 7 ^ 2) ≤ 20578 := by
    convert chainVal_zero_le_dpList yq sy4 20578 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b16 (yq 4) + b17 (yq 9) + b18 (yq 24) + b19 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ -618 := by
    convert chainVal_zero_le_dpList yq sy5 (-618) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_45, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 32 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_45, Xf_13, Xf_7, Yf_45, Yf_13, Yf_7]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 13) + b13 (yq 6) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 4) + b17 (yq 9) + b18 (yq 24) + b19 (yq 34)) + (b20 (yq 12) + b21 (yq 25) + b22 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a20 (xq 4) + b16 (yq 4)) + 0 + (a12 (xq 6) + a17 (xq 6) + b13 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a21 (xq 9) + b17 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b20 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a16 (xq 13) + b12 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a22 (xq 24) + b18 (yq 24)) + (a25 (xq 25) + b21 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + (a14 (xq 34) + a18 (xq 34) + a23 (xq 34) + b14 (yq 34) + b19 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a26 (xq 38) + b3 (yq 38) + b7 (yq 38) + b22 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a15 (xq 48) + a19 (xq 48) + b15 (yq 48)) = _; abel
  have hbud : (1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 94 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 85 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 94 * Sy q 9 ^ 2 + 26 * Sy q 3 ^ 2 + 17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 85 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 2688 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-1673) (-1481) 0 (-1053) (-605) 4840 1) (f7 0 1 0 0 8372 1 1) (f7 0 1 (-1387) 8476 (-1299) 8580 7644) (f7 5320 (-1123) 14472 (-1568) (-802) (-805) 6280) (f7 (-1673) 10244 (-1673) 1 4356 (-945) 1) (f7 14616 (-1673) (-937) (-602) 9828 (-1673) 14760) (f7 (-1673) 8164 8892 (-736) (-1673) 16200 (-1227))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4329 3051 2694 3045 4304 0) (f7 0 3070 2065 1869 2065 3044 5289) (f7 4774 2707 1869 1673 1869 2698 4783) (f7 5327 3073 2065 1869 2065 3047 5292) (f7 0 4344 3072 2750 3066 4325 0) (f7 0 0 5267 4812 5328 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-136) 0 0 0) (f7 0 (-6) (-312) 0 0 0 0) (f7 0 0 (-587) (-845) 0 0 0) (f7 (-79) 0 0 0 (-330) 0 0) (f7 0 0 0 0 (-54) 0 0) (f7 0 0 0 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-54) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 (-36)) (f7 0 0 0 (-171) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-99) (-51) 29 141 285 0) (f7 0 (-211) (-163) (-83) 29 173 349) (f7 (-307) (-291) (-243) (-163) (-51) 93 269) (f7 (-355) (-339) (-291) (-211) (-99) 45 221) (f7 0 (-355) (-307) (-227) (-115) 29 0) (f7 0 0 (-291) (-211) (-99) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-526) (-646) (-686) (-646) (-526) 0) (f7 0 (-806) (-926) (-966) (-926) (-806) (-606)) (f7 (-806) (-1006) (-1126) (-1166) (-1126) (-1006) (-806)) (f7 (-926) (-1126) (-1246) (-1286) (-1246) (-1126) (-926)) (f7 0 (-1166) (-1286) (-1326) (-1286) (-1166) 0) (f7 0 0 (-1246) (-1286) (-1246) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 960 696 480 312 192 0) (f7 0 888 624 408 240 120 48) (f7 1176 864 600 384 216 96 24) (f7 1200 888 624 408 240 120 48) (f7 0 960 696 480 312 192 0) (f7 0 0 816 600 432 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1311 376 1038 443 929 0) (f7 0 401 (-581) (-867) (-520) 848 875) (f7 1120 984 902 875 0 820 848) (f7 1038 401 820 793 (-517) 848 875) (f7 0 875 793 0 793 820 0) (f7 0 0 820 793 820 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-30) (-499) 163 (-432) 54 0) (f7 0 245 (-1456) 82 (-1395) (-629) 0) (f7 180 (-885) (-1794) (-2080) (-1733) (-816) (-27)) (f7 163 (-714) (-1453) (-1739) (-54) (-27) 0) (f7 0 0 (-82) (-875) (-648) (-54) 0) (f7 0 0 (-54) (-82) (-54) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-44) (-43) 21 (-38) (-25) 0) (f7 0 (-62) 2 0 26 (-37) (-662)) (f7 (-65) (-1) 0 0 82 18 (-479)) (f7 (-699) (-65) (-1) 64 6 (-40) 0) (f7 0 (-364) (-64) 0 (-58) (-104) 0) (f7 0 0 0 0 6 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 40 (-6) (-64) 0 64 0) (f7 0 (-24) (-82) (-503) (-279) 1 (-144)) (f7 (-49) (-82) (-503) (-727) (-503) (-63) 1) (f7 (-182) (-27) (-279) (-503) (-279) (-2) (-147)) (f7 0 (-39) (-26) (-125) (-21) (-20) 0) (f7 0 0 38 (-21) 43 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-100) (-51) 21 (-46) (-285) 0) (f7 0 (-70) 2 93 0 (-45) (-590)) (f7 (-79) (-7) 71 287 96 (-15) (-423)) (f7 (-8) (-73) (-1) (-229) (-85) (-48) (-15)) (f7 0 (-324) (-72) (-1) (-66) (-305) 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 120 66 1 72 144 0) (f7 0 48 (-255) (-495) (-255) 73 8) (f7 87 (-26) (-495) (-735) (-495) 1 79) (f7 117 45 (-143) (-495) (-255) 70 5) (f7 0 117 46 (-21) 51 100 0) (f7 0 0 118 49 123 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-155) (-67) (-82) (-62) (-149) 0) (f7 0 (-86) 0 114 (-197) (-61) (-89)) (f7 (-166) (-78) (-373) (-549) (-373) (-86) (-174)) (f7 (-483) (-88) 0 (-373) 24 (-64) (-448)) (f7 0 (-244) (-88) (-138) (-64) (-225) 0) (f7 0 0 0 (-340) (-484) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 152 64 (-86) 88 176 0) (f7 0 6 (-24) (-664) (-392) 32 176) (f7 174 86 (-664) (-936) (-664) (-89) 166) (f7 89 4 (-26) (-114) (-392) 86 124) (f7 0 149 62 (-142) 62 155 0) (f7 0 0 150 170 88 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-418)
private def a1 : Fin 7 → ℤ := f7 0 0 (-40) 0 (-17) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 (-17) 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-1436) (-1436) (-1436) (-1436) (-1436) (-1436) (-1904)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-314) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 71 58 26 13 0 37 24
private def a6 : Fin 7 → ℤ := f7 47 34 (-38) (-11) (-24) 13 0
private def a7 : Fin 7 → ℤ := f7 128 115 85 61 53 24 0
private def a8 : Fin 7 → ℤ := f7 99 85 61 32 8 0 (-45)
private def a9 : Fin 7 → ℤ := f7 93 117 93 69 40 16 8
private def b5 : Fin 7 → ℤ := f7 (-791) (-829) (-851) (-840) (-830) (-810) (-800)
private def b6 : Fin 7 → ℤ := f7 38 0 (-21) (-11) 0 19 30
private def b7 : Fin 7 → ℤ := f7 (-43) (-36) (-34) (-42) (-34) (-27) (-24)
private def b8 : Fin 7 → ℤ := f7 (-14) (-7) (-10) (-7) (-4) 3 0
private def b9 : Fin 7 → ℤ := f7 (-10) (-3) (-5) (-3) 0 7 4
private def a10 : Fin 7 → ℤ := f7 (-39) (-203) 0 (-46) (-3) (-9) 36
private def a11 : Fin 7 → ℤ := f7 473 309 512 466 509 503 548
private def a12 : Fin 7 → ℤ := f7 (-480) (-459) (-479) (-458) (-482) (-461) (-405)
private def a13 : Fin 7 → ℤ := f7 (-122) (-66) (-61) (-69) (-61) (-85) (-141)
private def b10 : Fin 7 → ℤ := f7 (-563) (-570) (-323) (-421) (-385) (-391) (-364)
private def b11 : Fin 7 → ℤ := f7 (-200) 32 40 (-58) (-22) (-28) (-1)
private def b12 : Fin 7 → ℤ := f7 40 3 (-21) (-13) 8 30 52
private def b13 : Fin 7 → ℤ := f7 (-88) (-16) 8 32 14 115 (-169)
private def a14 : Fin 7 → ℤ := f7 0 7 0 7 15 22 15
private def a15 : Fin 7 → ℤ := f7 0 (-7) 0 7 15 7 15
private def a16 : Fin 7 → ℤ := f7 0 (-7) 0 7 15 7 15
private def a17 : Fin 7 → ℤ := f7 (-52) (-15) (-22) (-15) (-7) 0 (-7)
private def b14 : Fin 7 → ℤ := f7 (-1277) (-1277) (-1277) (-1277) (-1277) (-1277) (-1550)
private def b15 : Fin 7 → ℤ := f7 (-35) (-35) (-362) (-35) (-35) (-35) (-35)
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 (-6) 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 18 9 0 (-9) (-18) (-234) (-408)
private def a19 : Fin 7 → ℤ := f7 45 36 27 18 9 0 (-9)
private def a20 : Fin 7 → ℤ := f7 54 45 36 27 18 9 0
private def a21 : Fin 7 → ℤ := f7 (-18) 9 0 (-9) (-18) (-27) (-296)
private def b18 : Fin 7 → ℤ := f7 (-29) (-26) (-8) (-6) (-13) 0 17
private def b19 : Fin 7 → ℤ := f7 (-17) 0 2 (-5) 8 26 18
private def b20 : Fin 7 → ℤ := f7 (-38) (-45) (-43) (-26) (-22) (-30) (-17)
private def b21 : Fin 7 → ℤ := f7 (-87) 0 2 (-5) 8 26 18
private def a22 : Fin 7 → ℤ := f7 517 356 0 (-292) (-521) (-684) (-785)
private def a23 : Fin 7 → ℤ := f7 (-237) 17 2 9 0 0 (-5)
private def a24 : Fin 7 → ℤ := f7 (-232) (-235) 20 17 12 6 3
private def a25 : Fin 7 → ℤ := f7 19 274 269 266 260 257 252
private def a26 : Fin 7 → ℤ := f7 (-424) (-248) (-253) (-257) (-261) (-286) (-269)
private def b22 : Fin 7 → ℤ := f7 1003 859 442 197 757 869 1018
private def b23 : Fin 7 → ℤ := f7 (-1117) (-750) (-762) (-746) (-757) (-741) (-1126)
private def b24 : Fin 7 → ℤ := f7 16 5 21 10 25 14 30
private def b25 : Fin 7 → ℤ := f7 (-60) (-44) (-56) (-40) (-51) (-35) (-46)
private def b26 : Fin 7 → ℤ := f7 19 35 24 40 29 44 33
private def a27 : Fin 7 → ℤ := f7 (-1369) (-1337) (-1385) (-1363) (-1385) (-1352) (-1331)
private def a28 : Fin 7 → ℤ := f7 (-87) (-54) (-102) (-81) (-105) (-70) (-48)
private def a29 : Fin 7 → ℤ := f7 (-192) 48 (-68) 22 54 33 54
private def b27 : Fin 7 → ℤ := f7 32 16 0 3 0 40 23
private def b28 : Fin 7 → ℤ := f7 33 16 0 3 0 40 24
private def b29 : Fin 7 → ℤ := f7 (-40) (-43) (-40) (-56) (-107) (-33) (-36)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a23 (xIdx s) + b23 (yIdx s)
  | 6 => a14 (xIdx s) + a19 (xIdx s) + b14 (yIdx s) + b19 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a24 (xIdx s) + b24 (yIdx s)
  | 10 => m3 s
  | 12 => a27 (xIdx s) + b27 (yIdx s)
  | 13 => m4 s + a15 (xIdx s) + a18 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | 14 => a2 (xIdx s) + a8 (xIdx s) + a22 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b22 (yIdx s)
  | 15 => m5 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a25 (xIdx s) + b25 (yIdx s)
  | 25 => a28 (xIdx s) + b28 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m6 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m8 s
  | 34 => a16 (xIdx s) + a20 (xIdx s) + a26 (xIdx s) + b16 (yIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | 37 => m10 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a29 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b29 (yIdx s)
  | 45 => m12 s
  | 48 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 14 && s.val == 45)) && (!(i.val == 14 && s.val == 46)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 4 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -371 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -1326 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 6 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 831 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-16), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 6 * s ^ 2), (2, a7, (-12), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 87 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 1 * s ^ 2), (7, a12, 0, fun s => 4 * s ^ 2), (3, a13, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 7 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-6), fun _ => 0), (13, a15, 0, fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 1 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 34 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a18, 0, fun _ => 0), (6, a19, (-6), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 2 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a22, (-8), fun s => 8 * s ^ 2), (4, a23, 0, fun _ => 0), (9, a24, 0, fun _ => 0), (24, a25, 0, fun _ => 0), (34, a26, 0, fun s => 4 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -786 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a27, 0, fun _ => 0), (25, a28, 0, fun _ => 0), (38, a29, 0, fun s => 12 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1384 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -1436 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 6 * s ^ 2), (2, b7, 0, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -853 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 1 * s ^ 2), (7, b12, 2, fun s => 4 * s ^ 2), (3, b13, 8, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -371 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, (-4), fun _ => 0), (13, b15, 0, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1312 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b18, (-8), fun _ => 0), (6, b19, 4, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b22, 0, fun s => 8 * s ^ 2), (4, b23, 0, fun _ => 0), (9, b24, 0, fun _ => 0), (24, b25, 0, fun _ => 0), (34, b26, 0, fun s => 4 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b27, 0, fun _ => 0), (25, b28, 0, fun _ => 0), (38, b29, 0, fun s => 12 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 124770 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 110900 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_14_45 : q 14 ≠ 45) (hne_14_46 : q 14 ≠ 46) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 14 && (q i).val == 45)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 45) = false := beq_false_of_ne (fun e => hne_14_45 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 14 && (q i).val == 46)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 46) = false := beq_false_of_ne (fun e => hne_14_46 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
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
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 235670 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -371 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1326 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 831 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -64 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (6 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 87 := by
    convert chainVal_zero_le_dpList xq sx1 87 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx2 7 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList xq sx3 34 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (2 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a22 (xq 14) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ -786 := by
    convert chainVal_zero_le_dpList xq sx5 (-786) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -1384 := by
    convert chainVal_zero_le_dpList xq sx6 (-1384) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ -1436 := by
    convert chainVal_zero_le_dpList yq sy0 (-1436) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (6 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2) ≤ -853 := by
    convert chainVal_zero_le_dpList yq sy1 (-853) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2) ≤ -371 := by
    convert chainVal_zero_le_dpList yq sy2 (-371) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 34) + b17 (yq 48)) - (0) ≤ -1312 := by
    convert chainVal_zero_le_dpList yq sy3 (-1312) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (4 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b22 (yq 14) + b23 (yq 4) + b24 (yq 9) + b25 (yq 24) + b26 (yq 34)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 14) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34)) + (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 14) + b23 (yq 4) + b24 (yq 9) + b25 (yq 24) + b26 (yq 34)) + (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a23 (xq 4) + b23 (yq 4)) + 0 + (a14 (xq 6) + a19 (xq 6) + b14 (yq 6) + b19 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a24 (xq 9) + b24 (yq 9)) + (m3 (q 10)) + 0 + (a27 (xq 12) + b27 (yq 12)) + (m4 (q 13) + a15 (xq 13) + a18 (xq 13) + b15 (yq 13) + b18 (yq 13)) + (a2 (xq 14) + a8 (xq 14) + a22 (xq 14) + b2 (yq 14) + b8 (yq 14) + b22 (yq 14)) + (m5 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a25 (xq 24) + b25 (yq 24)) + (a28 (xq 25) + b28 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m8 (q 33)) + (a16 (xq 34) + a20 (xq 34) + a26 (xq 34) + b16 (yq 34) + b20 (yq 34) + b26 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a29 (xq 38) + b4 (yq 38) + b9 (yq 38) + b29 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a17 (xq 48) + a21 (xq 48) + b17 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 6 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2 + 1 * Sx q 7 ^ 2 + 2 * Sx q 7 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 6 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2 + 4 * Sy q 7 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 136 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L8


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 hn_14_44
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
  have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
  have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
  have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
  have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
  have hq27 : q 27 = 2 := Fin.ext (by simp [hq, h27])
  have hq43 : q 43 = 41 := Fin.ext (by simp [hq, h43])
  have hq21 : q 21 = 14 := Fin.ext (by simp [hq, h21])
  have hq_32_3 : q 32 = 3 := Fin.ext (by simp [hq, he_32_3])
  have hq_5_4 : q 5 = 4 := Fin.ext (by simp [hq, he_5_4])
  have hne_14_44 : q 14 ≠ 44 := fun e => hn_14_44 (by
    have hv : 7 * (g 14).1.val + (g 14).2.val = 44 := congrArg Fin.val e
    have hlt := (g 14).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_34_44 : q 34 = 44
  · by_cases heq_14_46 : q 14 = 46
    · exact L0.bound q hq_5_4 hq11 heq_14_46 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_44 hq35 hq39 hq41 hq43 hq44 hq47
    ·
      by_cases heq_14_45 : q 14 = 45
      · exact L1.bound q hq_5_4 hq11 heq_14_45 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_44 hq35 hq39 hq41 hq43 hq44 hq47
      · exact L2.bound q hq_5_4 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_44 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 heq_14_45 heq_14_46
  ·
    by_cases heq_34_21 : q 34 = 21
    · exact L3.bound q hq_5_4 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_21 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44
    · by_cases heq_14_46 : q 14 = 46
      · by_cases heq_13_20 : q 13 = 20
        · exact L4.bound q hq_5_4 hq11 heq_13_20 heq_14_46 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_21 heq_34_44
        ·
          by_cases heq_13_34 : q 13 = 34
          · exact L5.bound q hq_5_4 hq11 heq_13_34 heq_14_46 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_21 heq_34_44
          · exact L6.bound q hq_5_4 hq11 heq_14_46 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_13_20 heq_13_34 heq_34_21 heq_34_44
      ·
        by_cases heq_14_45 : q 14 = 45
        · exact L7.bound q hq_5_4 hq11 heq_14_45 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_21 heq_34_44
        · exact L8.bound q hq_5_4 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 heq_14_45 heq_14_46 heq_34_21 heq_34_44

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1.solve
