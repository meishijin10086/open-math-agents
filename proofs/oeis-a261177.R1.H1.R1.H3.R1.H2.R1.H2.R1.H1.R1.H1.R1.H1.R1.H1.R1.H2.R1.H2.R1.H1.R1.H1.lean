import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: closes 7x7 Delacorte subcase via 6 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 58719 61791 63639 0 63429 0 66578) (f7 145184 1 1 64787 133952 0 76608) (f7 0 0 62048 135616 72364 137280 122304) (f7 85120 59444 231552 64057 71053 144182 100480) (f7 58719 163904 58719 1 78477 70316 81280) (f7 233856 58719 62559 74490 157248 58719 236160) (f7 58719 130624 142272 76260 58719 259200 73107)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 (-9216) (-1216) 0 0) (f7 0 (-15987) (-36127) (-42335) (-36972) (-16356) 0) (f7 0 (-35922) (-52447) (-55583) (-52447) (-36972) 269) (f7 (-8090) (-41362) (-55583) (-58719) (-55583) (-42335) 0) (f7 38 (-35871) (-52447) (-55583) (-52447) (-36716) 0) (f7 0 (-15859) (-35871) (-42079) (-36716) (-16704) 0) (f7 0 0 77 (-8192) 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4946) 4992 0 0) (f7 0 (-3999) 0 0 3072 0 0) (f7 0 (-1536) (-1152) (-5171) 0 (-486) 0) (f7 (-3123) (-1920) (-1536) (-435) 0 2637 0) (f7 (-2739) (-1587) (-1920) (-819) (-2483) (-742) 0) (f7 0 (-3507) (-1587) (-435) (-742) 0 0) (f7 0 0 (-2739) (-819) 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2688) 0 0 0) (f7 0 (-10527) (-7859) (-3840) (-7014) (-10159) 0) (f7 0 (-8064) (-9011) (-5760) (-9011) (-2688) 0) (f7 (-12601) (-8448) (-11699) (-14387) (-5760) (-7475) 0) (f7 (-9216) (-8115) (-8448) (-11699) (-6144) (-7270) 0) (f7 0 (-8499) (-8115) (-6963) (-5760) (-9810) 0) (f7 0 0 (-8499) (-7347) (-5427) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 694 888 0 0) (f7 0 200 (-82) (-276) (-82) 112 0) (f7 0 (-82) (-664) (-858) (-5807) (-82) (-276)) (f7 694 (-276) (-858) (-12372) (-858) (-276) 0) (f7 (-1620) (-470) (-4376) (-9695) (-5551) (-82) 0) (f7 0 388 (-82) (-276) (-82) 776 0) (f7 0 0 0 (-194) 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 1552 1358 0 0) (f7 0 1358 776 582 776 970 0) (f7 0 183 194 0 194 776 582) (f7 1552 582 0 (-194) 0 582 0) (f7 1747 776 194 0 194 776 0) (f7 0 1246 776 582 776 1634 0) (f7 0 0 858 664 470 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 88678 90470 0 0) (f7 0 84326 85094 86374 88166 90470 0) (f7 0 82534 83302 84582 86374 88678 91494) (f7 80998 81254 82022 83302 85094 87398 0) (f7 80230 80486 81254 82534 84326 86630 0) (f7 0 80230 80998 82278 84070 86374 0) (f7 0 0 81254 82534 84326 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-179) (-819) 0 0) (f7 0 (-819) (-179) 1741 1101 179 0) (f7 0 0 461 1101 (-947) 819 179) (f7 (-5433) (-640) 0 (-640) 0 1050 0) (f7 (-7865) (-435) (-640) (-435) (-230) 410 0) (f7 0 205 (-435) 205 410 1050 0) (f7 0 0 (-7903) 845 (-7826) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-845) (-205) 0 0) (f7 0 (-1050) (-410) (-205) 0 (-205) 0) (f7 0 (-1690) (-10798) 0 (-640) 0 640) (f7 (-819) (-1459) (-15278) (-19758) (-1101) (-5038) 0) (f7 (-179) (-1101) (-1741) (-2381) (-10414) 0 0) (f7 0 (-461) (-1101) (-5166) (-1101) 819 0) (f7 0 0 819 179 819 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 0) (f7 9216 6656 5120 4608 5120 6656 0) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 6448 4960 0 0) (f7 0 9920 6448 3968 2480 1984 0) (f7 0 7440 (-19918) (-25994) (-19994) (-7806) 992) (f7 9424 5952 (-24842) 1984 496 0 0) (f7 8928 5456 2976 1488 992 496 0) (f7 0 5952 (-6436) 1984 (-5668) 1984 0) (f7 0 0 2976 2480 2976 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 5952 4464 0 0) (f7 0 1734 (-6328) 3472 1984 1488 0) (f7 0 (-8737) (-20414) 1984 (-20490) (-8302) 496) (f7 1946 (-11358) 2976 (-31415) 0 (-496) 0) (f7 8432 (-7457) (-19082) (-25159) (-19159) 0 0) (f7 0 5456 (-6932) (-9937) 992 1488 0) (f7 0 0 2480 1984 2480 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6175) (-8991) 0 0) (f7 0 (-1024) 0 1024 845 697 0) (f7 0 (-205) 819 1843 1869 845 (-10476)) (f7 (-7302) 768 1792 (-3328) (-1280) 1024 0) (f7 (-10246) (-256) 768 (-1280) 1613 794 0) (f7 0 (-4716) (-256) 768 589 (-230) 0) (f7 0 0 (-1280) (-7199) (-10207) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 256 1280 0 0) (f7 0 230 (-589) (-768) 256 1280 0) (f7 0 (-794) (-4429) (-589) (-768) 256 1280) (f7 0 (-1024) (-8013) (-819) (-8013) (-768) 0) (f7 179 (-845) (-4429) (-8013) (-819) 205 0) (f7 0 (-697) (-845) (-1024) 0 1024 0) (f7 0 0 (-3193) 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9037) (-7265) 0 0) (f7 0 (-10189) (-9037) (-7885) (-8192) (-9344) 0) (f7 0 (-9242) (-8090) (-11341) (-9037) (-8192) (-18233)) (f7 (-9293) (-8141) (-6989) (-3533) (-6989) (-8141) 0) (f7 (-10445) (-9293) (-8141) (-11341) (-7296) (-8243) 0) (f7 0 (-12985) (-9293) (-8525) (-8448) (-9395) 0) (f7 0 0 (-8525) (-9677) (-17964) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 9677 8525 0 0) (f7 0 9395 8448 8141 9293 10445 0) (f7 0 8243 3840 4685 3840 9293 10445) (f7 9293 8141 0 8141 4685 8141 0) (f7 9344 8192 5837 0 5837 9242 0) (f7 0 9344 8192 7885 9037 10189 0) (f7 0 0 7265 8417 10189 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 6060 5881 0 0) (f7 0 5036 6444 7468 7289 5881 0) (f7 0 6444 4908 10304 4908 7289 6802) (f7 2214 5727 7135 8441 2092 7570 0) (f7 5384 6792 4908 2092 8441 7033 0) (f7 0 5384 6792 6444 7033 4877 0) (f7 0 0 0 2317 77 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 348 0 0 0) (f7 0 (-241) (-2693) (-1060) (-1408) 0 0) (f7 0 (-1649) (-8837) (-1649) (-8837) (-1408) 0) (f7 (-778) (-2186) (-13189) (-17541) (-13189) (-343) 0) (f7 (-1418) (-1905) (-8837) (-13189) (-3512) (-1060) 0) (f7 0 (-497) (-2949) (-3512) (-2104) 348 0) (f7 0 0 (-497) (-676) 348 0 0)
private def a0 : Fin 7 → ℤ := f7 128 36 (-1101) 67 189 384 650
private def a1 : Fin 7 → ℤ := f7 0 (-128) (-256) (-384) (-512) (-640) (-768)
private def a2 : Fin 7 → ℤ := f7 72540 72412 72284 72156 72028 71900 71772
private def a3 : Fin 7 → ℤ := f7 768 640 512 384 256 (-2048) 0
private def a4 : Fin 7 → ℤ := f7 (-71772) (-71900) (-72028) (-73201) (-72284) (-72412) (-72540)
private def a5 : Fin 7 → ℤ := f7 384 256 128 0 (-128) (-256) (-384)
private def a6 : Fin 7 → ℤ := f7 896 768 640 512 384 256 128
private def b0 : Fin 7 → ℤ := f7 81600 80448 79552 78912 78528 78400 78528
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-1239) 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 (-585) 0 0 0 0 (-1351)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-259) 551 178 (-1241) 178 747 374
private def a8 : Fin 7 → ℤ := f7 (-570) 0 (-374) (-747) (-374) 196 (-178)
private def a9 : Fin 7 → ℤ := f7 (-184) (-184) (-184) (-184) (-184) (-184) (-184)
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 416 (-345) 64 176 0 112 (-64)
private def b8 : Fin 7 → ℤ := f7 240 64 (-112) 0 (-176) (-64) (-240)
private def b9 : Fin 7 → ℤ := f7 224 128 0 0 (-128) 0 (-128)
private def b10 : Fin 7 → ℤ := f7 128 0 0 (-128) 0 (-128) (-256)
private def b11 : Fin 7 → ℤ := f7 (-480) (-608) (-480) (-608) (-736) (-864) (-992)
private def b12 : Fin 7 → ℤ := f7 128 256 128 0 0 (-128) (-224)
private def b13 : Fin 7 → ℤ := f7 480 352 224 224 96 224 96
private def a14 : Fin 7 → ℤ := f7 272 (-348) 2218 998 886 0 1040
private def a15 : Fin 7 → ℤ := f7 (-1638) (-2259) 307 (-912) (-1024) (-1910) (-870)
private def a16 : Fin 7 → ℤ := f7 (-26) 358 (-256) (-947) (-1331) (-947) (-1050)
private def a17 : Fin 7 → ℤ := f7 0 (-128) 0 (-128) (-51) 77 461
private def b14 : Fin 7 → ℤ := f7 88170 84147 88707 88640 88784 88960 89322
private def b15 : Fin 7 → ℤ := f7 90576 90752 91114 91046 91190 91366 91728
private def b16 : Fin 7 → ℤ := f7 (-66450) (-66322) (-66374) (-66246) (-66502) (-65580) (-65708)
private def b17 : Fin 7 → ℤ := f7 66578 66962 67346 67986 68140 68012 67372
private def a18 : Fin 7 → ℤ := f7 89286 89542 89363 89619 89440 89696 89952
private def a19 : Fin 7 → ℤ := f7 77 333 77 0 (-179) 77 333
private def a20 : Fin 7 → ℤ := f7 (-666) (-845) (-589) (-333) (-77) (-256) (-333)
private def a21 : Fin 7 → ℤ := f7 (-1024) 256 0 (-77) (-256) 0 (-179)
private def b18 : Fin 7 → ℤ := f7 (-845) (-589) (-333) (-448) 0 (-1984) (-3405)
private def b19 : Fin 7 → ℤ := f7 (-256) 0 77 333 410 666 (-755)
private def b20 : Fin 7 → ℤ := f7 (-192) (-115) (-998) (-2010) (-3994) (-5414) (-5158)
private def b21 : Fin 7 → ℤ := f7 (-5082) (-730) (-474) (-218) (-141) 115 (-653)
private def a22 : Fin 7 → ℤ := f7 64249 64198 63455 63378 63327 64070 57254
private def a23 : Fin 7 → ℤ := f7 922 870 128 51 0 742 0
private def a24 : Fin 7 → ℤ := f7 870 307 742 0 (-51) 691 614
private def b22 : Fin 7 → ℤ := f7 (-230) (-256) 0 (-102) 0 717 691
private def b23 : Fin 7 → ℤ := f7 (-230) (-128) (-230) 26 0 717 742
private def b24 : Fin 7 → ℤ := f7 0 (-26) 0 128 179 947 (-1357)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => m0 s
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => m5 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 15 => m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a24 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 45 => m15 s
  | 48 => m1 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 27 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 34 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 96 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ -10419 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 603 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 79974 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 160 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -640 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 124 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2480 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 5384 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 8 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 138 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 47 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 7 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 4 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a18, (-8), fun _ => 0), (4, a19, 2, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun s => 64 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 89952 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 192 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 64941 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 78400 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 4 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -16 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 4 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 180624 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b18, 0, fun _ => 0), (4, b19, 6, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun s => 64 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -333 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 192 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 717 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4212257 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -1041353 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3170904 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_7 : (m0 (q 6) + m1 (q 48)) - 96 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ -10419 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 603 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 79974 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -640 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 124 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2480 := by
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
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 5384 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (8 * Sx q 6 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 138 := by
    convert chainVal_zero_le_dpList xq sx0 138 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (47 * Sx q 9 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx1 7 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (4 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 14) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24)) - (64 * Sx q 5 ^ 2) ≤ 89952 := by
    convert chainVal_zero_le_dpList xq sx3 89952 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7]; ring
  have hcx_4 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 64941 := by
    convert chainVal_zero_le_dpList xq sx4 64941 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 78400 := by
    convert chainVal_zero_le_dpList yq sy0 78400 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (4 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList yq sy1 (-16) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (4 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 180624 := by
    convert chainVal_zero_le_dpList yq sy2 180624 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24)) - (64 * Sy q 5 ^ 2) ≤ -333 := by
    convert chainVal_zero_le_dpList yq sy3 (-333) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; ring
  have hcy_4 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 717 := by
    convert chainVal_zero_le_dpList yq sy4 717 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 6) + m1 (q 48)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 14) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (m0 (q 6)) + (a16 (xq 7) + b16 (yq 7)) + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (m5 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a18 (xq 14) + b3 (yq 14) + b11 (yq 14) + b18 (yq 14)) + (m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + 0 + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a24 (xq 38) + b6 (yq 38) + b13 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (m1 (q 48)) = _; abel
  have hbud : (96 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 124 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 32 * Sx q 3 ^ 2 + 47 * Sx q 9 ^ 2 + 4 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 4 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 4 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 2432 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 6), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_7, h2d_9, h2d_10, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 2856 3240 0 3790 0 0 3640) (f7 5535 1 1 3688 16744 0 9576) (f7 0 1 3288 16952 3486 17160 15288) (f7 10640 3880 28944 3453 0 8823 12560) (f7 2856 20488 2856 7134 0 4286 10160) (f7 29232 2856 4445 9553 19656 2856 29520) (f7 2856 16328 17784 4782 2856 32400 3592)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 3291 4307 0 0) (f7 0 2371 (-133) (-861) (-85) 2472 0) (f7 0 (-133) (-2072) (-2464) (-2072) 0 4344) (f7 3296 (-824) (-2464) (-2856) (-2464) (-680) 0) (f7 0 (-101) (-2072) (-2464) (-2072) 0 4387) (f7 0 2477 (-48) (-728) 0 2504 0) (f7 0 0 4445 3477 4611 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 432 384 0 0) (f7 0 576 133 192 85 0 0) (f7 0 133 (-112) 48 0 0 (-144)) (f7 432 96 0 0 (-448) (-48) 0) (f7 0 144 0 (-448) (-112) 0 (-747)) (f7 0 96 48 0 0 (-240) 0) (f7 0 0 (-48) (-192) (-240) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 480 432 0 0) (f7 0 624 384 240 192 (-240) 0) (f7 0 181 (-64) (-400) (-64) 48 0) (f7 (-336) 144 (-400) 48 0 0 0) (f7 0 192 48 (-400) 48 48 (-699)) (f7 0 240 96 48 48 (-192) 0) (f7 0 0 (-757) (-517) (-192) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 139 116 0 0) (f7 0 177 (-40) 23 0 (-39) 0) (f7 0 61 (-55) (-1264) (-55) (-77) (-68)) (f7 99 23 (-93) (-132) (-93) (-116) 0) (f7 0 27 (-55) (-93) (-55) (-77) (-68)) (f7 0 65 (-16) (-55) (-16) 39 0) (f7 0 0 (-12) (-16) (-156) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 309 209 0 0) (f7 0 271 155 116 93 55 0) (f7 0 155 39 0 39 16 12) (f7 261 116 (-1141) (-39) (-1019) 55 0) (f7 0 107 (-633) 0 39 93 12) (f7 0 145 107 116 93 132 0) (f7 0 0 68 77 39 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 9797 10021 0 0) (f7 0 9253 9349 9509 9733 10021 0) (f7 0 9029 9125 9285 9509 9797 10149) (f7 8837 8869 8965 9125 9349 9637 0) (f7 0 8773 8869 9029 9253 9541 9893) (f7 0 8741 8837 8997 9221 9509 0) (f7 0 0 8869 9029 9253 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-203) (-283) 0 0) (f7 0 (-75) 5 21 (-43) (-123) 0) (f7 0 5 21 (-59) (-123) (-128) (-208)) (f7 (-96) (-16) (-59) (-832) (-512) (-48) 0) (f7 0 (-27) 0 (-80) (-160) (-128) (-955)) (f7 0 0 (-80) 0 (-80) (-496) 0) (f7 0 0 (-1013) 80 (-1179) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 5261 5341 0 0) (f7 0 5389 5421 5341 5261 5288 0) (f7 0 5309 5389 5400 4029 5277 5357) (f7 5469 5389 5384 5320 3485 5256 0) (f7 0 5384 5304 3535 4095 5336 5416) (f7 0 5464 5384 4724 5336 5416 0) (f7 0 0 5624 5544 5576 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 592 247 0 0) (f7 0 212 (-832) (-1164) 197 148 0) (f7 0 592 (-2735) 197 49 0 49) (f7 656 409 (-3285) (-3953) (-3120) (-49) 0) (f7 0 261 113 (-3360) (-2527) 0 49) (f7 0 4 64 15 0 15 0) (f7 0 0 113 64 113 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 543 395 0 0) (f7 0 163 543 296 148 99 0) (f7 0 (-1175) 395 (-3409) 0 (-49) 0) (f7 607 360 212 99 (-49) (-99) 0) (f7 0 (-1164) (-2741) (-3367) 0 (-49) 0) (f7 0 (-45) (-1068) (-35) 15 64 0) (f7 0 0 64 15 64 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 37 (-1115) 0 0) (f7 0 (-475) 85 165 37 (-91) 0) (f7 0 85 213 208 80 (-48) (-1152)) (f7 85 181 256 128 0 80 0) (f7 0 53 128 0 80 (-48) 80) (f7 0 37 0 32 (-48) (-64) 0) (f7 0 0 (-128) (-96) 32 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 96 128 0 0) (f7 0 64 48 (-32) 0 (-37) 0) (f7 0 48 (-533) 0 (-128) (-53) (-229)) (f7 48 (-80) (-981) (-1429) (-981) (-181) 0) (f7 0 48 (-80) (-981) (-533) (-85) 43) (f7 0 91 (-37) (-165) (-85) (-69) 0) (f7 0 0 91 (-203) (-496) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-992) 0 0) (f7 0 (-96) 48 144 0 (-144) 0) (f7 0 48 192 288 59 (-85) (-1029)) (f7 (-661) 192 (-341) (-629) (-341) 0 0) (f7 0 48 107 (-37) (-53) (-85) (-1072)) (f7 0 (-523) (-37) (-37) (-85) (-549) 0) (f7 0 0 (-1131) (-181) (-37) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 144 (-32) 0 0) (f7 0 192 48 0 0 59 0) (f7 0 48 (-629) 0 (-629) (-85) 59) (f7 107 (-133) (-37) (-1589) (-1109) (-277) 0) (f7 0 48 (-629) (-1109) (-629) (-85) 59) (f7 0 107 (-37) (-181) (-85) 59 0) (f7 0 0 107 (-37) (-336) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-165) (-229) 0 0) (f7 0 (-299) (-27) 11 (-53) (-229) 0) (f7 0 (-27) (-320) 101 16 (-160) (-784)) (f7 (-480) 117 453 (-1024) (-672) (-171) 0) (f7 0 (-59) (-320) 0 (-320) (-160) (-827)) (f7 0 (-235) (-96) (-176) (-160) (-336) 0) (f7 0 0 (-885) (-352) (-176) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 352 272 0 0) (f7 0 336 32 176 96 235 0) (f7 0 160 (-837) (-1381) (-837) (-101) 235) (f7 347 (-213) (-1381) (-1925) (-1381) (-277) 0) (f7 0 160 (-837) (-101) (-837) (-101) 203) (f7 0 229 53 (-11) 27 203 0) (f7 0 0 229 165 203 0 0)
private def a0 : Fin 7 → ℤ := f7 0 8 32 72 43 200 288
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 (-27) 0
private def a2 : Fin 7 → ℤ := f7 4452 4452 4452 4452 4452 4452 4452
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-4452) (-4452) (-4452) (-4452) (-4452) (-4452) (-4452)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 400 256 144 64 16 (-45) 16
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 (-45) 0
private def b2 : Fin 7 → ℤ := f7 93 93 48 93 0 93 93
private def b3 : Fin 7 → ℤ := f7 (-216) (-216) (-216) (-216) (-216) (-216) (-216)
private def b4 : Fin 7 → ℤ := f7 123 123 123 123 0 123 123
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1 109 55 24 12 0 (-31)
private def a8 : Fin 7 → ℤ := f7 128 84 43 12 0 (-12) (-56)
private def a9 : Fin 7 → ℤ := f7 2557 3469 3437 3416 3384 3363 3331
private def a10 : Fin 7 → ℤ := f7 0 (-32) (-53) (-85) (-107) (-139) (-160)
private def a11 : Fin 7 → ℤ := f7 (-3225) (-3271) (-3279) (-3324) (-3370) (-3353) (-3375)
private def a12 : Fin 7 → ℤ := f7 32 0 (-21) (-53) (-87) (-108) (-142)
private def a13 : Fin 7 → ℤ := f7 16 (-16) (-32) (-16) (-48) (-69) (-103)
private def b7 : Fin 7 → ℤ := f7 28 16 4 16 4 16 4
private def b8 : Fin 7 → ℤ := f7 12 0 (-12) 0 (-12) 0 (-12)
private def b9 : Fin 7 → ℤ := f7 (-16) 0 (-16) (-16) (-16) (-16) (-16)
private def b10 : Fin 7 → ℤ := f7 5093 5141 5341 5357 5357 5341 5341
private def b11 : Fin 7 → ℤ := f7 (-5373) (-5373) (-5373) (-5373) (-5357) (-5373) (-5373)
private def b12 : Fin 7 → ℤ := f7 0 (-16) (-32) (-16) 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 (-16) (-76) (-16) (-16) 0 0
private def a14 : Fin 7 → ℤ := f7 7047 6600 6961 6744 6919 6701 6876
private def a15 : Fin 7 → ℤ := f7 128 (-319) 43 (-489) 0 (-217) (-43)
private def a16 : Fin 7 → ℤ := f7 137 25 (-23) (-17) (-65) (-60) (-33)
private def a17 : Fin 7 → ℤ := f7 16 64 80 64 48 (-21) (-491)
private def b14 : Fin 7 → ℤ := f7 59 97 165 65 0 60 245
private def b15 : Fin 7 → ℤ := f7 (-107) (-68) 0 (-143) (-165) (-105) 80
private def b16 : Fin 7 → ℤ := f7 (-101) (-187) (-267) (-251) (-139) (-27) 85
private def b17 : Fin 7 → ℤ := f7 64 144 160 208 283 203 155
private def a18 : Fin 7 → ℤ := f7 18807 17975 17271 16695 16247 15927 15735
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-288)
private def b18 : Fin 7 → ℤ := f7 768 352 64 (-96) (-117) (-21) 203
private def b19 : Fin 7 → ℤ := f7 2824 3773 3677 3581 3485 3400 3304
private def b20 : Fin 7 → ℤ := f7 (-3133) (-3219) (-3315) (-3475) (-3864) (-4013) (-3816)
private def b21 : Fin 7 → ℤ := f7 224 320 224 128 32 (-53) (-597)
private def a22 : Fin 7 → ℤ := f7 3482 3532 3455 3439 3432 3425 3405
private def a23 : Fin 7 → ℤ := f7 4529 4522 4446 4429 4422 4472 4396
private def a24 : Fin 7 → ℤ := f7 (-4499) (-4543) (-4522) (-4598) (-4549) (-4556) (-4572)
private def b22 : Fin 7 → ℤ := f7 144 105 77 50 0 21 (-28)
private def b23 : Fin 7 → ℤ := f7 123 83 56 28 (-21) 0 (-50)
private def b24 : Fin 7 → ℤ := f7 190 140 113 85 0 57 18
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => m0 s
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => m5 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m10 s
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a24 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 45 => m14 s
  | 48 => m1 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 27 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 28 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 12 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 9 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 24 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 8709 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 20 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 5261 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 12 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 32 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -37 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 2 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 2 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 2 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 3 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 6943 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a18, (-8), fun s => 16 * s ^ 2), (4, a19, 2, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun s => 8 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 15671 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3406 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 4 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 3 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 84 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b18, 0, fun s => 16 * s ^ 2), (4, b19, (-6), fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 24 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 191 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 400042 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 17389 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 28) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 417431 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_7 : (m0 (q 6) + m1 (q 48)) - 12 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (-4 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_28, Xf_42, Yf_27, Yf_5, Yf_2, Yf_28, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 24 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 8709 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 5261 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 32 := by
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
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -37 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (2 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (2 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx1 2 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 6943 := by
    convert chainVal_zero_le_dpList xq sx2 6943 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 14) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 15671 := by
    convert chainVal_zero_le_dpList xq sx3 15671 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_28, Xf_1, Xf_7]; ring
  have hcx_4 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 3406 := by
    convert chainVal_zero_le_dpList xq sx4 3406 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (4 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 84 := by
    convert chainVal_zero_le_dpList yq sy2 84 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_28, Yf_1, Yf_7]; ring
  have hcy_4 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 191 := by
    convert chainVal_zero_le_dpList yq sy4 191 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 6) + m1 (q 48)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 14) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (m0 (q 6)) + (a16 (xq 7) + b16 (yq 7)) + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (m5 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + (a3 (xq 14) + a11 (xq 14) + a18 (xq 14) + b3 (yq 14) + b11 (yq 14) + b18 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m10 (q 33)) + 0 + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a24 (xq 38) + b6 (yq 38) + b13 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (m1 (q 48)) = _; abel
  have hbud : (12 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 6 ^ 2 + 2 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 6 ^ 2 + 1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 304 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 6), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_7, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 175717 200293 206323 236914 1 0 0) (f7 335591 1 640000 222234 1071616 0 612864) (f7 721920 0 209408 1084928 216592 1098240 978432) (f7 680960 230426 1852416 217600 281241 209494 803840) (f7 175717 1311232 175717 369253 327831 259685 363433) (f7 1870848 175717 272982 314194 1257984 175717 1889280) (f7 175717 1044992 1138176 309311 175717 2073600 228965)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 220811 285346 0 0) (f7 0 167534 4096 (-45568) 0 162802 0) (f7 0 6144 (-125541) (-150629) (-125541) 0 283650) (f7 229287 (-39962) (-150629) (-175717) (-150629) (-43606) 0) (f7 0 7067 (-125541) (-150629) (-125541) 1009 283650) (f7 0 166311 7067 (-42212) 2971 162215 0) (f7 0 0 0 231736 299690 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 4096 1024 0 0) (f7 0 17408 10240 5120 2048 1024 0) (f7 0 20480 13312 8192 5120 4096 5120) (f7 34816 25600 18432 13312 10240 9216 0) (f7 0 32768 25600 20480 17408 16384 17408) (f7 0 41984 34816 29696 26624 25600 0) (f7 0 0 0 40960 37888 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 12502 9615 0 0) (f7 0 (-1692) 3509 622 954 3841 0) (f7 0 3509 (-5152) (-8039) (-5152) 954 (-255)) (f7 11548 622 (-70570) (-10926) (-8039) (-1933) 0) (f7 0 0 (-5152) (-78065) (-5152) 954 (-255)) (f7 0 2887 0 (-2887) 0 8661 0) (f7 0 0 0 (-4096) (-1209) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 91237 88350 0 0) (f7 0 90028 81367 78480 79689 82576 0) (f7 0 69146 30535 69818 72706 79689 78480) (f7 90283 78480 0 66931 69818 78480 0) (f7 0 78735 32213 69818 72706 81367 78480) (f7 0 81622 78735 77526 80413 86519 0) (f7 0 0 0 74639 77526 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9754) (-4634) 0 0) (f7 0 (-3610) 1510 5606 5606 486 0) (f7 0 1510 13899 29259 13899 5606 486) (f7 (-5120) 0 0 0 8779 3659 0) (f7 0 (-1024) 3659 8779 (-5557) 4597 0) (f7 0 3659 (-1461) 3659 14837 9717 0) (f7 0 0 0 8779 24139 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-13899) 1461 0 0) (f7 0 (-4597) (-9717) (-38765) (-3659) 1024 0) (f7 0 (-3659) (-64912) (-118536) (-81590) (-21006) 5120) (f7 (-486) (-8779) (-24139) (-29259) (-24139) (-8779) 0) (f7 0 (-3659) (-19019) (-24139) (-19019) (-3659) 8730) (f7 0 4634 (-3659) (-8779) (-3659) 8730 0) (f7 0 0 0 14874 18970 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 54085 42234 0 0) (f7 0 26956 (-34662) (-66260) (-39924) 18533 0) (f7 0 47403 (-155381) (-211555) 10632 6682 10632) (f7 47403 27652 (-201315) 3950 (-210673) 2732 0) (f7 0 (-62933) 3950 0 (-3950) (-70030) 10632) (f7 0 11851 (-62051) (-94035) 0 2732 0) (f7 0 0 0 0 3950 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 116136 104285 0 0) (f7 0 64589 116136 96385 (-2291) 80584 0) (f7 0 41 97603 84534 (-102688) 68733 72684) (f7 109454 7208 (-107181) (-163355) 68733 64783 0) (f7 0 77852 66002 (-149504) 66002 (-7979) 72684) (f7 0 73902 0 58101 62051 72684 0) (f7 0 0 0 62051 66002 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-56971) 6144 0 0) (f7 0 (-45166) (-6144) 2048 (-2048) (-40434) 0) (f7 0 (-8192) 0 10240 6144 (-2048) 6144) (f7 (-8192) (-923) 7269 (-33691) 11365 3173 0) (f7 0 (-9115) (-923) (-5019) 3173 (-3057) 5135) (f7 0 (-7593) (-9115) (-923) (-5019) (-11249) 0) (f7 0 0 0 (-9115) (-923) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 9115 17307 0 0) (f7 0 11249 5019 923 9115 7593 0) (f7 0 3057 (-3173) 5019 923 9115 16384) (f7 (-5132) (-3173) (-11365) (-83968) (-55296) 923 0) (f7 0 2048 (-26624) (-55296) (-2048) 8192 16384) (f7 0 10240 2048 (-2048) 6144 14336 0) (f7 0 0 0 2048 14336 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3087) (-66737) 0 0) (f7 0 (-35965) (-3087) 6129 1009 (-31234) 0) (f7 0 (-5135) (-4010) 1009 10225 1009 9213) (f7 (-54199) 3158 (-22442) (-40874) 1009 9213 0) (f7 0 (-6058) 3158 1009 7254 0 (-65041)) (f7 0 (-15274) (-6058) 737 (-1962) (-9216) 0) (f7 0 0 0 (-56647) (-81081) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 8479 15274 0 0) (f7 0 9216 1962 (-4182) 6058 15274 0) (f7 0 0 (-35825) (-66545) (-3158) 6058 15274) (f7 3 (-9213) (-66545) 8207 6058 (-3158) 0) (f7 0 (-1009) (-10225) (-66545) 4010 5135 1449) (f7 0 8207 (-1009) (-7538) 3087 12303 0) (f7 0 0 0 3087 (-14591) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 1910 13174 0 0) (f7 0 (-7706) 3558 13174 7654 (-3610) 0) (f7 0 3558 14822 7654 (-3610) 7654 10726) (f7 (-31169) 0 0 0 7654 10726 0) (f7 0 4145 0 26673 20141 8877 10726) (f7 0 (-15809) 4145 2250 8877 (-2387) 0) (f7 0 0 0 (-9014) (-53956) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 9014 7119 0 0) (f7 0 2387 (-8877) (-15409) (-4145) 7119 0) (f7 0 (-8877) (-63962) (-98778) (-63962) (-9791) 6080) (f7 538 (-10726) (-98778) (-133594) (-98778) 0 0) (f7 0 (-7654) 3610 (-7654) (-63962) (-3558) 7706) (f7 0 3610 (-7654) (-27483) (-3558) 7706 0) (f7 0 0 0 (-1910) 7706 0 0)
private def a0 : Fin 7 → ℤ := f7 333083 332244 331405 330566 329726 328887 328048
private def a1 : Fin 7 → ℤ := f7 4195 3356 839 1678 839 0 (-839)
private def a2 : Fin 7 → ℤ := f7 3356 2517 0 839 0 (-839) (-1678)
private def a3 : Fin 7 → ℤ := f7 839 0 (-839) (-1678) (-2517) (-3356) (-4195)
private def a4 : Fin 7 → ℤ := f7 5873 5034 4195 3356 839 0 (-839)
private def a5 : Fin 7 → ℤ := f7 0 (-839) (-1920) (-2517) (-3356) (-4195) (-6713)
private def b0 : Fin 7 → ℤ := f7 (-284) (-284) (-37271) (-789) (-284) (-284) (-284)
private def b1 : Fin 7 → ℤ := f7 284 284 0 284 284 284 284
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 274618 285696 285326 284956 285326 285696 285326
private def a7 : Fin 7 → ℤ := f7 (-370) 0 (-370) (-740) (-370) 0 (-370)
private def a8 : Fin 7 → ℤ := f7 (-58933) 925 740 925 740 925 740
private def a9 : Fin 7 → ℤ := f7 0 (-185) (-370) (-555) (-370) (-555) (-740)
private def a10 : Fin 7 → ℤ := f7 (-370) (-185) (-370) (-555) (-370) (-555) (-15494)
private def a11 : Fin 7 → ℤ := f7 185 0 (-185) 0 (-185) 0 (-555)
private def b6 : Fin 7 → ℤ := f7 801 601 (-7764) 200 0 (-200) (-400)
private def b7 : Fin 7 → ℤ := f7 786 585 385 185 (-5022) (-215) (-416)
private def b8 : Fin 7 → ℤ := f7 984 599 584 569 300 284 (-77115)
private def b9 : Fin 7 → ℤ := f7 920 651 636 367 352 15 0
private def b10 : Fin 7 → ℤ := f7 15 0 (-17298) (-538) (-621) (-890) (-905)
private def b11 : Fin 7 → ℤ := f7 269 0 (-336) (-284) (-621) (-636) (-905)
private def a12 : Fin 7 → ℤ := f7 450308 422672 450308 447091 450308 447091 450308
private def a13 : Fin 7 → ℤ := f7 5120 1902 5120 (-30181) 5120 1902 5120
private def a14 : Fin 7 → ℤ := f7 1166 1849 (-10102) 3072 (-10102) 3072 0
private def a15 : Fin 7 → ℤ := f7 (-8192) (-9216) (-8192) (-9216) (-8192) (-12187) (-23451)
private def b12 : Fin 7 → ℤ := f7 (-23537) (-23242) (-20906) (-13884) (-11548) (-10087) (-2190)
private def b13 : Fin 7 → ℤ := f7 (-9653) (-9358) (-7022) 0 2336 3797 11694
private def b14 : Fin 7 → ℤ := f7 (-10382) (-9358) (-7168) 0 2773 3214 10382
private def b15 : Fin 7 → ℤ := f7 142 13454 16526 16526 24718 21646 (-15731)
private def b16 : Fin 7 → ℤ := f7 0 3072 4096 7168 8192 11264 14336
private def b17 : Fin 7 → ℤ := f7 (-11264) (-12288) (-7168) (-4096) (-3072) 0 1024
private def b18 : Fin 7 → ℤ := f7 (-7168) (-4096) (-3072) 0 1024 4096 1024
private def a16 : Fin 7 → ℤ := f7 225792 224768 223744 223258 222821 221797 218847
private def a17 : Fin 7 → ℤ := f7 3974 1024 0 (-1024) (-2048) (-2485) (-2971)
private def a18 : Fin 7 → ℤ := f7 3995 2971 1947 1461 1024 0 (-3072)
private def a19 : Fin 7 → ℤ := f7 (-45894) 2886 838 923 (-171) (-86) (-2134)
private def a20 : Fin 7 → ℤ := f7 1962 2048 0 86 (-1009) (-923) (-2971)
private def a21 : Fin 7 → ℤ := f7 1094 (-7067) 86 (-1962) (-4010) (-2971) (-2886)
private def b19 : Fin 7 → ℤ := f7 214714 216762 214714 216762 214714 216762 206522
private def b20 : Fin 7 → ℤ := f7 (-55293) 0 (-2048) 0 (-2048) 0 (-10240)
private def b21 : Fin 7 → ℤ := f7 18432 8192 2048 0 2048 0 2048
private def a22 : Fin 7 → ℤ := f7 67 3075 0 (-1571) (-3142) (-281) 2727
private def a23 : Fin 7 → ℤ := f7 3142 1571 (-1504) (-3075) (-214) 2794 1223
private def a24 : Fin 7 → ℤ := f7 348 (-3943) (-4298) (-5869) (-2861) 0 (-1571)
private def b22 : Fin 7 → ℤ := f7 214763 215613 215723 216573 215723 220345 219495
private def b23 : Fin 7 → ℤ := f7 (-4732) (-3882) (-3772) (-2922) (-3772) 850 0
private def b24 : Fin 7 → ℤ := f7 3772 2922 3772 3882 4732 7654 8504
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + b16 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m3 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m4 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m8 s
  | 34 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 45 => m12 s
  | 48 => a18 (xIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 28)) && (!(i.val == 34 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 256 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 721 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 75617 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 1280 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 987 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 68763 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 209 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 333086 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 46 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 46 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 285701 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 36 * s ^ 2), (7, a14, 0, fun s => 512 * s ^ 2), (3, a15, 2, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 447106 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-6), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 256 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 221797 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 512 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 46 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 84 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 36 * s ^ 2), (7, b14, 2, fun s => 512 * s ^ 2), (3, b15, 8, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 16 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 768 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b19, (-8), fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 512 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 216762 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 220345 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 26373119 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1069641 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) (hne_34_28 : q 34 ≠ 28) (hne_34_34 : q 34 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 28)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 28) = false := beq_false_of_ne (fun e => hne_34_28 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 27442760 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 721 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 75617 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 1280 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 987 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 68763 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (209 * Sx q 3 ^ 2) ≤ 333086 := by
    convert chainVal_zero_le_dpList xq sx0 333086 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (46 * Sx q 9 ^ 2 + 46 * Sx q 3 ^ 2) ≤ 285701 := by
    convert chainVal_zero_le_dpList xq sx1 285701 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (36 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ 447106 := by
    convert chainVal_zero_le_dpList xq sx2 447106 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_4 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (256 * Sx q 7 ^ 2) ≤ 221797 := by
    convert chainVal_zero_le_dpList xq sx4 221797 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_27, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a19 (xq 4) + a20 (xq 24) + a21 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (46 * Sy q 9 ^ 2 + 84 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (36 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy2 16 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (768 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_27, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 216762 := by
    convert chainVal_zero_le_dpList yq sy5 216762 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 220345 := by
    convert chainVal_zero_le_dpList yq sy6 220345 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 4) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + b16 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m3 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + 0 + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m4 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m8 (q 33)) + (a17 (xq 34) + a21 (xq 34) + b17 (yq 34) + b21 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a24 (xq 38) + b5 (yq 38) + b11 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a18 (xq 48) + b18 (yq 48)) = _; abel
  have hbud : (256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 721 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 1280 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 987 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 209 * Sx q 3 ^ 2 + 46 * Sx q 9 ^ 2 + 46 * Sx q 3 ^ 2 + 36 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 256 * Sx q 7 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 46 * Sy q 9 ^ 2 + 84 * Sy q 3 ^ 2 + 36 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 768 * Sy q 7 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 29696 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-3036) (-2268) (-1) (-765) 1 1 1) (f7 1525 1 16000 (-1381) 33488 1 19152) (f7 22560 1 (-2021) 33904 (-1948) 34320 30576) (f7 21280 (-1061) 57888 (-1600) 1 1 25120) (f7 (-3036) 40976 (-3036) 6190 1764 (-315) 2895) (f7 58464 (-3036) 219 1 39312 (-3036) 59040) (f7 (-3036) 32656 35568 932 (-3036) 64800 (-1299))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 15327 17336 0 0) (f7 0 13692 8588 7123 8502 13537 0) (f7 0 8716 4604 3820 4604 8511 17341) (f7 15578 7232 3820 3036 3820 7142 0) (f7 17427 8739 4604 3820 4604 8535 17223) (f7 0 0 8748 7251 8663 13614 0) (f7 0 0 0 15922 17931 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 128 32 0 0) (f7 0 544 320 160 64 32 0) (f7 0 640 416 256 160 128 160) (f7 1088 800 576 416 320 288 0) (f7 1312 1024 800 640 544 512 544) (f7 0 0 1088 928 832 800 0) (f7 0 0 0 1280 1184 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 256 224 0 0) (f7 0 224 128 (-338) 128 160 0) (f7 0 128 32 0 32 128 160) (f7 192 (-173) 0 (-32) 0 96 0) (f7 160 64 32 0 32 128 288) (f7 0 0 64 (-226) 128 324 0) (f7 0 0 0 192 224 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 228 196 0 0) (f7 0 224 128 96 100 132 0) (f7 0 128 (-1126) 0 32 93 132) (f7 164 (-202) 0 (-32) 0 (-272) 0) (f7 132 36 3 0 32 128 260) (f7 0 0 36 68 100 324 0) (f7 0 0 0 164 196 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-224) (-64) 0 0) (f7 0 (-374) (-86) 256 0 (-169) 0) (f7 0 (-214) (-375) 416 160 (-9) (-169)) (f7 (-314) (-154) (-1015) (-64) 96 (-64) 0) (f7 (-154) (-237) (-375) (-1015) (-64) (-33) 127) (f7 0 0 (-247) (-87) 96 (-840) 0) (f7 0 0 0 (-1724) (-2309) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 64 247 0 0) (f7 0 33 (-630) 224 375 237 0) (f7 0 64 (-96) (-3584) (-96) 154 314) (f7 169 (-1188) (-3543) (-4704) (-3566) 214 0) (f7 329 160 (-96) (-256) (-96) 246 534) (f7 0 0 64 (-1111) 64 406 0) (f7 0 0 0 384 544 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 951 1602 0 0) (f7 0 526 1723 1361 (-1747) 877 0) (f7 0 (-1523) (-4562) 756 (-4875) 514 635) (f7 1451 (-2385) (-6123) 363 273 394 0) (f7 1088 484 (-4681) 0 121 273 635) (f7 0 0 0 (-121) 0 363 0) (f7 0 0 0 0 121 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 316 967 0 0) (f7 0 1661 (-2155) 725 (-2382) (-511) 0) (f7 0 815 (-5197) 121 0 (-2510) 0) (f7 76 (-3020) (-152) (-273) (-363) (-242) 0) (f7 453 (-152) (-5316) (-6975) (-514) (-363) 0) (f7 0 0 (-635) (-756) (-635) (-273) 0) (f7 0 0 0 (-635) (-514) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1641) (-2354) 0 0) (f7 0 (-342) (-86) 170 0 247 0) (f7 0 (-214) 42 (-9) 247 (-9) (-2360)) (f7 275 19 (-503) (-1015) 351 164 0) (f7 19 (-237) 9 (-503) 95 (-33) (-2241)) (f7 0 0 (-247) (-45) (-161) (-1224) 0) (f7 0 0 0 (-301) (-2949) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 269 470 0 0) (f7 0 64 128 (-88) 214 461 0) (f7 0 0 (-128) (-1825) (-929) 205 (-226)) (f7 59 (-197) (-1825) (-2721) 181 (-106) 0) (f7 (-312) (-24) (-929) (-24) (-75) 181 (-107)) (f7 0 0 (-33) (-203) 53 309 0) (f7 0 0 0 53 (-816) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1139) (-1788) 0 0) (f7 0 (-127) 161 449 247 (-709) 0) (f7 0 33 64 352 374 237 (-1793)) (f7 (-1390) 297 352 (-1088) 86 247 0) (f7 (-1879) 9 288 (-512) 374 214 (-1674)) (f7 0 0 0 137 86 (-74) 0) (f7 0 0 0 (-1733) (-2383) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 151 288 0 0) (f7 0 74 (-86) (-365) 0 197 0) (f7 0 (-214) (-1335) (-2295) (-1335) (-9) (-120)) (f7 41 (-247) (-86) (-3255) (-2295) (-384) 0) (f7 51 (-237) (-1335) (-2295) (-64) (-33) 255) (f7 0 0 (-247) (-449) (-161) 127 0) (f7 0 0 0 (-444) (-709) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-438) (-86) 352 0 343 0) (f7 0 (-214) (-567) 0 (-567) (-9) (-361)) (f7 (-214) (-218) (-33) (-1975) (-1271) (-128) 0) (f7 (-507) (-155) (-385) (-33) (-385) (-33) (-1281)) (f7 0 0 (-155) (-237) (-33) (-648) 0) (f7 0 0 0 (-589) (-237) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 589 452 0 0) (f7 0 385 (-159) (-567) 155 507 0) (f7 0 33 385 (-2880) 385 (-83) 507) (f7 480 (-676) (-2880) (-3968) (-2880) 218 0) (f7 361 9 352 (-2880) (-1792) (-106) 566) (f7 0 0 0 (-352) 0 438 0) (f7 0 0 0 0 (-143) 0 0)
private def a0 : Fin 7 → ℤ := f7 201 201 201 201 0 201 201
private def a1 : Fin 7 → ℤ := f7 (-2195) (-439) (-439) (-439) (-439) (-439) (-439)
private def a2 : Fin 7 → ℤ := f7 141 141 86 141 141 141 141
private def a3 : Fin 7 → ℤ := f7 299 299 244 299 299 299 299
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-16) (-16) (-1157) (-16) (-16) (-16) (-31)
private def b1 : Fin 7 → ℤ := f7 16 16 16 16 16 16 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 (-182) 0 0
private def a6 : Fin 7 → ℤ := f7 432 208 0 (-96) (-64) (-32) (-240)
private def a7 : Fin 7 → ℤ := f7 322 240 32 (-64) (-32) 0 (-208)
private def a8 : Fin 7 → ℤ := f7 (-1432) (-1464) (-1496) (-1528) (-1560) (-1592) (-3783)
private def a9 : Fin 7 → ℤ := f7 1752 1720 1688 1656 1624 1592 1560
private def a10 : Fin 7 → ℤ := f7 32 0 (-32) (-64) (-96) (-128) (-160)
private def a11 : Fin 7 → ℤ := f7 32 0 (-32) (-64) (-96) (-128) (-224)
private def b6 : Fin 7 → ℤ := f7 169 0 (-41) (-30) (-19) 162 172
private def b7 : Fin 7 → ℤ := f7 7 (-162) (-203) (-192) (-181) 0 11
private def b8 : Fin 7 → ℤ := f7 (-1962) (-26) (-28) (-51) (-28) (-5) (-2263)
private def b9 : Fin 7 → ℤ := f7 33 21 8 31 54 13 0
private def b10 : Fin 7 → ℤ := f7 (-23) 0 (-41) (-32) (-18) (-50) (-27)
private def b11 : Fin 7 → ℤ := f7 32 0 (-27) 5 (-27) 5 27
private def a12 : Fin 7 → ℤ := f7 4602 4655 4721 4746 4839 4864 4958
private def a13 : Fin 7 → ℤ := f7 (-144) (-90) (-25) 0 94 119 213
private def a14 : Fin 7 → ℤ := f7 260 292 321 353 440 472 559
private def a15 : Fin 7 → ℤ := f7 (-977) (-286) (-318) (-386) (-199) (-447) (-1572)
private def b12 : Fin 7 → ℤ := f7 (-155) (-313) (-123) 0 190 (-281) 503
private def b13 : Fin 7 → ℤ := f7 (-963) (-1121) (-932) (-808) (-619) (-565) (-306)
private def b14 : Fin 7 → ℤ := f7 (-32) (-20) 183 313 351 135 173
private def b15 : Fin 7 → ℤ := f7 (-32) 128 224 384 480 640 (-738)
private def a16 : Fin 7 → ℤ := f7 404 244 269 218 167 83 0
private def a17 : Fin 7 → ℤ := f7 135 (-108) 0 (-83) (-167) (-218) (-269)
private def a18 : Fin 7 → ℤ := f7 (-879) 185 24 51 0 (-83) (-167)
private def a19 : Fin 7 → ℤ := f7 (-1511) (-1511) (-1511) (-1511) (-1511) (-1511) (-1511)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-190) (-115) (-41) 0 45 89 (-1319)
private def b17 : Fin 7 → ℤ := f7 (-172) (-130) (-86) (-41) 0 74 148
private def b18 : Fin 7 → ℤ := f7 (-383) (-160) (-86) (-45) 0 45 (-178)
private def a22 : Fin 7 → ℤ := f7 127 127 63 63 30 0 0
private def a23 : Fin 7 → ℤ := f7 64 64 0 0 (-33) (-63) (-63)
private def a24 : Fin 7 → ℤ := f7 0 (-64) (-64) (-94) (-127) (-127) (-191)
private def b19 : Fin 7 → ℤ := f7 (-1920) (-1856) (-1874) (-1810) (-1829) (-1765) (-1957)
private def b20 : Fin 7 → ℤ := f7 (-256) (-192) (-211) (-147) (-165) (-101) (-293)
private def b21 : Fin 7 → ℤ := f7 165 (-27) (-91) (-27) (-45) 19 0
private def a25 : Fin 7 → ℤ := f7 (-6) 19 (-43) (-47) (-108) (-112) (-88)
private def a26 : Fin 7 → ℤ := f7 62 0 (-206) (-66) (-87) (-45) (-107)
private def a27 : Fin 7 → ℤ := f7 153 0 88 26 50 47 (-15)
private def b22 : Fin 7 → ℤ := f7 (-1823) (-1746) (-1776) (-1699) (-1721) (-1591) (-1702)
private def b23 : Fin 7 → ℤ := f7 184 260 230 307 285 415 304
private def b24 : Fin 7 → ℤ := f7 1306 1284 1139 1331 1408 1439 1516
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a22 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m3 s
  | 12 => a25 (xIdx s) + b22 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a23 (xIdx s) + b20 (yIdx s)
  | 25 => a26 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m4 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m8 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a24 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 45 => m12 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 36 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 28)) && (!(i.val == 34 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 8 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 292 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 40 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 30 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -104 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -32 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 202 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 15 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 16 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 1 * s ^ 2), (7, a14, 0, fun s => 16 * s ^ 2), (3, a15, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 5077 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-6), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 4 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-6), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1511 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a22, 2, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 15 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 16 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 1 * s ^ 2), (7, b14, 2, fun s => 16 * s ^ 2), (3, b15, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -95 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 18 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -125 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b19, (-6), fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -1956 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 604727 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 309410 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) (hne_34_28 : q 34 ≠ 28) (hne_34_34 : q 34 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 28)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 28) = false := beq_false_of_ne (fun e => hne_34_28 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 914137 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 292 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -104 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -32 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ 202 := by
    convert chainVal_zero_le_dpList xq sx0 202 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (15 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx1 16 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 5077 := by
    convert chainVal_zero_le_dpList xq sx2 5077 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (20 * Sx q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx3 4 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_27, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ -1511 := by
    convert chainVal_zero_le_dpList xq sx4 (-1511) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_36, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (15 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy1 16 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ -95 := by
    convert chainVal_zero_le_dpList yq sy2 (-95) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_4 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (18 * Sy q 7 ^ 2) ≤ -125 := by
    convert chainVal_zero_le_dpList yq sy4 (-125) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_27, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -1956 := by
    convert chainVal_zero_le_dpList yq sy5 (-1956) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_36, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a22 (xq 4) + b19 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m3 (q 10)) + 0 + (a25 (xq 12) + b22 (yq 12)) + 0 + 0 + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a23 (xq 24) + b20 (yq 24)) + (a26 (xq 25) + b23 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m4 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m8 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a24 (xq 34) + b17 (yq 34) + b21 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a27 (xq 38) + b5 (yq 38) + b11 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 15 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 20 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 15 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 18 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 928 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-919) (-535) 1055 (-5) 1 0 (-62)) (f7 1567 705 0 1296 16744 1 9576) (f7 11280 3564 0 16952 0 17160 15288) (f7 10640 0 28944 0 1 870 12560) (f7 (-919) 20488 (-919) 0 0 0 0) (f7 29232 (-919) 320 1 19656 (-919) 29520) (f7 (-919) 16328 17784 1065 (-919) 32400 (-46))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 7153 8148 0 0) (f7 0 6319 3728 2952 3665 6240 0) (f7 0 3769 1703 1311 1703 3674 8221) (f7 7393 3040 1311 919 1311 2993 0) (f7 8165 3766 1703 1311 1703 3672 8070) (f7 0 6303 3775 3006 3712 6239 0) (f7 0 0 0 7273 8303 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 286 242 0 0) (f7 0 303 173 130 113 156 0) (f7 0 173 43 (-1107) 43 113 137) (f7 259 130 0 (-1595) 0 69 0) (f7 216 86 43 0 43 113 137) (f7 0 130 86 130 173 223 0) (f7 0 0 0 86 130 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 130 86 0 0) (f7 0 166 36 (-7) (-43) 0 0) (f7 0 36 (-758) (-137) (-94) (-43) (-176)) (f7 122 (-7) (-137) (-1732) (-1198) (-86) 0) (f7 79 (-50) (-94) (-137) (-94) (-43) 0) (f7 0 (-7) (-50) (-26) 17 86 0) (f7 0 0 0 (-69) (-26) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 2193 2417 0 0) (f7 0 1649 1745 1905 2129 2417 0) (f7 0 1425 1521 1681 1905 2193 2545) (f7 1233 1265 1361 1521 1745 2033 0) (f7 1137 1169 1265 1425 1649 1937 2289) (f7 0 1137 1233 1393 1617 1905 0) (f7 0 0 0 1425 1649 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1640) (-1560) 0 0) (f7 0 (-1919) (-1464) (-1400) (-1331) (-1490) 0) (f7 0 (-1505) (-1422) (-1250) (-1330) (-1410) (-1490)) (f7 (-1502) (-1422) (-1342) (-2215) (-1250) (-1330) 0) (f7 (-2341) (-1502) (-1575) (-1895) (-1328) (-1408) (-1328)) (f7 0 (-1431) (-1511) (-1431) (-1248) (-1328) 0) (f7 0 0 0 (-2161) (-2479) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 1328 1511 0 0) (f7 0 1408 1328 1408 1422 1502 0) (f7 0 1330 244 (-326) 1342 1422 1502) (f7 1490 1410 1330 (-886) 1330 1502 0) (f7 1570 1108 1331 1330 1410 1544 1665) (f7 0 1491 1411 1480 1544 1624 0) (f7 0 0 0 1720 1784 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 533 400 0 0) (f7 0 260 (-553) 311 178 133 0) (f7 0 (-967) (-2306) 178 44 0 44) (f7 112 133 (-2947) (-44) 0 (-1429) 0) (f7 222 0 (-133) (-3346) (-2663) 0 44) (f7 0 (-44) (-178) (-222) (-178) (-133) 0) (f7 0 0 0 (-178) (-133) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 3839 3706 0 0) (f7 0 3547 2734 2224 2591 3439 0) (f7 0 2339 3528 107 794 2229 3350) (f7 3661 2035 3306 3262 153 3262 0) (f7 3528 3306 850 3128 643 3306 3350) (f7 0 3262 3128 3084 3128 3173 0) (f7 0 0 0 3128 3173 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-488) (-360) 0 0) (f7 0 (-1135) (-488) (-360) (-425) (-1056) 0) (f7 0 (-528) (-400) (-663) (-407) (-434) (-1741)) (f7 (-1561) (-400) (-663) (-919) (-663) (-401) 0) (f7 (-1685) (-526) (-407) (-663) (-400) (-431) (-303)) (f7 0 (-1119) (-535) (-408) (-472) (-401) 0) (f7 0 0 0 (-1441) (-1823) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 407 252 0 0) (f7 0 401 472 408 535 480 0) (f7 0 431 400 (-471) (-23) 526 179) (f7 431 320 (-471) 656 (-471) 400 0) (f7 562 434 (-23) (-471) (-23) 528 330) (f7 0 553 425 360 488 616 0) (f7 0 0 0 488 97 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1033) (-1348) 0 0) (f7 0 (-472) (-328) (-232) (-265) (-800) 0) (f7 0 (-368) (-224) (-631) (-343) (-274) (-1421)) (f7 (-368) (-224) (-631) (-55) (-631) (-273) 0) (f7 (-1365) (-366) (-231) (-631) (-168) (-271) (-1270)) (f7 0 (-510) (-375) (-231) (-312) (-337) 0) (f7 0 0 0 (-1153) (-1503) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 375 252 0 0) (f7 0 337 312 216 375 510 0) (f7 0 271 (-279) 199 (-279) 366 179) (f7 417 273 (-759) 456 (-759) 175 0) (f7 418 274 343 (-759) (-279) 368 512) (f7 0 353 265 232 328 472 0) (f7 0 0 0 255 97 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-152) (-708) 0 0) (f7 0 (-367) (-8) 24 55 (-121) 0) (f7 0 (-49) (-215) (-567) 210 46 (-781)) (f7 (-49) (-64) (-567) (-919) (-567) 210 0) (f7 (-725) (-7) 169 (-567) 210 72 (-630)) (f7 0 (-351) (-7) (-30) 34 (-104) 0) (f7 0 0 0 (-206) (-863) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 206 147 0 0) (f7 0 104 (-34) (-273) (-49) 183 0) (f7 0 (-154) (-210) (-1440) (-896) (-59) 74) (f7 (-34) (-361) (-34) (-1984) (-1440) 64 0) (f7 130 (-151) (-210) (-1440) (-896) 49 225) (f7 0 121 (-55) (-24) 8 184 0) (f7 0 0 0 152 (-8) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 16 61 144 256 400 576
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-174) 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 477 333 (-321) 123 93 77 16
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-77) (-77) (-160) (-77) (-113) (-77) (-77)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 (-37) 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 (-75) 73 55 47 40 32 5
private def a7 : Fin 7 → ℤ := f7 27 0 (-27) (-44) (-52) (-60) (-68)
private def a8 : Fin 7 → ℤ := f7 (-1423) (-1436) (-1452) (-1465) (-1477) (-1490) (-1512)
private def a9 : Fin 7 → ℤ := f7 1439 1417 1395 1372 1350 1328 1306
private def a10 : Fin 7 → ℤ := f7 51 38 16 0 (-13) (-29) (-51)
private def a11 : Fin 7 → ℤ := f7 76 29 13 (-3) 13 0 (-22)
private def b6 : Fin 7 → ℤ := f7 14 13 2 1 0 8 7
private def b7 : Fin 7 → ℤ := f7 0 (-1) (-12) (-13) (-14) (-6) (-7)
private def b8 : Fin 7 → ℤ := f7 (-46) 24 18 21 15 9 (-16)
private def b9 : Fin 7 → ℤ := f7 6 0 0 (-3) 0 (-6) (-12)
private def b10 : Fin 7 → ℤ := f7 (-27) (-21) (-27) (-33) (-30) (-36) (-42)
private def b11 : Fin 7 → ℤ := f7 33 27 21 15 9 12 6
private def a12 : Fin 7 → ℤ := f7 (-72) (-448) (-151) (-278) 0 (-127) 151
private def a13 : Fin 7 → ℤ := f7 (-180) (-536) (-258) (-385) (-107) (-234) 43
private def a14 : Fin 7 → ℤ := f7 (-152) (-113) (-158) (-119) (-7) 32 71
private def a15 : Fin 7 → ℤ := f7 (-16) 0 7 (-6) 10 58 (-440)
private def b12 : Fin 7 → ℤ := f7 (-350) (-414) (-490) (-369) (-284) (-209) (-77)
private def b13 : Fin 7 → ℤ := f7 14 (-50) (-126) 0 81 156 287
private def b14 : Fin 7 → ℤ := f7 (-45) (-29) (-342) 144 160 194 50
private def b15 : Fin 7 → ℤ := f7 (-131) 109 157 157 317 205 (-315)
private def a16 : Fin 7 → ℤ := f7 (-533) 22 (-3) (-2) 0 (-25) (-101)
private def a17 : Fin 7 → ℤ := f7 149 73 47 22 (-3) (-2) 0
private def a18 : Fin 7 → ℤ := f7 47 22 (-3) (-2) 0 (-25) (-203)
private def b16 : Fin 7 → ℤ := f7 (-112) (-64) (-48) 0 16 64 80
private def b17 : Fin 7 → ℤ := f7 (-48) 0 16 64 80 128 143
private def b18 : Fin 7 → ℤ := f7 (-224) (-80) (-64) (-16) 0 48 0
private def a19 : Fin 7 → ℤ := f7 (-6) 0 0 0 0 0 (-557)
private def a20 : Fin 7 → ℤ := f7 (-6) 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 1483 1483 984 1483 1483 1483 1483
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-266) (-265) (-263) (-262) (-261) (-260) (-259)
private def a23 : Fin 7 → ℤ := f7 263 235 266 267 268 269 270
private def a24 : Fin 7 → ℤ := f7 (-1) 0 1 2 4 5 6
private def a25 : Fin 7 → ℤ := f7 (-12) (-82) (-9) (-8) (-38) (-6) (-5)
private def b22 : Fin 7 → ℤ := f7 107 75 43 32 0 (-11) (-1009)
private def b23 : Fin 7 → ℤ := f7 107 (-203) 43 32 0 (-11) (-626)
private def b24 : Fin 7 → ℤ := f7 (-157) (-189) (-222) (-232) (-265) (-275) (-307)
private def b25 : Fin 7 → ℤ := f7 404 393 361 329 318 286 275
private def a26 : Fin 7 → ℤ := f7 (-1984) (-1921) (-1970) (-1979) (-1987) (-1975) (-1913)
private def a27 : Fin 7 → ℤ := f7 704 695 646 638 650 712 704
private def a28 : Fin 7 → ℤ := f7 1274 1253 1121 1209 1272 1283 1275
private def b26 : Fin 7 → ℤ := f7 1613 1659 1643 1689 1687 1727 1736
private def b27 : Fin 7 → ℤ := f7 (-85) (-39) (-55) (-9) 0 40 38
private def b28 : Fin 7 → ℤ := f7 (-123) (-125) (-92) (-95) (-148) (-46) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a22 (xIdx s) + b22 (yIdx s)
  | 5 => a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m2 s + a23 (xIdx s) + b23 (yIdx s)
  | 10 => m3 s
  | 12 => a26 (xIdx s) + b26 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a24 (xIdx s) + b24 (yIdx s)
  | 25 => a27 (xIdx s) + b27 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m4 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m8 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b25 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 45 => m12 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 9 && s.val == 36)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 28)) && (!(i.val == 34 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 10 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 69 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 1105 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 20 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 11 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3134 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 4 * s ^ 2), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 1 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 4 * s ^ 2), (7, a14, 0, fun s => 8 * s ^ 2), (3, a15, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -95 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-6), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 6 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-6), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a22, (-2), fun _ => 0), (9, a23, 0, fun _ => 0), (24, a24, 0, fun _ => 0), (34, a25, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a26, 0, fun _ => 0), (25, a27, 0, fun _ => 0), (38, a28, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 4 * s ^ 2), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 1 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 4 * s ^ 2), (7, b14, 2, fun s => 8 * s ^ 2), (3, b15, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 32 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 12 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 2, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1483 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b22, (-2), fun _ => 0), (9, b23, 0, fun _ => 0), (24, b24, 0, fun _ => 0), (34, b25, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 150 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b26, 0, fun _ => 0), (25, b27, 0, fun _ => 0), (38, b28, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1605 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 307917 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 142554 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_9_36 : q 9 ≠ 36) (hne_32_3 : q 32 ≠ 3) (hne_34_28 : q 34 ≠ 28) (hne_34_34 : q 34 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 28)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 28) = false := beq_false_of_ne (fun e => hne_34_28 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 450471 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 69 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 1105 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 11 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3134 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (4 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (1 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (4 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ -95 := by
    convert chainVal_zero_le_dpList xq sx2 (-95) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (6 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_27, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (4 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (1 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy1 6 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (4 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList yq sy2 32 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (12 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_27, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 1483 := by
    convert chainVal_zero_le_dpList yq sy4 1483 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 150 := by
    convert chainVal_zero_le_dpList yq sy5 150 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 1605 := by
    convert chainVal_zero_le_dpList yq sy6 1605 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) + (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) + (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a22 (xq 4) + b22 (yq 4)) + (a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6) + b19 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m2 (q 9) + a23 (xq 9) + b23 (yq 9)) + (m3 (q 10)) + 0 + (a26 (xq 12) + b26 (yq 12)) + 0 + 0 + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a24 (xq 24) + b24 (yq 24)) + (a27 (xq 25) + b27 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m4 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m8 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a25 (xq 34) + b17 (yq 34) + b20 (yq 34) + b25 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a28 (xq 38) + b5 (yq 38) + b11 (yq 38) + b28 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 11 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 6 ^ 2 + 1 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 4 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 6 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 6 ^ 2 + 1 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2 + 4 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 12 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 432 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-9739) (-8203) (-7900) (-5619) (-7278) 0 (-6415)) (f7 (-469) 1 0 (-7179) 66976 0 38304) (f7 1 1 (-7593) 67808 (-7148) 68640 61152) (f7 42560 (-7150) 115776 (-6785) (-3416) 1 50240) (f7 (-9739) 81952 (-9739) 1 0 (-4460) (-5165)) (f7 116928 (-9739) (-2986) (-978) 78624 (-9739) 118080) (f7 (-9739) 65312 71136 (-698) (-9739) 129600 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 34624 38651 0 0) (f7 0 31022 20812 17906 20749 30959 0) (f7 0 20859 12875 11307 12875 20749 38601) (f7 34882 18050 11307 9739 11307 18009 0) (f7 38946 21065 12875 11307 12875 20955 38703) (f7 0 31229 21065 18122 21002 31165 0) (f7 0 0 39204 35511 39639 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 256 64 0 0) (f7 0 1088 640 320 128 64 0) (f7 0 1280 832 512 320 256 320) (f7 2176 1600 1152 832 640 576 0) (f7 2624 2048 1600 1280 1088 1024 1088) (f7 0 2624 2176 1856 1664 1600 0) (f7 0 0 2880 2560 2368 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-2340) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-2531) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 (-850) 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 5417 6313 0 0) (f7 0 3241 3625 4265 5161 6313 0) (f7 0 2345 2729 3369 4265 5417 6825) (f7 1577 1705 2089 2729 3625 4777 0) (f7 1193 1321 1705 2345 3241 4393 5801) (f7 0 1193 1577 2217 3113 4265 0) (f7 0 0 1705 2345 3241 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 31 351 0 0) (f7 0 240 671 991 671 351 0) (f7 0 560 991 (-1280) 0 671 351) (f7 201 521 671 991 671 784 0) (f7 521 354 351 671 0 464 784) (f7 0 (-1265) 354 674 671 (-1202) 0) (f7 0 0 (-3544) 994 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-674) (-354) 0 0) (f7 0 (-464) (-351) (-671) (-351) (-354) 0) (f7 0 (-784) (-671) (-991) (-671) (-521) (-201)) (f7 (-351) (-671) (-351) (-671) (-7705) (-671) 0) (f7 (-31) (-351) (-671) (-991) (-671) (-351) 80) (f7 0 (-31) (-351) (-671) (-351) (-31) 0) (f7 0 0 (-31) 289 609 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 2685 2148 0 0) (f7 0 693 2327 1790 1253 359 0) (f7 0 (-3256) 1432 895 716 (-3544) 716) (f7 2685 1790 895 (-13497) 179 358 0) (f7 2148 1253 (-10178) (-12482) 0 179 716) (f7 0 1074 537 (-5081) 179 358 0) (f7 0 0 716 537 716 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 2148 1611 0 0) (f7 0 1253 (-3927) (-4893) (-3429) 537 0) (f7 0 (-3412) (-10818) (-13122) 179 0 179) (f7 2148 (-4947) (-13595) (-15899) (-13160) (-179) 0) (f7 667 (-3515) 179 0 179 0 179) (f7 0 537 0 (-179) 0 537 0) (f7 0 0 179 0 179 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 733 317 0 0) (f7 0 (-771) (-259) 221 (-195) (-707) 0) (f7 0 (-306) 206 733 (-98) (-195) 110) (f7 (-512) 0 512 0 622 (-47) 0) (f7 (-1024) (-512) 0 0 63 (-402) 110) (f7 0 (-2899) (-512) 0 (-449) (-2836) 0) (f7 0 0 0 (-77) (-6125) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 77 0 0 0) (f7 0 914 449 0 512 1024 0) (f7 0 402 (-1695) (-3487) (-1695) 512 1024) (f7 402 (-110) (-622) (-5279) (-512) 0 0) (f7 (-110) 195 (-1695) (-3487) (-1695) 306 818) (f7 0 707 195 (-221) 259 771 0) (f7 0 0 (-1143) (-810) (-221) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2995) (-4302) 0 0) (f7 0 (-639) (-63) 123 0 (-2050) 0) (f7 0 (-110) 466 (-1439) (-287) 0 (-4252)) (f7 (-317) 259 (-1439) (-2591) (-110) 370 0) (f7 (-893) (-317) (-287) (-110) (-287) (-206) 370) (f7 0 (-2320) (-317) (-93) (-253) (-782) 0) (f7 0 0 (-4855) (-3882) (-5290) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-245) 253 0 0) (f7 0 143 (-386) (-546) (-323) 253 0) (f7 0 (-433) (-353) (-529) (-353) (-323) 253) (f7 (-433) (-1009) (-529) 47 (-529) (-899) 0) (f7 (-63) (-639) (-353) (-529) (-1105) (-529) 47) (f7 0 (-63) (-639) (-762) (-576) 0 0) (f7 0 0 (-63) (-1132) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 1116 (-1740) 0 0) (f7 0 515 1219 1820 1282 0 0) (f7 0 1172 1876 2992 1986 1282 578) (f7 1012 1716 2580 (-2589) 2690 1191 0) (f7 (-2035) 1012 227 1637 227 1075 1191) (f7 0 (-270) 1012 933 1029 371 0) (f7 0 0 (-2293) (-1576) (-2728) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-229) (-512) 0 0) (f7 0 (-371) (-1029) (-933) (-1330) (-308) 0) (f7 0 (-1282) (-4689) (-6865) (-4689) (-1172) (-308)) (f7 (-487) (-2376) (-2690) (-9041) (-6865) (-2334) 0) (f7 (-578) (-1282) (-2288) (-6865) (-2288) (-1172) (-468)) (f7 0 (-578) (-1584) (-2288) (-1584) (-515) 0) (f7 0 0 (-578) (-1116) (-515) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 (-56) 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-2676) (-2676) (-2676) (-2676) (-2676) (-2676) (-2676)
private def a3 : Fin 7 → ℤ := f7 5545 5545 5545 5545 5545 5545 5545
private def a4 : Fin 7 → ℤ := f7 (-2870) (-2870) (-2870) (-2870) (-2870) (-2870) (-2870)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 (-1087) (-2045) 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 (-167) (-167) (-167) (-167) (-167) (-167) (-167)
private def b5 : Fin 7 → ℤ := f7 167 167 167 167 167 167 167
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 409 (-218) (-660) (-1102) (-763) (-424) (-867)
private def a8 : Fin 7 → ℤ := f7 833 206 (-236) (-677) (-339) 0 (-443)
private def a9 : Fin 7 → ℤ := f7 653 603 551 500 449 387 (-4042)
private def a10 : Fin 7 → ℤ := f7 52 0 (-51) (-103) (-153) (-205) (-256)
private def a11 : Fin 7 → ℤ := f7 (-53) (-104) (-156) (-207) (-259) (-309) (-360)
private def a12 : Fin 7 → ℤ := f7 256 204 153 103 51 0 (-52)
private def a13 : Fin 7 → ℤ := f7 103 51 0 (-52) (-103) (-153) (-205)
private def b7 : Fin 7 → ℤ := f7 863 287 95 0 (-95) 351 255
private def b8 : Fin 7 → ℤ := f7 800 224 32 (-63) (-159) 287 192
private def b9 : Fin 7 → ℤ := f7 (-240) (-240) (-240) (-240) (-240) (-240) (-287)
private def b10 : Fin 7 → ℤ := f7 (-47) (-47) (-47) (-84) (-47) (-47) (-94)
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 (-47) (-47)
private def b12 : Fin 7 → ℤ := f7 47 47 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 (-47) (-94) (-47) (-94) (-47) (-47)
private def a14 : Fin 7 → ℤ := f7 205 (-90) 103 (-2057) 0 (-296) (-103)
private def a15 : Fin 7 → ℤ := f7 501 (-510) 398 103 296 0 193
private def a16 : Fin 7 → ℤ := f7 718 192 0 89 (-103) (-13) 76
private def a17 : Fin 7 → ℤ := f7 103 39 0 (-142) (-206) (-215) (-2491)
private def b14 : Fin 7 → ℤ := f7 6250 5495 6583 5815 6148 5892 6981
private def b15 : Fin 7 → ℤ := f7 6492 5354 6825 6057 6390 6134 7222
private def b16 : Fin 7 → ℤ := f7 346 231 (-89) (-25) (-180) 373 1077
private def b17 : Fin 7 → ℤ := f7 89 281 289 537 857 409 (-1837)
private def a18 : Fin 7 → ℤ := f7 336 233 206 103 0 (-27) (-2855)
private def a19 : Fin 7 → ℤ := f7 413 103 0 (-27) (-130) (-233) (-260)
private def a20 : Fin 7 → ℤ := f7 130 27 0 (-103) (-206) (-233) (-956)
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3226)
private def b19 : Fin 7 → ℤ := f7 6241 6241 6241 6241 6241 6241 6241
private def b20 : Fin 7 → ℤ := f7 (-6241) (-6241) (-6241) (-6241) (-6241) (-6241) (-6241)
private def a21 : Fin 7 → ℤ := f7 (-2305) 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-110) 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 (-122) (-90) (-63) (-32) 0 27 58
private def b22 : Fin 7 → ℤ := f7 (-32) 0 32 58 90 122 148
private def b23 : Fin 7 → ℤ := f7 (-153) (-58) (-32) 0 32 58 27
private def a24 : Fin 7 → ℤ := f7 12652 9196 6400 3968 2196 788 40
private def a25 : Fin 7 → ℤ := f7 196 216 88 108 (-20) 0 (-3789)
private def a26 : Fin 7 → ℤ := f7 108 (-20) 0 (-128) (-108) (-236) (-364)
private def a27 : Fin 7 → ℤ := f7 (-256) (-236) (-364) (-344) (-472) (-452) (-580)
private def a28 : Fin 7 → ℤ := f7 795 667 688 560 580 452 472
private def b24 : Fin 7 → ℤ := f7 2294 891 (-4530) (-128) 256 896 2048
private def b25 : Fin 7 → ℤ := f7 (-3232) 0 (-92) 36 (-87) 41 (-87)
private def b26 : Fin 7 → ℤ := f7 (-31) (-159) (-31) (-1492) (-26) (-149) (-21)
private def b27 : Fin 7 → ℤ := f7 (-138) (-10) (-133) (-5) (-128) 0 (-128)
private def b28 : Fin 7 → ℤ := f7 118 (-10) 118 (-280) 118 0 128
private def a29 : Fin 7 → ℤ := f7 (-10144) (-7026) (-7181) (-7336) (-7389) (-7242) (-7388)
private def a30 : Fin 7 → ℤ := f7 414 362 206 51 8 155 0
private def a31 : Fin 7 → ℤ := f7 208 155 0 (-155) (-198) (-51) (-371)
private def b29 : Fin 7 → ℤ := f7 120 166 (-46) 0 (-46) 208 132
private def b30 : Fin 7 → ℤ := f7 (-110) (-63) (-276) (-229) (-254) 0 (-98)
private def b31 : Fin 7 → ℤ := f7 0 (-46) (-115) (-213) (-449) 17 63
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a25 (xIdx s) + b25 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a26 (xIdx s) + b26 (yIdx s)
  | 10 => m4 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m9 s
  | 34 => a19 (xIdx s) + a22 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b28 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m13 s
  | 48 => a20 (xIdx s) + a23 (xIdx s) + b20 (yIdx s) + b23 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 27 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 28)) && (!(i.val == 34 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 1065 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 80 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 44 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 576 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -639 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 47 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 13 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -644 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 19 * s ^ 2), (7, a16, 0, fun s => 32 * s ^ 2), (3, a17, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 124 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-6), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 25 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -247 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a21, (-6), fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a24, (-8), fun s => 64 * s ^ 2), (4, a25, 0, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -7025 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 47 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 11 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 16 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 19 * s ^ 2), (7, b16, 2, fun s => 32 * s ^ 2), (3, b17, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 13730 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b21, 2, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 7 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 4 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b24, 0, fun s => 64 * s ^ 2), (4, b25, 0, fun _ => 0), (9, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -46 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1015479 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 808946 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) (hne_34_28 : q 34 ≠ 28) (hne_34_34 : q 34 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 28)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 28) = false := beq_false_of_ne (fun e => hne_34_28 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1824425 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 1065 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 44 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 576 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -639 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx0 (-1) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (47 * Sx q 9 ^ 2 + 13 * Sx q 3 ^ 2) ≤ -644 := by
    convert chainVal_zero_le_dpList xq sx1 (-644) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (19 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 124 := by
    convert chainVal_zero_le_dpList xq sx2 124 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (25 * Sx q 7 ^ 2) ≤ -247 := by
    convert chainVal_zero_le_dpList xq sx3 (-247) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_27, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -7025 := by
    convert chainVal_zero_le_dpList xq sx6 (-7025) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (47 * Sy q 9 ^ 2 + 11 * Sy q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy1 16 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (19 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 13730 := by
    convert chainVal_zero_le_dpList yq sy2 13730 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) - (7 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy4 4 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_27, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -46 := by
    convert chainVal_zero_le_dpList yq sy6 (-46) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a25 (xq 4) + b25 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a21 (xq 6) + b18 (yq 6) + b21 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a26 (xq 9) + b26 (yq 9)) + (m4 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + 0 + (a3 (xq 14) + a11 (xq 14) + a24 (xq 14) + b3 (yq 14) + b11 (yq 14) + b24 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m9 (q 33)) + (a19 (xq 34) + a22 (xq 34) + a28 (xq 34) + b19 (yq 34) + b22 (yq 34) + b28 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a20 (xq 48) + a23 (xq 48) + b20 (yq 48) + b23 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 44 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 47 * Sx q 9 ^ 2 + 13 * Sx q 3 ^ 2 + 19 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 25 * Sx q 7 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 47 * Sy q 9 ^ 2 + 11 * Sy q 3 ^ 2 + 19 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 7 * Sy q 7 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1216 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L5


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_13_27 hn_32_3 hn_13_34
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
  have hq_13_27 : q 13 = 27 := Fin.ext (by simp [hq, he_13_27])
  have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
    have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
    have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
  have hne_13_34 : q 13 ≠ 34 := fun e => hn_13_34 (by
    have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
    have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_34_34 : q 34 = 34
  · exact L0.bound q hq11 hq_13_27 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_34 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3
  ·
    by_cases heq_34_28 : q 34 = 28
    · exact L1.bound q hq11 hq_13_27 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_28 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3
    · by_cases heq_14_44 : q 14 = 44
      · by_cases heq_9_28 : q 9 = 28
        · exact L2.bound q heq_9_28 hq11 hq_13_27 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3 heq_34_28 heq_34_34
        ·
          by_cases heq_9_36 : q 9 = 36
          · exact L3.bound q heq_9_36 hq11 hq_13_27 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3 heq_34_28 heq_34_34
          · exact L4.bound q hq11 hq_13_27 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_9_28 heq_9_36 hne_32_3 heq_34_28 heq_34_34
      · exact L5.bound q hq11 hq_13_27 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_14_44 hne_32_3 heq_34_28 heq_34_34

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.solve
