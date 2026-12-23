import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1: splits 7x7 Delacorte subcase with 9 LP leaves. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-320) (-128) 0 360 0 4840 136) (f7 4356 1112 5000 0 8372 (-48) 5320) (f7 5640 0 0 8476 0 8580 7644) (f7 5320 184 14472 0 560 0 6280) (f7 (-320) 10244 (-320) 0 4356 352 4064) (f7 14616 (-320) 448 4212 9828 (-320) 14760) (f7 (-320) 8164 8892 744 (-320) 16200 (-16))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2992 1748 1360 1684 2928 0) (f7 0 1748 712 516 712 1684 3864) (f7 0 1368 516 320 516 1360 3404) (f7 0 1748 712 516 712 1684 0) (f7 0 2992 1748 1360 1684 0 0) (f7 0 0 0 0 4472 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-48) 0 16 (-208) 0) (f7 0 (-48) (-32) (-16) 0 16 (-32)) (f7 0 (-8) (-176) (-320) (-176) 0 (-344)) (f7 0 (-48) (-32) (-176) (-32) 16 0) (f7 0 (-272) (-48) 64 48 0 0) (f7 0 0 0 0 (-1072) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 16 0 16 (-208) 0) (f7 0 48 (-32) (-176) 0 16 32) (f7 0 64 0 (-320) (-176) 0 16) (f7 0 (-48) 0 0 0 16 0) (f7 0 192 (-48) 0 48 0 0) (f7 0 0 0 0 (-1072) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-216) (-64) (-40) 0 (-152) 0) (f7 0 (-64) (-88) (-288) 8 0 (-360)) (f7 0 (-40) (-112) (-88) (-288) 0 0) (f7 0 (-64) (-120) (-288) (-120) 0 0) (f7 0 (-216) (-64) (-40) 0 0 0) (f7 0 0 0 0 (-968) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-64) 88 112 184 304 0) (f7 0 88 64 (-136) 32 152 (-208)) (f7 0 112 (-136) (-304) 136 112 424) (f7 0 88 32 (-136) 160 152 0) (f7 0 (-64) 88 112 184 0 0) (f7 0 0 0 0 (-816) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-144) (-288) (-400) (-480) 0) (f7 0 (-144) (-256) (-336) (-1744) (-528) (-576)) (f7 0 (-256) (-368) (-448) (-2088) (-576) (-656)) (f7 0 (-336) (-448) (-528) (-576) (-936) 0) (f7 0 (-416) (-528) (-608) (-656) 0 0) (f7 0 0 0 0 (-704) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 528 384 240 128 48 0) (f7 0 (-504) (-824) 192 80 (-488) (-48)) (f7 0 272 160 80 0 (-80) (-128)) (f7 0 192 80 0 (-80) (-408) 0) (f7 0 112 0 (-544) (-128) 0 0) (f7 0 0 0 0 (-176) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-16) 0 0 0 0 0) (f7 0 (-80) 0 0 0 0 0) (f7 0 0 (-552) 0 0 0 0) (f7 0 (-16) 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 16 0 0 16 0) (f7 0 16 16 16 16 16 16) (f7 0 (-144) (-600) 16 16 16 16) (f7 0 16 16 16 16 16 0) (f7 0 16 16 16 16 0 0) (f7 0 0 0 0 (-528) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 864 744 704 744 864 0) (f7 0 584 464 424 464 584 784) (f7 0 384 264 224 264 384 584) (f7 0 264 144 104 144 264 0) (f7 0 224 104 64 104 0 0) (f7 0 0 0 0 144 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-224) 96 48 64 (-160) 0) (f7 0 0 48 0 16 64 112) (f7 0 40 96 (-272) (-128) 112 (-296)) (f7 0 0 16 (-128) 16 64 0) (f7 0 (-224) 0 48 64 0 0) (f7 0 0 0 0 (-1024) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-64) (-16) 0 (-48) 0 0) (f7 0 (-128) (-400) (-48) (-400) (-64) 96) (f7 0 32 (-16) (-880) (-640) 0 (-40)) (f7 0 0 0 0 (-400) (-64) 0) (f7 0 0 0 0 (-64) 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-576) (-616) (-944) 0 (-80) 0) (f7 0 (-888) (-1168) (-1752) 0 (-488) 0) (f7 0 (-936) 0 (-1984) 0 0 0) (f7 0 0 (-896) 0 0 0 0) (f7 0 0 (-72) 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 968 1464 1464 928 1464 0) (f7 0 1464 1464 1464 1464 1464 1464) (f7 0 1464 1464 (-520) 1464 1464 1464) (f7 0 1464 1464 1464 1464 1464 0) (f7 0 1464 1464 1464 1464 0 0) (f7 0 0 0 0 1464 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-64) (-128) (-64) (-64) (-128) 0) (f7 0 (-128) (-64) 0 0 (-64) 0) (f7 0 (-64) 0 0 (-192) (-64) 0) (f7 0 (-128) (-64) 0 0 (-64) 0) (f7 0 (-144) (-128) (-64) (-64) 0 0) (f7 0 0 0 0 (-1232) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 16 0 0 64 80 0) (f7 0 0 (-224) (-64) (-224) 64 128) (f7 0 0 (-448) 0 (-448) (-32) 24) (f7 0 0 (-224) (-448) 0 64 0) (f7 0 64 0 (-32) 64 0 0) (f7 0 0 0 0 (-624) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-272) (-48) 24 16 (-56) 0) (f7 0 (-48) 0 (-176) (-32) 16 88) (f7 0 (-8) (-176) 0 (-72) 0 (-344)) (f7 0 (-48) 0 (-176) (-32) 16 0) (f7 0 (-272) (-48) 0 16 0 0) (f7 0 0 0 0 88 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 56 (-16) (-64) 48 120 0) (f7 0 (-16) 32 72 (-288) 48 48) (f7 0 0 72 144 72 (-64) 72) (f7 0 (-16) (-288) (-528) (-288) 48 0) (f7 0 56 (-16) (-24) 48 0 0) (f7 0 0 0 0 (-560) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-200) 0 88 (-8) (-136) 0) (f7 0 (-72) 88 0 (-152) (-8) (-328)) (f7 0 (-64) 0 440 (-328) (-56) 240) (f7 0 (-72) (-152) (-328) (-152) (-8) 0) (f7 0 (-200) (-72) (-56) (-8) 0 0) (f7 0 0 0 0 (-936) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 8 (-152) (-232) (-88) 72 0) (f7 0 (-152) (-520) (-792) (-520) (-88) 72) (f7 0 (-240) (-792) 0 (-440) (-232) 64) (f7 0 (-152) (-520) (-792) (-520) (-88) 0) (f7 0 8 (-88) (-176) (-88) 0 0) (f7 0 0 0 0 (-536) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-64) (-64) (-64) (-64) (-64) (-64) (-64)
private def a1 : Fin 7 → ℤ := f7 (-560) (-560) (-560) (-560) (-616) (-560) (-560)
private def a2 : Fin 7 → ℤ := f7 560 560 560 560 560 560 560
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 (-64) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-16) 0 (-24) (-8) (-32) (-16) (-40)
private def a4 : Fin 7 → ℤ := f7 8 24 0 16 (-8) 8 (-16)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 48 24 0 (-24) 0 72 48
private def b4 : Fin 7 → ℤ := f7 0 (-24) (-48) (-168) (-48) 24 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 2192 2232 2192 2152 2112 2072 2032
private def a7 : Fin 7 → ℤ := f7 160 120 160 120 80 40 0
private def a8 : Fin 7 → ℤ := f7 (-40) (-80) (-72) (-80) (-72) (-48) (-928)
private def b6 : Fin 7 → ℤ := f7 (-288) (-8) (-320) (-40) 0 40 320
private def b7 : Fin 7 → ℤ := f7 (-248) 32 (-352) 0 40 80 360
private def b8 : Fin 7 → ℤ := f7 (-136) (-96) (-88) (-88) (-24) 32 8
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m8 s
  | 12 => m9 s
  | 15 => m4 s + m11 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m13 s
  | 18 => m15 s
  | 22 => m17 s
  | 24 => m1 s
  | 25 => m10 s
  | 26 => m7 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m5 s + m12 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m14 s
  | 37 => m16 s
  | 45 => m18 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 40 && s.val != 6 && s.val != 45 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((0 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 4 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -784 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 16 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 64 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1464 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -88 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-4), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -64 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun _ => 0), (2, a5, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 24 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 8 * s ^ 2), (3, a8, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2080 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun s => 6 * s ^ 2), (2, b5, (-2), fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun s => 8 * s ^ 2), (3, b8, 4, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 224 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 181100 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 45060 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 40) (hq35 : q 35 = 6) (hq38 : q 38 = 45) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 226160 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (4 + X (q 4) + X (q 24)) ^ 2 + (-4 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_40, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_40, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (0 + X (q 6) + X (q 48)) ^ 2 + (6 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_34, Xf_5, Xf_2, Xf_40, Xf_42, Yf_34, Yf_5, Yf_2, Yf_40, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ -784 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 16 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 64 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m9 (q 12) + m10 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (6 + X (q 12) + X (q 25)) ^ 2 + (0 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_45, Yf_45]; try ring
    rw [heq]; linarith
  have h2d_16 : (m11 (q 15) + m12 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1464 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m13 (q 16) + m14 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -64 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m15 (q 18) + m16 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -88 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ -64 := by
    convert chainVal_zero_le_dpList xq sx0 (-64) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (0) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx1 24 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 2080 := by
    convert chainVal_zero_le_dpList xq sx2 2080 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 224 := by
    convert chainVal_zero_le_dpList yq sy2 224 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 12) + m10 (q 25)) + (m11 (q 15) + m12 (q 31)) + (m13 (q 16) + m14 (q 33)) + (m15 (q 18) + m16 (q 37)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m8 (q 10)) + 0 + (m9 (q 12)) + 0 + 0 + (m4 (q 15) + m11 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m13 (q 16)) + 0 + (m15 (q 18)) + 0 + 0 + 0 + (m17 (q 22)) + 0 + (m1 (q 24)) + (m10 (q 25)) + (m7 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m12 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m14 (q 33)) + 0 + 0 + 0 + (m16 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m18 (q 45)) + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) + 264 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcy_0, hcy_1, hcy_2]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-1152) (-384) (-160) 3471 192 19360 (-160)) (f7 17424 4384 20000 0 33488 0 21280) (f7 22560 8294 (-320) 33904 (-288) 34320 30576) (f7 21280 224 57888 64 0 0 25120) (f7 (-1152) 40976 (-1152) 1 17424 1664 16256) (f7 58464 (-1152) 2272 16848 39312 (-1152) 59040) (f7 (-1152) 32656 35568 3360 (-1152) 64800 480)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 11808 6800 5248 6544 11680 0) (f7 0 6864 2720 1936 2720 6736 0) (f7 0 5376 1936 1152 1936 5376 13648) (f7 0 6800 2720 1936 2720 6672 15535) (f7 0 11936 6992 5472 6736 0 0) (f7 0 0 0 0 15720 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1120) (-192) 0 64 (-992) 0) (f7 0 (-256) (-192) (-64) (-192) (-64) 0) (f7 0 (-128) (-768) (-1344) (-768) (-128) (-1600)) (f7 0 (-192) (-192) (-768) (-192) (-64) (-2127)) (f7 0 (-1248) (-384) 128 (-128) 0 0) (f7 0 0 0 0 (-2312) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 384 (-64) 128 192 (-864) 0) (f7 0 320 (-64) 64 0 0 0) (f7 0 0 192 0 (-64) 0 (-1472)) (f7 0 (-64) (-64) (-640) 0 64 (-1999)) (f7 0 0 (-256) 256 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 640 736 1664 128 0) (f7 0 576 800 (-320) 1184 704 0) (f7 0 608 512 (-992) (-320) 608 (-384)) (f7 0 640 416 512 352 768 (-815)) (f7 0 352 448 544 832 0 0) (f7 0 0 0 0 (-1000) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 352 448 544 256 (-512) 0) (f7 0 64 160 (-960) (-288) 64 0) (f7 0 (-32) (-960) (-32) (-960) 736 (-1024)) (f7 0 0 (-288) (-960) (-288) 640 (-1455)) (f7 0 (-480) (-192) (-128) 64 0 0) (f7 0 0 0 0 (-1640) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-2413) (-768) (-3079) (-1536) 0) (f7 0 (-448) (-896) (-1216) (-6005) (-1728) 0) (f7 0 (-768) (-6988) (-1536) (-7910) (-4851) (-1984)) (f7 0 (-960) (-1408) (-1728) (-6743) (-1984) (-1920)) (f7 0 (-1024) (-1472) (-1792) (-1984) 0 0) (f7 0 0 0 0 (-1920) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1984 1536 (-1658) (-1095) 448 0) (f7 0 1536 (-1741) 768 576 (-180) 0) (f7 0 (-1023) (-5004) 448 256 192 0) (f7 0 1024 (-3836) (-5833) 64 0 64) (f7 0 960 512 192 0 0 0) (f7 0 0 0 0 64 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 44 (-160) 108 96 108 0) (f7 0 72 60 48 60 72 0) (f7 0 36 24 12 (-2352) (-644) 72) (f7 0 24 12 0 (-1292) 72 84) (f7 0 12 (-256) (-12) 0 0 0) (f7 0 0 0 0 (-36) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-16) (-220) (-336) 60 72 0) (f7 0 (-52) (-1120) (-12) (-1096) 36 0) (f7 0 (-48) (-2412) (-3296) (-2388) 0 12) (f7 0 (-220) (-1352) (-2236) (-48) 12 0) (f7 0 (-48) (-60) (-48) (-36) 0 0) (f7 0 0 0 0 (-72) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3424 2944 2784 2944 3424 0) (f7 0 2304 1824 1664 1824 2304 0) (f7 0 1504 1024 864 1024 1504 2304) (f7 0 1024 544 384 544 1024 1824) (f7 0 864 384 224 384 0 0) (f7 0 0 0 0 544 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-352) 224 192 256 (-800) 0) (f7 0 (-64) 0 (-128) 64 64 0) (f7 0 128 224 64 (-576) 256 (-1408)) (f7 0 0 0 640 0 128 1024) (f7 0 1664 1760 0 64 0 0) (f7 0 0 0 0 (-2120) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2144 2144 2336 2176 2272 0) (f7 0 2144 1952 (-192) 768 1984 0) (f7 0 2336 (-192) (-1152) (-192) 1600 2048) (f7 0 1920 768 (-192) 768 2048 3520) (f7 0 2016 1728 3744 1984 0 0) (f7 0 0 0 0 1720 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-2874) 0 (-180) 0) (f7 0 0 0 (-5864) 0 0 0) (f7 0 (-2239) 0 0 0 0 0) (f7 0 0 (-4412) (-6089) 0 (-2212) 0) (f7 0 0 0 (-2970) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-4506) 0 0 0) (f7 0 0 0 (-7449) (-6182) 0 0) (f7 0 (-1519) 0 0 0 0 0) (f7 0 0 (-2029) (-2970) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1120) 0 256 256 (-992) 0) (f7 0 (-64) 192 (-320) 192 64 0) (f7 0 192 (-320) (-832) 576 320 (-1664)) (f7 0 0 256 (-320) 320 128 384) (f7 0 (-256) 0 192 64 0 0) (f7 0 0 0 0 (-2440) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-32) (-64) (-192) 0 256 0) (f7 0 (-128) (-1024) (-1920) (-1024) 0 0) (f7 0 (-320) (-1920) (-2816) (-1920) (-320) (-192)) (f7 0 (-64) (-1024) (-1920) (-1024) 64 320) (f7 0 (-160) (-256) (-416) 0 0 0) (f7 0 0 0 0 (-584) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 288 480 544 (-512) 0) (f7 0 224 288 864 288 352 0) (f7 0 512 (-288) (-864) (-288) 576 (-1120)) (f7 0 288 288 672 576 416 704) (f7 0 0 96 256 352 0 0) (f7 0 0 0 0 (-1832) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-128) (-352) (-544) (-96) 0 0) (f7 0 (-416) (-1504) (-2464) (-1504) (-288) 0) (f7 0 (-672) (-288) (-3424) (-2464) (-672) (-224)) (f7 0 (-352) (-1504) (-2464) (-1504) (-224) 64) (f7 0 (-256) (-544) (-768) (-288) 0 0) (f7 0 0 0 0 (-552) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-128) 416 480 672 0 0) (f7 0 352 32 (-672) 32 672 0) (f7 0 352 (-672) (-1376) (-672) 352 (-480)) (f7 0 416 32 (-672) 32 544 896) (f7 0 (-256) 416 256 480 0 0) (f7 0 0 0 0 (-1064) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-192) (-800) (-1120) (-544) (-64) 0) (f7 0 (-544) (-2336) (-3424) (-2336) (-736) 0) (f7 0 (-352) 0 (-4512) (-3424) (-1248) 0) (f7 0 (-800) (-2336) (-3424) (-2336) (-672) (-175)) (f7 0 (-320) (-992) (-1344) (-736) 0 0) (f7 0 0 0 0 (-360) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-2192) (-2192) (-2472) (-2192) (-2192) (-2192) (-2192)
private def a2 : Fin 7 → ℤ := f7 2192 2192 2192 2192 2192 2192 2192
private def a3 : Fin 7 → ℤ := f7 76 48 (-20) 0 (-68) (-48) (-116)
private def a4 : Fin 7 → ℤ := f7 136 108 (-240) 60 (-8) 12 (-56)
private def a5 : Fin 7 → ℤ := f7 32 64 0 (-32) 0 (-32) 0
private def b0 : Fin 7 → ℤ := f7 232 116 0 (-84) 0 180 72
private def b1 : Fin 7 → ℤ := f7 232 116 0 (-108) (-24) 156 72
private def b2 : Fin 7 → ℤ := f7 32 0 32 32 32 0 (-32)
private def a6 : Fin 7 → ℤ := f7 (-527) (-159) (-369) 0 369 737 1106
private def a7 : Fin 7 → ℤ := f7 4860 5229 3661 5388 5756 6125 6494
private def a8 : Fin 7 → ℤ := f7 15 0 32 128 96 (-64) (-160)
private def b3 : Fin 7 → ℤ := f7 (-1844) (-1383) (-922) (-461) 0 461 922
private def b4 : Fin 7 → ℤ := f7 (-922) (-461) 0 461 922 1383 1844
private def b5 : Fin 7 → ℤ := f7 (-2684) (-2607) (-2511) (-2351) (-2127) (-2159) (-3279)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b2 (yIdx s)
  | 3 => a8 (xIdx s) + b5 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a3 (xIdx s) + b0 (yIdx s)
  | 10 => m8 s
  | 12 => m9 s
  | 15 => m4 s + m11 s + a6 (xIdx s) + b3 (yIdx s)
  | 16 => m13 s
  | 18 => m15 s
  | 22 => m17 s
  | 24 => m1 s
  | 25 => m10 s
  | 26 => m7 s + a2 (xIdx s) + a4 (xIdx s) + b1 (yIdx s)
  | 31 => m5 s + m12 s + a7 (xIdx s) + b4 (yIdx s)
  | 33 => m14 s
  | 37 => m16 s
  | 45 => m18 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 40 && s.val != 6 && s.val != 45 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 33 && s.val == 11))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 24 * ((-4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 416 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -1984 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 3 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 12 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 224 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 48 * ((6 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2208 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-4), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun s => 3 * s ^ 2), (2, a5, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -20 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 32 * s ^ 2), (3, a8, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 6735 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b0, (-4), fun _ => 0), (26, b1, 0, fun s => 21 * s ^ 2), (2, b2, (-2), fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 104 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 32 * s ^ 2), (3, b5, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -923 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 733574 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 175719 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 40) (hq35 : q 35 = 6) (hq38 : q 38 = 45) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_33_11 : q 33 ≠ 11) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 33 && (q i).val == 11)) = true := by
      by_cases hi : i = 33
      · subst hi; have : ((q 33).val == 11) = false := beq_false_of_ne (fun e => hne_33_11 (Fin.ext e)); simp [this]
      · have : (i.val == 33) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 909293 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 16 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (4 + X (q 4) + X (q 24)) ^ 2 + (-4 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_40, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_40, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 416 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (6 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_20, Xf_5, Xf_2, Xf_40, Xf_42, Yf_20, Yf_5, Yf_2, Yf_40, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ -1984 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 3 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 12 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 224 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m9 (q 12) + m10 (q 25)) - 48 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 2208 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (6 + X (q 12) + X (q 25)) ^ 2 + (0 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_45, Yf_45]; try ring
    rw [heq]; linarith
  have h2d_16 : (m11 (q 15) + m12 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m13 (q 16) + m14 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m15 (q 18) + m16 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (3 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ -20 := by
    convert chainVal_zero_le_dpList xq sx1 (-20) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_45, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (32 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 6735 := by
    convert chainVal_zero_le_dpList xq sx2 6735 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcy_1 : (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) - (21 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 104 := by
    convert chainVal_zero_le_dpList yq sy1 104 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_45, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) - (32 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2) ≤ -923 := by
    convert chainVal_zero_le_dpList yq sy2 (-923) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_20, Xf_2, Xf_42, Yf_20, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 12) + m10 (q 25)) + (m11 (q 15) + m12 (q 31)) + (m13 (q 16) + m14 (q 33)) + (m15 (q 18) + m16 (q 37)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b2 (yq 2)) + (a8 (xq 3) + b5 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a3 (xq 8) + b0 (yq 8)) + 0 + (m8 (q 10)) + 0 + (m9 (q 12)) + 0 + 0 + (m4 (q 15) + m11 (q 15) + a6 (xq 15) + b3 (yq 15)) + (m13 (q 16)) + 0 + (m15 (q 18)) + 0 + 0 + 0 + (m17 (q 22)) + 0 + (m1 (q 24)) + (m10 (q 25)) + (m7 (q 26) + a2 (xq 26) + a4 (xq 26) + b1 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m12 (q 31) + a7 (xq 31) + b4 (yq 31)) + 0 + (m14 (q 33)) + 0 + 0 + 0 + (m16 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m18 (q 45)) + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (16 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 3 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 48 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 32 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2 + 21 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 32 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2) + 1056 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcy_1, hcy_2]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-1570) (-1378) (-1310) (-1078) (-1254) 4840 0) (f7 4356 0 5000 0 8372 (-1198) 0) (f7 5640 0 (-1318) 8476 (-1238) 8580 7644) (f7 5320 (-1086) 14472 (-1254) (-818) 0 6280) (f7 (-1570) 10244 (-1570) 0 4356 (-898) 4064) (f7 14616 (-1570) (-818) 4212 9828 (-1570) 14760) (f7 (-1570) 8164 8892 (-598) (-1570) 16200 (-1162))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4262 2998 2614 2938 4202 0) (f7 0 3002 1962 1766 1962 2942 5158) (f7 0 2618 1766 1570 1766 2614 4738) (f7 0 2998 1962 1766 1962 2938 5154) (f7 0 4262 2998 2614 2938 0 0) (f7 0 0 0 0 5330 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 64 16 0 16 (-228) 0) (f7 0 48 (-28) (-172) (-28) 16 (-32)) (f7 0 (-4) (-172) (-316) (-172) 0 (-16)) (f7 0 (-44) 32 16 (-28) 16 (-500)) (f7 0 128 (-44) 64 48 0 0) (f7 0 0 0 0 (-676) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 32 16 0 16 0 0) (f7 0 48 0 (-16) 0 16 (-32)) (f7 0 (-4) (-172) 0 (-16) 0 (-48)) (f7 0 (-44) (-28) (-172) 0 16 (-32)) (f7 0 192 112 64 16 0 0) (f7 0 0 0 0 (-676) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 590 478 334 (-274) 142 0) (f7 0 478 366 286 (-1078) 94 46) (f7 0 398 286 (-1502) (-1318) 78 30) (f7 0 350 238 158 (-1082) 94 46) (f7 0 334 222 142 (-358) 0 0) (f7 0 0 0 0 110 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 466 354 210 98 18 0) (f7 0 354 242 162 50 (-30) (-78)) (f7 0 274 162 82 34 (-778) (-94)) (f7 0 226 114 (-1390) (-1206) (-30) (-78)) (f7 0 210 98 18 (-30) 0 0) (f7 0 0 0 0 (-14) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 28 168 (-92) 72 96 0) (f7 0 (-44) (-328) 24 0 24 24) (f7 0 20 (-4) 0 (-24) 0 0) (f7 0 (-4) (-28) (-580) 0 24 24) (f7 0 20 (-4) 0 24 0 0) (f7 0 0 0 0 (-48) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-522) (-570) (-642) (-666) (-642) 0) (f7 0 (-778) (-666) (-714) (-1062) (-714) (-710)) (f7 0 (-714) (-1310) (-738) (-1310) (-738) (-734)) (f7 0 (-738) (-762) (-762) (-738) (-714) (-710)) (f7 0 (-714) (-738) (-738) (-714) 0 0) (f7 0 0 0 0 (-786) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-390) (-510) (-550) (-510) (-390) 0) (f7 0 (-670) (-790) (-830) (-790) (-670) (-470)) (f7 0 (-870) (-990) (-1030) (-990) (-870) (-670)) (f7 0 (-990) (-1110) (-1150) (-1110) (-990) (-790)) (f7 0 (-1030) (-1150) (-1190) (-1150) 0 0) (f7 0 0 0 0 (-1110) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-148) (-100) 0 48 0 0) (f7 0 (-104) (-84) (-48) 0 (-44) 4) (f7 0 (-56) (-228) (-372) 48 4 (-480)) (f7 0 (-100) (-84) 144 (-84) (-40) (-556)) (f7 0 328 (-100) 384 432 0 0) (f7 0 0 0 0 (-732) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 44 0 48 84 104 0) (f7 0 0 (-272) 0 0 56 20) (f7 0 (-56) (-512) (-752) 0 196 244) (f7 0 192 0 (-512) (-272) 340 24) (f7 0 432 384 (-52) 480 0 0) (f7 0 0 0 0 816 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-492) 0 0 (-60) 0) (f7 0 (-580) 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-452) (-1000) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 360 532 532 36 532 0) (f7 0 532 (-592) 532 (-720) 0 532) (f7 0 532 (-860) 532 (-1052) 532 532) (f7 0 80 (-468) 532 532 532 532) (f7 0 532 532 532 532 0 0) (f7 0 0 0 0 532 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-352) (-60) 4 0 (-292) 0) (f7 0 (-60) 4 68 64 0 (-600)) (f7 0 4 68 260 (-124) 0 68) (f7 0 (-60) 4 68 64 0 0) (f7 0 (-56) (-60) 4 0 0 0) (f7 0 0 0 0 (-772) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 64 0 (-4) 60 56 0) (f7 0 0 (-224) (-448) (-224) 60 124) (f7 0 (-4) (-448) (-672) (-448) (-4) 60) (f7 0 0 (-224) (-448) (-224) 60 124) (f7 0 64 0 (-4) 60 0 0) (f7 0 0 0 0 124 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-304) (-60) 12 0 (-72) 0) (f7 0 (-60) 12 (-188) 72 0 (-520)) (f7 0 12 0 156 (-188) 56 128) (f7 0 (-60) 12 (-188) 72 0 (-516)) (f7 0 (-304) (-60) (-16) 0 0 0) (f7 0 0 0 0 (-692) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 0 16 60 132 0) (f7 0 0 (-272) (-512) (-12) 56 132) (f7 0 (-56) (-512) 72 (-512) (-52) 4) (f7 0 0 (-72) (-512) (-272) 60 132) (f7 0 72 0 (-12) 60 0 0) (f7 0 0 0 0 132 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-200) (-52) 36 8 (-80) 0) (f7 0 (-36) 36 124 36 4 (-352)) (f7 0 (-44) (-308) 96 (-308) (-40) (-304)) (f7 0 (-52) 36 8 96 8 96) (f7 0 (-140) (-52) 88 8 0 0) (f7 0 0 0 0 96 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 80 (-8) (-88) 0 140 0) (f7 0 (-8) (-428) (-8) (-428) (-4) 140) (f7 0 (-148) (-700) (-972) (-8) (-144) 132) (f7 0 (-4) (-36) (-124) (-428) 36 124) (f7 0 80 (-8) (-36) 52 0 0) (f7 0 0 0 0 140 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 4 8 8
private def a1 : Fin 7 → ℤ := f7 (-8) (-8) (-8) (-8) (-4) 0 0
private def a2 : Fin 7 → ℤ := f7 (-12) (-8) (-4) 0 0 0 (-4)
private def b0 : Fin 7 → ℤ := f7 (-738) (-738) (-746) (-746) (-746) (-746) (-742)
private def b1 : Fin 7 → ℤ := f7 4 4 (-4) (-4) (-4) 0 0
private def b2 : Fin 7 → ℤ := f7 (-4) (-8) 0 0 0 (-8) (-8)
private def a3 : Fin 7 → ℤ := f7 (-80) (-40) 0 (-144) 4 44 84
private def a4 : Fin 7 → ℤ := f7 (-92) (-52) (-12) (-48) (-8) 32 72
private def a5 : Fin 7 → ℤ := f7 8 0 8 4 12 36 76
private def b3 : Fin 7 → ℤ := f7 (-200) 0 (-44) 76 276 396 596
private def b4 : Fin 7 → ℤ := f7 (-596) (-396) (-440) (-320) (-120) 0 200
private def b5 : Fin 7 → ℤ := f7 (-32) 8 32 72 128 200 288
private def a6 : Fin 7 → ℤ := f7 (-1178) (-1158) (-1182) (-1162) (-1178) (-1158) (-1182)
private def a7 : Fin 7 → ℤ := f7 0 20 4 24 0 20 4
private def a8 : Fin 7 → ℤ := f7 (-48) 24 0 20 4 24 0
private def b6 : Fin 7 → ℤ := f7 (-40) 0 (-20) 0 40 60 60
private def b7 : Fin 7 → ℤ := f7 (-40) 0 20 0 40 60 100
private def b8 : Fin 7 → ℤ := f7 (-120) (-20) (-40) (-20) 20 40 20
private def a9 : Fin 7 → ℤ := f7 286 262 286 286 286 286 286
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 792 480 216 0 (-168) (-288) (-360)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a2 (xIdx s) + b2 (yIdx s)
  | 3 => a5 (xIdx s) + b5 (yIdx s)
  | 4 => m0 s
  | 6 => a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 8 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 10 => m6 s
  | 12 => m7 s
  | 13 => a7 (xIdx s) + a9 (xIdx s) + b7 (yIdx s) + b9 (yIdx s)
  | 15 => m2 s + m9 s + a3 (xIdx s) + b3 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => m1 s
  | 25 => m8 s
  | 26 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 31 => m3 s + m10 s + a4 (xIdx s) + b4 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 45 => m16 s
  | 48 => a8 (xIdx s) + a11 (xIdx s) + b8 (yIdx s) + b11 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 40 && s.val != 6 && s.val != 45 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 13 && s.val == 20)) && (!(i.val == 13 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 4 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -738 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -1190 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 532 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a0, (-4), fun _ => 0), (26, a1, 0, fun _ => 0), (2, a2, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a3, (-6), fun _ => 0), (31, a4, 0, fun s => 8 * s ^ 2), (3, a5, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 44 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a6, (-2), fun _ => 0), (13, a7, 0, fun _ => 0), (48, a8, 0, fun s => 6 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -1134 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 0, fun _ => 0), (6, a10, (-2), fun _ => 0), (48, a11, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 286 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b0, (-4), fun _ => 0), (26, b1, 0, fun _ => 0), (2, b2, (-2), fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -746 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 8 * s ^ 2), (3, b5, 4, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 444 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b6, 0, fun _ => 0), (13, b7, 0, fun _ => 0), (48, b8, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 60 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-8), fun s => 6 * s ^ 2), (6, b10, 8, fun _ => 0), (48, b11, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -384 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 147918 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 83800 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 40) (hq35 : q 35 = 6) (hq38 : q 38 = 45) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_13_20 : q 13 ≠ 20) (hne_13_34 : q 13 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 231718 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (4 + X (q 4) + X (q 24)) ^ 2 + (-4 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_40, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_40, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_8 : (m2 (q 15) + m3 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m4 (q 8) + m5 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -738 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m6 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1190 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m7 (q 12) + m8 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (6 + X (q 12) + X (q 25)) ^ 2 + (0 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_45, Yf_45]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 532 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_1 : (a0 (xq 8) + a1 (xq 26) + a2 (xq 2)) - (1 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_45, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a3 (xq 15) + a4 (xq 31) + a5 (xq 3)) - (8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList xq sx2 44 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a6 (xq 6) + a7 (xq 13) + a8 (xq 48)) - (6 * Sx q 7 ^ 2) ≤ -1134 := by
    convert chainVal_zero_le_dpList xq sx3 (-1134) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_40, Xf_42]; ring
  have hcx_4 : (a9 (xq 13) + a10 (xq 6) + a11 (xq 48)) - (0) ≤ 286 := by
    convert chainVal_zero_le_dpList xq sx4 286 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcy_1 : (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) - (2 * Sy q 3 ^ 2) ≤ -746 := by
    convert chainVal_zero_le_dpList yq sy1 (-746) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_45, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) - (8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 444 := by
    convert chainVal_zero_le_dpList yq sy2 444 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b6 (yq 6) + b7 (yq 13) + b8 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ 60 := by
    convert chainVal_zero_le_dpList yq sy3 60 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_40, Yf_42]; ring
  have hcy_4 : (b9 (yq 13) + b10 (yq 6) + b11 (yq 48)) - (6 * Sy q 14 ^ 2) ≤ -384 := by
    convert chainVal_zero_le_dpList yq sy4 (-384) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 8) + m5 (q 26)) + (m6 (q 10)) + (m7 (q 12) + m8 (q 25)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 8) + a1 (xq 26) + a2 (xq 2)) + (a3 (xq 15) + a4 (xq 31) + a5 (xq 3)) + (a6 (xq 6) + a7 (xq 13) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 6) + a11 (xq 48)) + (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) + (b6 (yq 6) + b7 (yq 13) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 6) + b11 (yq 48)) := by
    rw [sum_fin49]; change 0 + 0 + (a2 (xq 2) + b2 (yq 2)) + (a5 (xq 3) + b5 (yq 3)) + (m0 (q 4)) + 0 + (a6 (xq 6) + a10 (xq 6) + b6 (yq 6) + b10 (yq 6)) + 0 + (m4 (q 8) + a0 (xq 8) + b0 (yq 8)) + 0 + (m6 (q 10)) + 0 + (m7 (q 12)) + (a7 (xq 13) + a9 (xq 13) + b7 (yq 13) + b9 (yq 13)) + 0 + (m2 (q 15) + m9 (q 15) + a3 (xq 15) + b3 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (m1 (q 24)) + (m8 (q 25)) + (m5 (q 26) + a1 (xq 26) + b1 (yq 26)) + 0 + 0 + 0 + 0 + (m3 (q 31) + m10 (q 31) + a4 (xq 31) + b4 (yq 31)) + 0 + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a11 (xq 48) + b8 (yq 48) + b11 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 3 ^ 2 + 8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2 + 6 * Sx q 7 ^ 2 + 2 * Sy q 3 ^ 2 + 8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 6 * Sy q 14 ^ 2) + 216 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_1, hcx_2, hcx_3, hcx_4, hcy_1, hcy_2, hcy_3, hcy_4]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 4224 4992 0 6191 0 19360 5888) (f7 17424 5267 20000 0 33488 5321 0) (f7 22560 1 4800 33904 5923 34320 30576) (f7 21280 6294 57888 3612 7610 7040 25120) (f7 4224 40976 4224 12187 17424 6016 8727) (f7 58464 4224 6733 16848 39312 4224 59040) (f7 4224 32656 35568 7949 4224 64800 5890)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6398 1386 (-166) 1377 6381 0) (f7 0 1441 (-2656) (-3440) (-2656) 1424 10707) (f7 0 (-64) (-3440) (-4224) (-3440) 0 8690) (f7 0 1441 (-2656) (-3440) (-2656) 1424 10771) (f7 0 6543 1488 79 1479 6436 0) (f7 0 0 0 0 11064 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2015 1439 (-1992) 448 128 0) (f7 0 1600 (-4227) 671 256 (-64) (-256)) (f7 0 1280 832 479 (-6137) (-128) (-320)) (f7 0 1088 640 320 95 (-97) (-256)) (f7 0 1024 576 256 64 0 0) (f7 0 0 0 0 128 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2176 1600 (-2287) 704 (-167) 0) (f7 0 1856 (-3971) (-5814) 512 192 0) (f7 0 1536 1088 640 320 128 (-64)) (f7 0 1344 896 576 (-4520) (-1946) 0) (f7 0 1280 832 (-2149) (-1536) 161 0) (f7 0 0 0 0 384 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2490 2240 1984 2236 2490 0) (f7 0 2159 1990 0 1011 2240 2161) (f7 0 2157 1907 (-1011) 1907 2157 2078) (f7 0 2240 1990 1907 1062 2240 2161) (f7 0 2417 2240 2157 2236 2537 0) (f7 0 0 0 0 2037 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 666 416 160 412 666 0) (f7 0 284 166 (-1824) (-813) 365 (-19)) (f7 0 333 (-1888) 0 (-1824) (-6) 203) (f7 0 416 166 83 (-762) 416 286) (f7 0 542 416 333 416 713 0) (f7 0 0 0 0 213 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 8817 8337 8177 8337 8817 0) (f7 0 7697 7217 7057 7217 7697 8497) (f7 0 6897 6417 6257 6417 6897 7697) (f7 0 6417 5937 5777 5937 6417 7217) (f7 0 6257 5777 5617 5777 6257 0) (f7 0 0 0 0 5937 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-838) 102 294 102 (-821) 0) (f7 0 38 55 (-521) 247 55 247) (f7 0 183 (-521) (-1097) (-521) 247 (-1771)) (f7 0 806 55 (-521) 1015 55 (-2492)) (f7 0 1766 (-9) 41 0 0 0) (f7 0 0 0 0 (-2784) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-55) (-275) (-467) (-267) (-38) 0) (f7 0 (-331) (-1466) (-2426) (-102) 90 346) (f7 0 (-570) (-2426) (-3386) (-2426) (-634) 858) (f7 0 (-331) (-1466) (-2426) (-1466) (-314) 1434) (f7 0 (-201) 1626 (-713) (-369) (-94) 0) (f7 0 0 0 0 (-1233) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-1970) 0 0) (f7 0 (-2658) 0 (-6740) (-5096) (-2202) 0) (f7 0 (-2914) 0 (-7846) 0 (-2796) 0) (f7 0 0 0 (-6326) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-2813) 0 0 0 0) (f7 0 (-2658) 0 0 (-5096) (-2202) 0) (f7 0 0 (-6435) 0 (-6280) (-2874) 0) (f7 0 (-2082) 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 38 294 550 303 0 0) (f7 0 239 448 (-64) 448 256 0) (f7 0 448 (-64) (-576) (-64) 431 687) (f7 0 239 448 (-64) 448 256 (-2611)) (f7 0 (-975) 192 305 201 0 0) (f7 0 0 0 0 457 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1199 998 870 1007 1043 0) (f7 0 943 0 (-896) 0 960 1216) (f7 0 768 1007 1263 0 704 414) (f7 0 943 0 (-896) 0 960 1216) (f7 0 1152 896 625 905 1161 0) (f7 0 0 0 0 (-280) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1440) (-508) (-220) (-499) (-676) 0) (f7 0 (-563) (-546) (-1122) (-546) (-546) (-3029)) (f7 0 (-418) (-258) (-1698) (-1122) (-482) (-2372)) (f7 0 (-563) (-546) (-1122) (-546) (-546) (-3093)) (f7 0 (-1585) (-610) (-410) (-602) (-1478) 0) (f7 0 0 0 0 (-3386) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 821 602 410 610 851 0) (f7 0 546 (-589) (-1549) 546 563 0) (f7 0 307 (-1549) (-2509) (-1549) 418 706) (f7 0 546 (-589) 508 (-589) 563 (-64)) (f7 0 676 499 164 508 783 0) (f7 0 0 0 0 (-357) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-787) (-239) (-175) (-230) (-484) 0) (f7 0 (-294) (-661) (-1365) (-661) (-277) (-2121)) (f7 0 (-277) (-1365) 352 704 (-341) (-1591)) (f7 0 (-294) (-661) (-1365) (-661) (-277) (-2185)) (f7 0 (-932) (-294) (-420) (-277) (-629) 0) (f7 0 0 0 0 (-2477) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 629 26 (-294) 34 646 0) (f7 0 (-30) (-1549) 0 0 0 646) (f7 0 (-397) (-2637) (-3725) 0 0 209) (f7 0 (-30) (-1549) 0 (-1549) 0 0) (f7 0 484 (-77) (-540) 0 591 0) (f7 0 0 0 0 591 0 0)
private def a0 : Fin 7 → ℤ := f7 5267 5261 5267 5261 5267 5261 5267
private def a1 : Fin 7 → ℤ := f7 (-6) 0 (-6) 0 (-6) 0 (-442)
private def a2 : Fin 7 → ℤ := f7 (-6) 0 (-6) 0 (-6) 0 (-19)
private def a3 : Fin 7 → ℤ := f7 (-13) 0 (-64) (-51) (-115) (-102) (-166)
private def a4 : Fin 7 → ℤ := f7 38 51 (-13) 0 (-64) (-51) (-115)
private def a5 : Fin 7 → ℤ := f7 64 90 13 (-13) 13 (-13) (-90)
private def b0 : Fin 7 → ℤ := f7 154 83 38 19 0 70 0
private def b1 : Fin 7 → ℤ := f7 154 134 64 19 0 70 51
private def b2 : Fin 7 → ℤ := f7 83 0 (-32) 0 (-32) (-64) (-96)
private def a6 : Fin 7 → ℤ := f7 11905 11745 12136 11897 12072 11912 12008
private def a7 : Fin 7 → ℤ := f7 (-231) 160 0 (-160) (-64) (-224) (-128)
private def a8 : Fin 7 → ℤ := f7 (-32) 0 (-32) (-64) (-32) 64 (-2329)
private def b3 : Fin 7 → ℤ := f7 (-1225) (-919) (-613) (-306) 0 306 613
private def b4 : Fin 7 → ℤ := f7 (-1532) (-1225) (-919) (-613) (-306) 0 306
private def b5 : Fin 7 → ℤ := f7 128 160 256 416 594 818 786
private def a9 : Fin 7 → ℤ := f7 147 98 49 0 (-49) (-98) (-147)
private def a10 : Fin 7 → ℤ := f7 294 245 196 147 98 49 0
private def a11 : Fin 7 → ℤ := f7 49 0 (-49) (-98) (-147) (-196) (-245)
private def a12 : Fin 7 → ℤ := f7 (-49) 98 49 0 (-49) (-98) (-2403)
private def b6 : Fin 7 → ℤ := f7 (-6) 0 2 4 11 17 (-1474)
private def b7 : Fin 7 → ℤ := f7 (-30) (-23) (-17) (-15) (-13) (-6) 0
private def b8 : Fin 7 → ℤ := f7 (-26) (-19) (-17) (-15) (-9) (-2) 0
private def b9 : Fin 7 → ℤ := f7 (-17) (-2) 0 2 9 15 4
private def a13 : Fin 7 → ℤ := f7 11025 10404 10223 10161 10257 10545 11025
private def a14 : Fin 7 → ℤ := f7 0 0 (-98) 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 4762 3514 2458 1594 922 0 154
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 181 126 62 0 (-64) (-119) (-183)
private def a18 : Fin 7 → ℤ := f7 119 64 0 (-62) (-126) (-181) (-245)
private def a19 : Fin 7 → ℤ := f7 (-194) 126 64 0 (-55) (-119) (-183)
private def b14 : Fin 7 → ℤ := f7 5568 5504 5440 5481 5440 5440 3550
private def b15 : Fin 7 → ℤ := f7 2018 1954 1890 1931 1890 1890 0
private def b16 : Fin 7 → ℤ := f7 1641 1321 277 1065 1065 1024 1024
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b2 (yIdx s)
  | 3 => a8 (xIdx s) + b5 (yIdx s)
  | 4 => a17 (xIdx s) + b14 (yIdx s)
  | 6 => a9 (xIdx s) + a14 (xIdx s) + b6 (yIdx s) + b11 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a3 (xIdx s) + b0 (yIdx s)
  | 10 => m4 s
  | 12 => m5 s
  | 13 => a10 (xIdx s) + a13 (xIdx s) + b7 (yIdx s) + b10 (yIdx s)
  | 15 => m0 s + m7 s + a6 (xIdx s) + b3 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a18 (xIdx s) + b15 (yIdx s)
  | 25 => m6 s
  | 26 => m3 s + a2 (xIdx s) + a4 (xIdx s) + b1 (yIdx s)
  | 31 => m1 s + m8 s + a7 (xIdx s) + b4 (yIdx s)
  | 33 => m10 s
  | 34 => a11 (xIdx s) + a15 (xIdx s) + a19 (xIdx s) + b8 (yIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 37 => m12 s
  | 45 => m14 s
  | 48 => a12 (xIdx s) + a16 (xIdx s) + b9 (yIdx s) + b13 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 45 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 40))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 20 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 2563 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 5617 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 48 * ((6 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1199 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-4), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5263 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun s => 3 * s ^ 2), (2, a5, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -108 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 32 * s ^ 2), (3, a8, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11816 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a9, (-6), fun _ => 0), (13, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -97 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a13, 0, fun s => 24 * s ^ 2), (6, a14, (-6), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 10161 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a17, 0, fun _ => 0), (24, a18, 0, fun _ => 0), (34, a19, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -55 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b0, (-4), fun _ => 0), (26, b1, 0, fun s => 3 * s ^ 2), (2, b2, (-2), fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 64 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 32 * s ^ 2), (3, b5, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 307 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b6, (-4), fun _ => 0), (13, b7, 0, fun _ => 0), (34, b8, 0, fun _ => 0), (48, b9, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 32 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b10, (-8), fun s => 24 * s ^ 2), (6, b11, 4, fun _ => 0), (34, b12, 0, fun _ => 0), (48, b13, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 58 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b14, (-8), fun _ => 0), (24, b15, 0, fun _ => 0), (34, b16, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 8395 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 821017 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 49691 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq38 : q 38 = 45) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_40 : q 34 ≠ 40) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 40)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 40) = false := beq_false_of_ne (fun e => hne_34_40 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 870708 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 2563 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 5617 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m5 (q 12) + m6 (q 25)) - 48 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (6 + X (q 12) + X (q 25)) ^ 2 + (0 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_45, Yf_45]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 1199 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (1 * Sx q 3 ^ 2) ≤ 5263 := by
    convert chainVal_zero_le_dpList xq sx0 5263 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_45, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2) ≤ -108 := by
    convert chainVal_zero_le_dpList xq sx1 (-108) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_45, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (32 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 11816 := by
    convert chainVal_zero_le_dpList xq sx2 11816 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ -97 := by
    convert chainVal_zero_le_dpList xq sx3 (-97) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (24 * Sx q 14 ^ 2) ≤ 10161 := by
    convert chainVal_zero_le_dpList xq sx4 10161 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_5 : (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ -55 := by
    convert chainVal_zero_le_dpList xq sx5 (-55) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcy_1 : (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) - (3 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList yq sy1 64 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_45, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) - (32 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 307 := by
    convert chainVal_zero_le_dpList yq sy2 307 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b6 (yq 6) + b7 (yq 13) + b8 (yq 34) + b9 (yq 48)) - (0) ≤ 32 := by
    convert chainVal_zero_le_dpList yq sy3 32 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b10 (yq 13) + b11 (yq 6) + b12 (yq 34) + b13 (yq 48)) - (24 * Sy q 14 ^ 2) ≤ 58 := by
    convert chainVal_zero_le_dpList yq sy4 58 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_5 : (b14 (yq 4) + b15 (yq 24) + b16 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 8395 := by
    convert chainVal_zero_le_dpList yq sy5 8395 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 12) + m6 (q 25)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) + (b0 (yq 8) + b1 (yq 26) + b2 (yq 2)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 3)) + (b6 (yq 6) + b7 (yq 13) + b8 (yq 34) + b9 (yq 48)) + (b10 (yq 13) + b11 (yq 6) + b12 (yq 34) + b13 (yq 48)) + (b14 (yq 4) + b15 (yq 24) + b16 (yq 34)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b2 (yq 2)) + (a8 (xq 3) + b5 (yq 3)) + (a17 (xq 4) + b14 (yq 4)) + 0 + (a9 (xq 6) + a14 (xq 6) + b6 (yq 6) + b11 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a3 (xq 8) + b0 (yq 8)) + 0 + (m4 (q 10)) + 0 + (m5 (q 12)) + (a10 (xq 13) + a13 (xq 13) + b7 (yq 13) + b10 (yq 13)) + 0 + (m0 (q 15) + m7 (q 15) + a6 (xq 15) + b3 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a18 (xq 24) + b15 (yq 24)) + (m6 (q 25)) + (m3 (q 26) + a2 (xq 26) + a4 (xq 26) + b1 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a7 (xq 31) + b4 (yq 31)) + 0 + (m10 (q 33)) + (a11 (xq 34) + a15 (xq 34) + a19 (xq 34) + b8 (yq 34) + b12 (yq 34) + b16 (yq 34)) + 0 + 0 + (m12 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a12 (xq 48) + a16 (xq 48) + b9 (yq 48) + b13 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 48 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 3 ^ 2 + 3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2 + 32 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 24 * Sx q 14 ^ 2 + 16 * Sx q 5 ^ 2 + 3 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 32 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 14 ^ 2 + 16 * Sy q 5 ^ 2) + 864 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-868) (-676) 0 (-133) 0 4840 0) (f7 4356 0 5000 0 8372 (-1100) 0) (f7 5640 1 (-668) 8476 (-524) 8580 7644) (f7 5320 (-420) 14472 (-532) 404 0 6280) (f7 (-868) 10244 (-868) 896 4356 (-156) 588) (f7 14616 (-868) (-140) 3744 9828 (-868) 14760) (f7 (-868) 8164 8892 156 (-868) 16200 (-468))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3516 2276 1908 2268 3504 0) (f7 0 2280 1260 1064 1260 2264 4500) (f7 0 1920 1064 868 1064 1908 3996) (f7 0 2280 1260 1064 1260 2264 4500) (f7 0 3516 2276 1924 2268 0 0) (f7 0 0 0 4008 4591 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 448 336 (-569) 0 64 0) (f7 0 336 224 144 96 16 (-32)) (f7 0 (-532) 144 64 16 0 (-48)) (f7 0 208 (-1251) 16 (-32) (-48) (-32)) (f7 0 192 80 0 (-48) 0 0) (f7 0 0 0 16 (-32) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 75 432 352 240 160 0) (f7 0 432 320 240 192 (-300) 64) (f7 0 (-549) (-1479) 160 (-1569) 96 48) (f7 0 304 192 112 64 48 64) (f7 0 288 176 96 48 0 0) (f7 0 0 0 112 64 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-32) 36 (-200) (-60) (-36) 0) (f7 0 (-60) (-364) (-620) (-380) (-60) (-52)) (f7 0 (-196) 8 (-920) (-76) (-52) (-76)) (f7 0 8 (-332) (-40) (-348) (-28) (-52)) (f7 0 0 (-24) (-16) 8 0 0) (f7 0 0 0 (-40) (-64) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 648 764 692 668 644 0) (f7 0 752 692 0 240 620 628) (f7 0 680 656 (-240) 0 596 604) (f7 0 656 272 16 256 620 596) (f7 0 680 656 632 656 0 0) (f7 0 0 0 640 664 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 300 180 140 180 300 0) (f7 0 20 (-100) (-140) (-100) 20 220) (f7 0 (-180) (-300) (-340) (-300) (-180) 20) (f7 0 (-300) (-420) (-460) (-420) (-300) (-100)) (f7 0 (-340) (-460) (-500) (-460) 0 0) (f7 0 0 0 (-460) (-420) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 456 600 552 600 316 0) (f7 0 520 528 480 520 536 0) (f7 0 540 480 232 480 624 164) (f7 0 520 528 480 520 536 0) (f7 0 304 672 536 532 0 0) (f7 0 0 0 152 (-91) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-432) (-492) (-540) (-492) (-348) 0) (f7 0 (-504) (-552) (-520) (-792) (-488) (-88)) (f7 0 (-580) (-1032) (-1272) (-424) (-568) (-476)) (f7 0 (-504) (-792) (-1032) (-360) (-488) (-544)) (f7 0 (-432) (-500) (-584) (-492) 0 0) (f7 0 0 0 (-488) (-635) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-81) 0 0 (-395) 0 0) (f7 0 (-688) 0 (-1824) (-1437) 0 0) (f7 0 0 0 (-2088) (-1701) (-835) 0) (f7 0 0 0 0 (-1309) (-603) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-903) 0 0 0 0) (f7 0 (-821) (-1475) 0 0 0 0) (f7 0 0 0 0 0 (-560) 0) (f7 0 0 (-1347) (-1696) 0 (-348) 0) (f7 0 0 (-567) 0 (-521) 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-256) 12 76 20 0 0) (f7 0 8 72 (-72) 56 24 88) (f7 0 44 108 84 (-72) 84 148) (f7 0 8 72 136 84 24 88) (f7 0 (-52) 12 40 20 0 0) (f7 0 0 0 (-424) (-683) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 40 (-20) (-72) (-12) 52 0) (f7 0 (-24) (-84) (-136) (-264) (-8) 56) (f7 0 (-84) (-20) (-712) (-108) (-44) (-60)) (f7 0 (-24) (-56) (-488) (-264) (-8) (-144)) (f7 0 0 (-20) (-76) (-12) 0 0) (f7 0 0 0 (-72) 52 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-272) (-52) (-24) (-44) (-260) 0) (f7 0 (-56) (-56) 92 (-56) (-40) 32) (f7 0 0 (-200) (-344) (-200) (-24) (-412)) (f7 0 (-56) (-56) (-200) (-56) (-40) (-576)) (f7 0 (-272) (-52) (-40) (-44) 0 0) (f7 0 0 0 (-424) (-667) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 112 44 (-24) 52 124 0) (f7 0 40 (-248) (-488) 0 56 0) (f7 0 (-36) (-488) (-728) (-488) 0 72) (f7 0 40 (-248) (-488) (-248) 56 0) (f7 0 112 44 (-20) 52 0 0) (f7 0 0 0 56 (-91) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-120) 84 40 16 (-108) 0) (f7 0 0 40 (-48) (-96) 16 0) (f7 0 (-12) (-272) (-448) (-272) 0 0) (f7 0 0 92 88 0 16 (-360)) (f7 0 (-120) 4 92 12 0 0) (f7 0 0 0 (-240) (-451) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 (-12) (-192) (-4) 84 0) (f7 0 (-16) (-480) (-752) (-480) (-4) 88) (f7 0 (-204) 88 (-1024) (-752) (-192) 60) (f7 0 (-16) (-480) 48 (-480) (-80) 88) (f7 0 72 (-92) (-208) (-84) 0 0) (f7 0 0 0 48 4 0 0)
private def a0 : Fin 7 → ℤ := f7 (-572) (-580) (-588) (-596) (-604) (-612) (-620)
private def a1 : Fin 7 → ℤ := f7 16 8 0 (-8) (-92) (-24) (-32)
private def a2 : Fin 7 → ℤ := f7 32 24 16 8 0 (-8) (-16)
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 (-16) (-492)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 60 60 0 60 60 60 60
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 (-8) 0 (-8) 0 8 16 24
private def b4 : Fin 7 → ℤ := f7 (-644) (-636) (-644) (-636) (-628) (-620) (-612)
private def b5 : Fin 7 → ℤ := f7 (-40) (-16) (-8) (-16) (-8) 0 8
private def a6 : Fin 7 → ℤ := f7 1021 981 1196 1156 1196 1156 1196
private def a7 : Fin 7 → ℤ := f7 (-135) 80 40 (-20) 40 0 40
private def a8 : Fin 7 → ℤ := f7 8 0 8 0 8 32 (-160)
private def b6 : Fin 7 → ℤ := f7 (-269) (-224) (-45) 0 45 91 136
private def b7 : Fin 7 → ℤ := f7 (-105) 73 119 164 209 0 300
private def b8 : Fin 7 → ℤ := f7 (-239) (-215) (-201) (-223) (-195) (-81) (-371)
private def a9 : Fin 7 → ℤ := f7 (-208) 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 (-208) (-208) 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 (-208) 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 (-464) (-460) (-456) (-452) (-448) (-444) (-440)
private def b10 : Fin 7 → ℤ := f7 (-24) (-20) (-16) (-12) (-8) (-4) 0
private def b11 : Fin 7 → ℤ := f7 (-20) (-16) (-12) (-8) (-4) 0 4
private def b12 : Fin 7 → ℤ := f7 (-20) 8 12 16 20 24 28
private def a13 : Fin 7 → ℤ := f7 1372 1252 1180 1152 1180 1252 1372
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-280)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 792 480 216 0 (-168) (-288) (-360)
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-280)
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 (-16) 0 (-16) 0 (-16) (-4) (-20)
private def a18 : Fin 7 → ℤ := f7 0 16 0 16 0 12 (-384)
private def a19 : Fin 7 → ℤ := f7 (-60) (-12) 0 (-16) (-12) (-16) 0
private def b17 : Fin 7 → ℤ := f7 (-544) (-560) (-564) (-548) (-564) (-548) (-596)
private def b18 : Fin 7 → ℤ := f7 (-28) (-32) (-48) (-32) (-48) (-32) (-80)
private def b19 : Fin 7 → ℤ := f7 96 48 0 (-16) 0 (-16) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => a17 (xIdx s) + b17 (yIdx s)
  | 6 => a9 (xIdx s) + a14 (xIdx s) + b9 (yIdx s) + b14 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m4 s
  | 12 => m5 s
  | 13 => a10 (xIdx s) + a13 (xIdx s) + b10 (yIdx s) + b13 (yIdx s)
  | 15 => m0 s + m7 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a18 (xIdx s) + b18 (yIdx s)
  | 25 => m6 s
  | 26 => m3 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m1 s + m8 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m10 s
  | 34 => a11 (xIdx s) + a15 (xIdx s) + a19 (xIdx s) + b11 (yIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 37 => m12 s
  | 45 => m14 s
  | 48 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 40 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 580 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -500 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 12 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun s => 2 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -620 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun _ => 0), (2, a5, (-2), fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 60 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 8 * s ^ 2), (3, a8, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1204 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a9, (-6), fun _ => 0), (13, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a13, 0, fun s => 6 * s ^ 2), (6, a14, (-6), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1156 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a17, 0, fun _ => 0), (24, a18, 0, fun _ => 0), (34, a19, 0, fun s => 4 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 2, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -628 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun s => 8 * s ^ 2), (3, b8, 4, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 91 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b9, (-4), fun _ => 0), (13, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 1 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -448 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b13, (-8), fun s => 6 * s ^ 2), (6, b14, 4, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -384 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b17, (-8), fun _ => 0), (24, b18, 0, fun _ => 0), (34, b19, 0, fun s => 4 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -596 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 160936 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 68131 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq38 : q 38 = 40) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 229067 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 580 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -500 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m5 (q 12) + m6 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (4 + X (q 12) + X (q 25)) ^ 2 + (4 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_40, Yf_40]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (2 * Sx q 3 ^ 2) ≤ -620 := by
    convert chainVal_zero_le_dpList xq sx0 (-620) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_40, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (0) ≤ 60 := by
    convert chainVal_zero_le_dpList xq sx1 60 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 1204 := by
    convert chainVal_zero_le_dpList xq sx2 1204 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (6 * Sx q 14 ^ 2) ≤ 1156 := by
    convert chainVal_zero_le_dpList xq sx4 1156 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_5 : (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) - (4 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (2 * Sy q 3 ^ 2) ≤ -628 := by
    convert chainVal_zero_le_dpList yq sy1 (-628) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_40, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 91 := by
    convert chainVal_zero_le_dpList yq sy2 91 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) - (1 * Sy q 7 ^ 2) ≤ -448 := by
    convert chainVal_zero_le_dpList yq sy3 (-448) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (6 * Sy q 14 ^ 2) ≤ -384 := by
    convert chainVal_zero_le_dpList yq sy4 (-384) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_5 : (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) - (4 * Sy q 5 ^ 2) ≤ -596 := by
    convert chainVal_zero_le_dpList yq sy5 (-596) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 12) + m6 (q 25)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) + (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (a17 (xq 4) + b17 (yq 4)) + 0 + (a9 (xq 6) + a14 (xq 6) + b9 (yq 6) + b14 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m4 (q 10)) + 0 + (m5 (q 12)) + (a10 (xq 13) + a13 (xq 13) + b10 (yq 13) + b13 (yq 13)) + 0 + (m0 (q 15) + m7 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a18 (xq 24) + b18 (yq 24)) + (m6 (q 25)) + (m3 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m10 (q 33)) + (a11 (xq 34) + a15 (xq 34) + a19 (xq 34) + b11 (yq 34) + b15 (yq 34) + b19 (yq 34)) + 0 + 0 + (m12 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a12 (xq 48) + a16 (xq 48) + b12 (yq 48) + b16 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2 + 6 * Sx q 14 ^ 2 + 4 * Sx q 5 ^ 2 + 2 * Sy q 3 ^ 2 + 8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2 + 1 * Sy q 7 ^ 2 + 6 * Sy q 14 ^ 2 + 4 * Sy q 5 ^ 2) + 216 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-4022) (-3638) (-3526) (-2562) 0 9680 (-3218)) (f7 8712 0 10000 0 16744 (-3542) 0) (f7 11280 1 (-3558) 16952 (-2854) 17160 15288) (f7 10640 (-3878) 28944 (-3386) (-2390) (-2436) 12560) (f7 (-4022) 20488 (-4022) 0 8712 (-2678) 0) (f7 29232 (-4022) (-3062) 7488 19656 (-4022) 29520) (f7 (-4022) 16328 17784 (-1238) (-4022) 32400 (-3138))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 9350 6878 6130 6798 9270 0) (f7 0 6878 4806 4414 4806 6798 11318) (f7 0 6150 4414 4022 4414 6130 10302) (f7 0 6878 4806 4414 4806 6798 11318) (f7 0 0 6878 6130 6798 9270 0) (f7 0 0 0 10402 11481 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 935 647 423 199 39 0) (f7 0 775 487 263 (-2566) (-57) (-153)) (f7 0 615 391 (-3845) 7 (-89) (-185)) (f7 0 519 295 135 (-2566) (-121) (-153)) (f7 0 0 263 103 7 (-89) 0) (f7 0 0 0 135 39 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1177 889 601 377 217 0) (f7 0 953 729 505 281 (-1078) 25) (f7 0 793 (-2722) 409 (-3077) 89 (-39)) (f7 0 697 473 (-2979) 217 121 25) (f7 0 0 441 281 (-821) 153 0) (f7 0 0 0 313 217 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2240) (-2354) (-2392) (-2448) (-2240) 0) (f7 0 (-2354) (-3034) (-2506) (-2468) (-2354) (-2240)) (f7 0 (-2392) (-2506) (-2544) (-2506) (-2392) (-2246)) (f7 0 (-2412) (-2468) (-2506) (-2468) (-2354) (-2284)) (f7 0 0 (-2488) (-2450) (-2354) (-2208) 0) (f7 0 0 0 (-2474) (-2436) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 228 114 76 114 228 0) (f7 0 114 (-670) (-38) 0 114 228) (f7 0 76 (-38) (-1620) (-38) 76 204) (f7 0 38 0 (-38) 0 114 166) (f7 0 0 (-38) 0 114 260 0) (f7 0 0 0 (-6) 32 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1682) (-1922) (-2002) (-1922) (-1682) 0) (f7 0 (-2242) (-2482) (-2562) (-2482) (-2242) (-1842)) (f7 0 (-2642) (-2882) (-2962) (-2882) (-2642) (-2242)) (f7 0 (-2882) (-3122) (-3202) (-3122) (-2882) (-2482)) (f7 0 0 (-3202) (-3282) (-3202) (-2962) 0) (f7 0 0 0 (-3202) (-3122) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 160 64 144 240 240 0) (f7 0 64 96 0 96 144 (-976)) (f7 0 112 0 (-480) 0 144 (-144)) (f7 0 64 96 0 96 240 (-976)) (f7 0 0 64 132 144 (-288) 0) (f7 0 0 0 (-740) (-1139) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 240 (-48) (-144) (-48) 96 0) (f7 0 (-128) (-48) (-1152) (-672) (-48) (-96)) (f7 0 144 (-1152) (-1632) (-1152) (-144) (-64)) (f7 0 (-128) (-672) (-1152) (-672) (-48) 32) (f7 0 0 240 (-252) (-48) 240 0) (f7 0 0 0 (-164) (-371) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-768) (-2699) 0 0 0 0) (f7 0 0 0 0 (-3261) (-1579) 0) (f7 0 0 0 (-3292) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-1357) (-367) 0) (f7 0 (-1401) 0 (-3484) (-2669) 0 0) (f7 0 (-1593) 0 0 0 0 0) (f7 0 0 (-2507) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-608) (-80) 48 0 128 0) (f7 0 (-80) 48 (-208) 48 0 0) (f7 0 0 176 304 0 112 (-912)) (f7 0 (-80) 48 176 48 0 0) (f7 0 0 (-80) 48 0 (-48) 0) (f7 0 0 0 (-1012) (-1443) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 48 0 (-48) 80 208 0) (f7 0 0 (-48) (-896) (-448) 80 (-240)) (f7 0 (-112) (-896) (-1344) (-176) (-48) 128) (f7 0 0 (-448) (-896) (-448) 80 208) (f7 0 0 0 (-92) 80 208 0) (f7 0 0 0 (-164) 208 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-768) (-624) (-480) (-544) (-400) 0) (f7 0 (-624) (-480) (-336) (-400) (-544) (-1664)) (f7 0 (-480) (-336) (-192) (-336) (-400) (-256)) (f7 0 (-624) (-480) (-336) (-400) (-544) (-1664)) (f7 0 0 (-624) (-480) (-544) (-976) 0) (f7 0 0 0 (-1428) (-400) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 688 544 480 624 768 0) (f7 0 544 0 (-480) 0 624 768) (f7 0 400 (-480) 480 336 480 608) (f7 0 544 0 336 0 624 464) (f7 0 0 544 480 624 768 0) (f7 0 0 0 624 768 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 480 720 896 960 1136 0) (f7 0 720 896 208 896 960 0) (f7 0 816 1072 (-144) 1072 1136 272) (f7 0 720 896 208 560 800 0) (f7 0 0 720 896 800 624 0) (f7 0 0 0 1072 (-163) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-624) (-800) (-896) (-720) (-544) 0) (f7 0 (-960) (-896) (-2240) (-896) (-880) (-544)) (f7 0 (-1136) (-2240) (-2784) (-1072) (-896) (-640)) (f7 0 (-960) (-896) (-720) (-896) (-720) (-544)) (f7 0 0 (-960) (-896) (-720) (-544) 0) (f7 0 0 0 (-720) (-544) 0 0)
private def a0 : Fin 7 → ℤ := f7 36 20 4 20 0 (-32) (-48)
private def a1 : Fin 7 → ℤ := f7 54 70 2 0 2 18 2
private def a2 : Fin 7 → ℤ := f7 68 52 32 16 0 16 (-16)
private def b0 : Fin 7 → ℤ := f7 (-168) (-64) (-64) 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-168) (-104) (-104) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 (-164) 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 50 20 10 0 10 40 14
private def a4 : Fin 7 → ℤ := f7 16 6 (-52) (-30) (-20) 10 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 160 144 96 48 0 (-16) (-64)
private def b4 : Fin 7 → ℤ := f7 160 144 96 48 0 (-16) (-64)
private def b5 : Fin 7 → ℤ := f7 176 128 80 32 16 (-32) (-80)
private def a6 : Fin 7 → ℤ := f7 80 160 80 0 80 0 80
private def a7 : Fin 7 → ℤ := f7 80 160 80 0 80 0 80
private def a8 : Fin 7 → ℤ := f7 16 0 16 0 16 64 (-532)
private def b6 : Fin 7 → ℤ := f7 (-1343) (-1165) (-355) (-177) 0 177 355
private def b7 : Fin 7 → ℤ := f7 (-1520) (-709) (-532) (-355) (-177) 0 177
private def b8 : Fin 7 → ℤ := f7 (-468) (-452) (-404) (-324) (-356) (-99) (-147)
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 (-6) (-6) (-6) (-6) (-6) (-6) (-6)
private def a11 : Fin 7 → ℤ := f7 (-1298) (-1298) (-1298) (-1298) (-1298) (-1298) (-1298)
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 (-80) (-20) (-20) 0 60 80 100
private def b10 : Fin 7 → ℤ := f7 (-200) (-160) (-140) (-100) (-931) (-60) 0
private def b11 : Fin 7 → ℤ := f7 (-80) (-20) 20 40 60 120 120
private def b12 : Fin 7 → ℤ := f7 (-200) (-100) (-100) (-80) (-20) 0 (-20)
private def a13 : Fin 7 → ℤ := f7 432 192 48 0 48 192 432
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 1584 960 432 0 (-336) (-576) (-720)
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 12 24 12 0 12 24 (-848)
private def a18 : Fin 7 → ℤ := f7 (-12) 0 (-12) (-24) (-12) 0 (-12)
private def a19 : Fin 7 → ℤ := f7 (-148) 12 (-12) (-12) (-12) 12 0
private def b17 : Fin 7 → ℤ := f7 (-3398) (-3430) (-3442) (-3434) (-3422) (-3410) (-3506)
private def b18 : Fin 7 → ℤ := f7 12 0 (-32) (-24) (-12) 0 (-96)
private def b19 : Fin 7 → ℤ := f7 224 128 32 0 12 24 32
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => a17 (xIdx s) + b17 (yIdx s)
  | 6 => a9 (xIdx s) + a14 (xIdx s) + b9 (yIdx s) + b14 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m4 s
  | 12 => m5 s
  | 13 => a10 (xIdx s) + a13 (xIdx s) + b10 (yIdx s) + b13 (yIdx s)
  | 15 => m0 s + m7 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a18 (xIdx s) + b18 (yIdx s)
  | 25 => m6 s
  | 26 => m3 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m1 s + m8 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m10 s
  | 34 => a11 (xIdx s) + a15 (xIdx s) + a19 (xIdx s) + b11 (yIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 37 => m12 s
  | 45 => m14 s
  | 48 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 36 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 9 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -2268 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 20 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -3282 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 24 * ((4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 38 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun s => 2 * s ^ 2), (2, a5, (-2), fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 18 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 16 * s ^ 2), (3, a8, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 96 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a9, (-6), fun _ => 0), (13, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -1304 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a13, 0, fun s => 12 * s ^ 2), (6, a14, (-6), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a17, 0, fun _ => 0), (24, a18, 0, fun _ => 0), (34, a19, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 12 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-10), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, (-6), fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -16 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun s => 16 * s ^ 2), (3, b8, 4, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -354 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b9, (-4), fun _ => 0), (13, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b13, (-8), fun s => 12 * s ^ 2), (6, b14, 4, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -768 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b17, (-8), fun _ => 0), (24, b18, 0, fun _ => 0), (34, b19, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -3410 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 266311 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 202857 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq38 : q 38 = 36) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 469168 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -2268 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -3282 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m5 (q 12) + m6 (q 25)) - 24 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (4 + X (q 12) + X (q 25)) ^ 2 + (-4 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_36, Yf_36]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (4 * Sx q 3 ^ 2) ≤ 38 := by
    convert chainVal_zero_le_dpList xq sx0 38 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_36, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (2 * Sx q 9 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList xq sx1 18 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (16 * Sx q 16 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx2 96 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) - (0) ≤ -1304 := by
    convert chainVal_zero_le_dpList xq sx3 (-1304) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (12 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_5 : (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx5 12 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (4 * Sy q 3 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList yq sy1 (-16) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_36, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (16 * Sy q 16 ^ 2 + 4 * Sy q 4 ^ 2) ≤ -354 := by
    convert chainVal_zero_le_dpList yq sy2 (-354) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (12 * Sy q 14 ^ 2) ≤ -768 := by
    convert chainVal_zero_le_dpList yq sy4 (-768) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_5 : (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ -3410 := by
    convert chainVal_zero_le_dpList yq sy5 (-3410) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 12) + m6 (q 25)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (a9 (xq 6) + a10 (xq 13) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 13) + a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 4) + a18 (xq 24) + a19 (xq 34)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) + (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (a17 (xq 4) + b17 (yq 4)) + 0 + (a9 (xq 6) + a14 (xq 6) + b9 (yq 6) + b14 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m4 (q 10)) + 0 + (m5 (q 12)) + (a10 (xq 13) + a13 (xq 13) + b10 (yq 13) + b13 (yq 13)) + 0 + (m0 (q 15) + m7 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a18 (xq 24) + b18 (yq 24)) + (m6 (q 25)) + (m3 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m10 (q 33)) + (a11 (xq 34) + a15 (xq 34) + a19 (xq 34) + b11 (yq 34) + b15 (yq 34) + b19 (yq 34)) + 0 + 0 + (m12 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a12 (xq 48) + a16 (xq 48) + b12 (yq 48) + b16 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 3 ^ 2 + 2 * Sx q 9 ^ 2 + 16 * Sx q 16 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 14 ^ 2 + 8 * Sx q 5 ^ 2 + 4 * Sy q 3 ^ 2 + 16 * Sy q 16 ^ 2 + 4 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 12 * Sy q 14 ^ 2 + 8 * Sy q 5 ^ 2) + 432 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-1218) (-1026) 0 (-592) 0 4840 0) (f7 4356 (-266) 5000 0 8372 (-754) 1) (f7 5640 1 (-1026) 8476 (-890) 8580 7644) (f7 5320 (-1235) 14472 (-1555) (-610) 0 6280) (f7 (-1218) 10244 (-1218) (-834) 4356 (-490) 1) (f7 14616 (-1218) (-466) 4212 9828 (-1218) 14760) (f7 (-1218) 8164 8892 255 (-1218) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3906 2646 2258 2590 3850 0) (f7 0 2646 1610 1414 1610 2590 4956) (f7 0 2283 1414 1218 1414 2227 0) (f7 0 2646 1610 1414 1610 2590 4956) (f7 0 3906 2646 2274 2590 3851 0) (f7 0 0 0 4415 4946 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-919) (-1063) (-1207) (-1319) (-1399) 0) (f7 0 (-1031) (-1143) (-1255) (-1367) (-1933) (-1495)) (f7 0 (-1763) (-1223) (-1303) (-1383) (-2095) 0) (f7 0 (-1159) (-1271) (-1351) (-1399) (-1447) (-1495)) (f7 0 (-1175) (-1287) (-1367) (-1415) (-1431) 0) (f7 0 0 0 (-1351) (-1399) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1975 1831 1719 1607 1527 0) (f7 0 1895 1751 1639 330 1479 1431) (f7 0 1815 1703 1591 0 1463 0) (f7 0 1767 1655 1575 1495 993 1431) (f7 0 1751 1639 1559 1511 1463 0) (f7 0 0 0 1575 1527 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 56 (-136) (-88) (-112) (-88) 0) (f7 0 (-80) (-384) (-112) (-136) (-112) (-120)) (f7 0 (-128) (-112) (-136) (-112) (-160) 0) (f7 0 (-16) (-88) (-112) (-88) (-48) (-120)) (f7 0 56 (-16) (-40) (-16) 24 0) (f7 0 0 0 0 24 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-266) (-338) (-538) (-434) (-410) 0) (f7 0 (-338) (-714) (-434) (-458) (-434) (-443)) (f7 0 (-362) (-434) (-458) (-434) (-410) 0) (f7 0 (-338) (-650) (-434) (-410) (-371) (-443)) (f7 0 (-266) (-346) (-362) (-338) (-299) 0) (f7 0 0 0 (-322) (-298) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-50) (-170) (-210) (-170) (-50) 0) (f7 0 (-330) (-450) (-490) (-450) (-330) (-130)) (f7 0 (-530) (-650) (-690) (-650) (-530) 0) (f7 0 (-650) (-770) (-810) (-770) (-650) (-450)) (f7 0 (-690) (-810) (-850) (-810) (-690) 0) (f7 0 0 0 (-810) (-770) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-432) (-192) (-144) 0 (-376) 0) (f7 0 (-192) (-176) (-320) (-176) 0 (-801)) (f7 0 (-144) (-192) (-464) (-320) 0 0) (f7 0 (-192) (-176) (-96) 48 0 0) (f7 0 (-432) (-192) (-160) 0 0 0) (f7 0 0 0 (-600) (-791) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 192 144 96 200 248 0) (f7 0 144 192 (-368) (-128) 624 15) (f7 0 192 (-368) (-608) (-368) 576 0) (f7 0 176 (-128) (-368) (-128) 200 15) (f7 0 192 240 288 200 672 0) (f7 0 0 0 432 576 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 338 (-95) (-240) 23 486 0) (f7 0 (-84) 486 (-1142) (-743) 486 486) (f7 0 486 486 (-1424) 486 486 0) (f7 0 44 (-645) (-1046) (-711) 0 486) (f7 0 486 486 486 486 486 0) (f7 0 0 0 486 486 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-549) (-726) 0 0 0) (f7 0 (-570) (-1227) 0 0 0 0) (f7 0 (-652) (-1509) 0 0 0 0) (f7 0 (-442) 0 (-1532) (-1165) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-288) 0 64 56 (-232) 0) (f7 0 0 64 56 120 56 (-689)) (f7 0 40 0 (-192) 128 112 0) (f7 0 0 64 128 64 56 120) (f7 0 (-288) 0 48 56 (-232) 0) (f7 0 0 0 (-472) 120 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-56) (-56) (-64) 0 64 0) (f7 0 (-56) (-64) (-504) (-280) 0 (-265)) (f7 0 (-112) (-128) (-728) 0 (-40) 0) (f7 0 (-56) (-280) (-56) (-280) 0 (-265)) (f7 0 (-56) (-56) (-104) 0 64 0) (f7 0 0 0 (-144) (-255) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-296) (-56) 16 0 (-240) 0) (f7 0 (-56) 16 (-184) 24 0 0) (f7 0 16 88 (-328) (-184) 24 0) (f7 0 (-56) 16 88 (-40) 0 0) (f7 0 (-296) (-56) (-24) 0 (-72) 0) (f7 0 0 0 (-464) (-655) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 0 (-48) 56 128 0) (f7 0 0 (-16) (-512) (-272) 56 (-129)) (f7 0 (-24) 48 (-752) (-512) (-16) 0) (f7 0 0 (-272) (-512) (-272) 56 128) (f7 0 48 0 (-16) 56 128 0) (f7 0 0 0 (-24) 128 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 305 449 465 505 361 0) (f7 0 449 369 681 369 505 0) (f7 0 441 529 769 193 497 0) (f7 0 449 537 681 593 505 593) (f7 0 305 449 449 505 361 0) (f7 0 0 0 169 10 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-417) (-505) (-641) (-505) (-361) 0) (f7 0 (-561) (-929) (-1201) (-593) (-449) (-361)) (f7 0 (-665) (-1201) (-1473) (-1201) (-441) 0) (f7 0 (-505) (-929) (-681) (-929) (-505) (-361)) (f7 0 (-417) (-505) (-593) (-505) (-361) 0) (f7 0 0 0 (-377) (-361) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-994) (-1002) (-922) (-922) (-922) (-922) (-1403)
private def a1 : Fin 7 → ℤ := f7 (-80) 0 (-8) 0 (-8) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-81)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 40 0 (-40) (-80) (-104) (-112) (-152)
private def a4 : Fin 7 → ℤ := f7 152 112 72 32 8 0 (-40)
private def a5 : Fin 7 → ℤ := f7 72 32 8 (-16) (-24) (-64) (-104)
private def b3 : Fin 7 → ℤ := f7 (-56) (-32) (-24) 0 24 56 64
private def b4 : Fin 7 → ℤ := f7 (-112) (-88) (-80) (-56) (-32) 0 8
private def b5 : Fin 7 → ℤ := f7 (-88) (-48) (-16) 8 16 40 64
private def a6 : Fin 7 → ℤ := f7 1552 1606 1660 1606 1660 1713 1767
private def a7 : Fin 7 → ℤ := f7 (-54) 0 54 0 54 108 162
private def a8 : Fin 7 → ℤ := f7 (-122) (-130) (-122) (-130) (-122) (-146) (-186)
private def b6 : Fin 7 → ℤ := f7 (-388) (-291) (-194) (-97) 0 97 194
private def b7 : Fin 7 → ℤ := f7 (-388) (-291) (-194) (-97) 0 97 194
private def b8 : Fin 7 → ℤ := f7 0 8 32 72 128 193 265
private def b9 : Fin 7 → ℤ := f7 (-834) (-814) (-826) (-814) (-794) (-783) (-1364)
private def b10 : Fin 7 → ℤ := f7 (-32) (-20) (-16) (-12) 0 12 32
private def b11 : Fin 7 → ℤ := f7 782 786 790 802 814 834 822
private def b12 : Fin 7 → ℤ := f7 (-886) (-802) (-814) (-802) (-782) (-770) (-806)
private def a9 : Fin 7 → ℤ := f7 192 1 0 (-24) 0 72 192
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-336)
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 1412 1112 860 656 500 392 332
private def b14 : Fin 7 → ℤ := f7 (-24) (-12) 0 12 24 36 48
private def b15 : Fin 7 → ℤ := f7 (-48) (-12) 0 12 24 36 48
private def b16 : Fin 7 → ℤ := f7 (-108) (-24) (-12) 0 12 0 (-36)
private def a13 : Fin 7 → ℤ := f7 (-8) 8 0 24 16 8 24
private def a14 : Fin 7 → ℤ := f7 (-16) 0 0 16 8 0 16
private def a15 : Fin 7 → ℤ := f7 (-16) 0 (-73) (-408) (-48) 0 16
private def b17 : Fin 7 → ℤ := f7 (-883) (-946) (-890) (-906) (-898) (-890) (-1556)
private def b18 : Fin 7 → ℤ := f7 633 689 625 657 665 673 0
private def b19 : Fin 7 → ℤ := f7 (-569) (-617) (-657) (-673) (-673) (-657) (-673)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => a13 (xIdx s) + b17 (yIdx s)
  | 6 => a10 (xIdx s) + b9 (yIdx s) + b14 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m4 s
  | 12 => m5 s
  | 13 => a9 (xIdx s) + b10 (yIdx s) + b13 (yIdx s)
  | 15 => m0 s + m7 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a14 (xIdx s) + b18 (yIdx s)
  | 25 => m6 s
  | 26 => m3 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m1 s + m8 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m10 s
  | 34 => a11 (xIdx s) + a15 (xIdx s) + b11 (yIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | 37 => m12 s
  | 45 => m14 s
  | 48 => a12 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 27 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -434 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -850 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 12 * ((0 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 486 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -922 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun _ => 0), (2, a5, (-6), fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -136 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 8 * s ^ 2), (3, a8, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1660 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 0, fun s => 6 * s ^ 2), (6, a10, (-6), fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -24 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a13, 0, fun _ => 0), (24, a14, 0, fun _ => 0), (34, a15, 0, fun s => 4 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 24 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 0, fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 4, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -24 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun s => 8 * s ^ 2), (3, b8, 4, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 162 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b9, (-4), fun _ => 0), (13, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 3 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -762 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b13, (-8), fun s => 6 * s ^ 2), (6, b14, 4, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 3 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 320 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b17, (-8), fun _ => 0), (24, b18, 0, fun _ => 0), (34, b19, 0, fun s => 4 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -890 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 152240 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 78086 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq38 : q 38 = 27) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 230326 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -434 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -850 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m5 (q 12) + m6 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (0 + X (q 12) + X (q 25)) ^ 2 + (6 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_27, Yf_27]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 486 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ -922 := by
    convert chainVal_zero_le_dpList xq sx0 (-922) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (2 * Sx q 3 ^ 2) ≤ -136 := by
    convert chainVal_zero_le_dpList xq sx1 (-136) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_27, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 1660 := by
    convert chainVal_zero_le_dpList xq sx2 1660 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_4 : (a9 (xq 13) + a10 (xq 6) + a11 (xq 34) + a12 (xq 48)) - (6 * Sx q 14 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList xq sx4 (-24) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_5 : (a13 (xq 4) + a14 (xq 24) + a15 (xq 34)) - (4 * Sx q 5 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx5 24 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (2 * Sy q 3 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList yq sy1 (-24) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_27, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 162 := by
    convert chainVal_zero_le_dpList yq sy2 162 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ -762 := by
    convert chainVal_zero_le_dpList yq sy3 (-762) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (6 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2) ≤ 320 := by
    convert chainVal_zero_le_dpList yq sy4 320 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) - (4 * Sy q 5 ^ 2) ≤ -890 := by
    convert chainVal_zero_le_dpList yq sy5 (-890) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 12) + m6 (q 25)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (a9 (xq 13) + a10 (xq 6) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 4) + a14 (xq 24) + a15 (xq 34)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) + (b9 (yq 6) + b10 (yq 13) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 13) + b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 4) + b18 (yq 24) + b19 (yq 34)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (a13 (xq 4) + b17 (yq 4)) + 0 + (a10 (xq 6) + b9 (yq 6) + b14 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m4 (q 10)) + 0 + (m5 (q 12)) + (a9 (xq 13) + b10 (yq 13) + b13 (yq 13)) + 0 + (m0 (q 15) + m7 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a14 (xq 24) + b18 (yq 24)) + (m6 (q 25)) + (m3 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m10 (q 33)) + (a11 (xq 34) + a15 (xq 34) + b11 (yq 34) + b15 (yq 34) + b19 (yq 34)) + 0 + 0 + (m12 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a12 (xq 48) + b12 (yq 48) + b16 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2 + 6 * Sx q 14 ^ 2 + 4 * Sx q 5 ^ 2 + 2 * Sy q 3 ^ 2 + 8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2 + 3 * Sy q 7 ^ 2 + 6 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2 + 4 * Sy q 5 ^ 2) + 216 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-2089) (-1705) (-1521) (-1096) 0 9680 0) (f7 8712 (-323) 10000 0 16744 0 (-1)) (f7 11280 1 (-1593) 16952 (-1567) 17160 15288) (f7 10640 (-1279) 28944 (-1587) 164 0 12560) (f7 (-2089) 20488 (-2089) 2093 8712 (-719) 996) (f7 29232 (-2089) (-425) 0 19656 (-2089) 29520) (f7 (-2089) 16328 17784 87 (-2089) 32400 (-1193))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 7401 4920 4144 4831 7303 0) (f7 0 4929 2873 2481 2873 4824 9375) (f7 0 4195 2481 2089 2481 4130 8354) (f7 0 4929 2873 2481 2873 4824 9376) (f7 0 7401 4922 4201 4833 7305 0) (f7 0 0 0 8388 9556 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3095 2807 48 2345 2185 0) (f7 0 2901 2647 2423 (-658) 912 1993) (f7 0 2741 2517 2327 2167 2057 1961) (f7 0 984 2421 2261 2135 913 1993) (f7 0 2040 2389 2229 1168 2101 0) (f7 0 0 0 2261 2165 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1118) 628 404 180 20 0) (f7 0 (-1694) 468 (-3759) (-2823) (-76) (-172)) (f7 0 576 352 148 (-12) (-1639) (-204)) (f7 0 480 256 96 (-44) (-140) (-172)) (f7 0 448 224 64 (-998) (-78) 0) (f7 0 0 0 96 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 40 (-61) (-95) (-258) (-93) 0) (f7 0 (-208) (-725) (-197) (-814) (-127) (-93)) (f7 0 (-95) (-197) (-231) (-197) (-95) (-126)) (f7 0 (-61) (-163) (-1269) (-163) (-61) (-92)) (f7 0 33 (-61) (-319) (-61) 104 0) (f7 0 0 0 0 34 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 133 31 (-369) (-34) 0 0) (f7 0 31 (-807) (-1304) (-71) (-34) 0) (f7 0 (-3) (-104) (-1738) (-104) (-3) (-33)) (f7 0 31 (-679) (-104) (-71) 31 1) (f7 0 126 31 (-3) 31 197 0) (f7 0 0 0 93 127 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 247 7 (-73) 7 247 0) (f7 0 (-313) (-553) (-633) (-553) (-313) 87) (f7 0 (-713) (-953) (-1033) (-953) (-713) (-313)) (f7 0 (-953) (-1193) (-1273) (-1193) (-953) (-553)) (f7 0 (-1033) (-1273) (-1353) (-1273) (-1033) 0) (f7 0 0 0 (-1273) (-1193) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1806 1806 1806 1806 1806 0) (f7 0 1806 1806 1806 1806 1806 1806) (f7 0 1806 1806 1806 1806 1806 1806) (f7 0 1806 1806 1806 1806 1806 1806) (f7 0 1806 1806 1806 1806 1806 0) (f7 0 0 0 1806 1806 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1088) (-1823) 448 (-1400) (-256) 0) (f7 0 (-1918) (-3113) (-3760) 64 0 64) (f7 0 192 0 (-4416) 0 (-64) (-27)) (f7 0 0 (-2886) (-256) (-192) 0 64) (f7 0 (-64) (-256) (-1821) (-256) (-192) 0) (f7 0 0 0 (-256) (-192) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 960 (-1809) (-2073) 256 192 0) (f7 0 512 (-3099) 256 64 0 64) (f7 0 192 (-3735) (-4402) 0 (-64) 0) (f7 0 0 (-2886) (-256) (-192) 0 64) (f7 0 (-637) (-1438) (-1821) (-256) (-192) 0) (f7 0 0 0 (-256) (-192) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-624) (-86) 42 3 (-118) 0) (f7 0 (-96) 32 170 131 10 138) (f7 0 32 (-240) 32 0 115 0) (f7 0 (-96) 32 (-240) 32 10 0) (f7 0 (-624) (-89) 32 0 (-38) 0) (f7 0 0 0 (-963) (-1482) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 38 0 (-64) 89 217 0) (f7 0 (-10) (-474) 96 (-32) 96 224) (f7 0 (-115) (-922) (-1370) (-922) (-32) (-74)) (f7 0 (-10) (-474) (-922) (-474) 96 (-256)) (f7 0 118 (-3) (-42) 86 214 0) (f7 0 0 0 86 214 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-393) 48 192 137 (-295) 0) (f7 0 39 54 (-234) 281 144 0) (f7 0 183 (-234) (-522) 198 158 426) (f7 0 39 86 (-58) 54 144 (-1008)) (f7 0 (-98) 46 86 134 0 0) (f7 0 0 0 (-700) (-1188) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-134) (-86) (-46) 98 0) (f7 0 (-144) (-54) 58 (-704) (-39) (-230)) (f7 0 (-282) (-1184) (-1664) (-1184) (-183) (-80)) (f7 0 (-144) (-704) (-1184) (-704) (-39) (-231)) (f7 0 0 (-137) (-288) (-48) 96 0) (f7 0 0 0 (-48) (-411) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-169) 80 227 176 0 0) (f7 0 80 (-106) (-458) 352 176 352) (f7 0 61 (-458) (-810) 528 352 528) (f7 0 71 254 528 (-106) 176 (-656)) (f7 0 (-98) 78 54 176 0 0) (f7 0 0 0 (-412) (-836) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-176) (-486) (-238) 98 0) (f7 0 (-176) (-1088) (-1632) (-1088) (-231) 105) (f7 0 (-352) (-1632) (-2176) (-1632) (-61) (-16)) (f7 0 (-176) (-352) (-1632) (-1088) (-80) 96) (f7 0 0 (-176) (-544) (-240) 96 0) (f7 0 0 0 (-51) (-283) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 (-85) 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-33) (-33) 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-33) 0 (-89) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-434) (-400) (-400) (-400) (-400) (-400) (-400)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 260 194 128 66 0 (-6) (-72)
private def a5 : Fin 7 → ℤ := f7 266 200 134 72 6 0 (-66)
private def a6 : Fin 7 → ℤ := f7 216 168 120 72 48 0 (-80)
private def a7 : Fin 7 → ℤ := f7 128 144 64 16 (-32) (-80) (-104)
private def b4 : Fin 7 → ℤ := f7 2 0 (-2) 0 (-2) 24 22
private def b5 : Fin 7 → ℤ := f7 (-20) (-22) (-24) (-22) (-24) 2 0
private def b6 : Fin 7 → ℤ := f7 (-104) (-120) (-104) (-88) (-72) (-88) (-104)
private def b7 : Fin 7 → ℤ := f7 (-80) 0 (-16) (-32) (-16) 0 16
private def a8 : Fin 7 → ℤ := f7 (-16) 0 16 0 15 31 47
private def a9 : Fin 7 → ℤ := f7 (-47) (-31) (-15) (-31) (-16) 0 16
private def a10 : Fin 7 → ℤ := f7 0 16 31 (-11) 31 47 61
private def b8 : Fin 7 → ℤ := f7 (-152) (-128) (-104) 0 24 49 152
private def b9 : Fin 7 → ℤ := f7 (-49) (-24) 0 104 128 152 256
private def b10 : Fin 7 → ℤ := f7 (-64) 16 40 88 168 193 241
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 (-302) 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 428 193 43 0 42 191 424
private def a12 : Fin 7 → ℤ := f7 (-1327) (-1322) (-1330) (-1324) (-1330) (-1325) (-1927)
private def a13 : Fin 7 → ℤ := f7 3 8 1 6 0 5 (-1)
private def a14 : Fin 7 → ℤ := f7 (-29) 3 (-4) 1 (-5) 0 (-19)
private def b15 : Fin 7 → ℤ := f7 1486 910 384 0 (-288) (-487) (-583)
private def b16 : Fin 7 → ℤ := f7 (-7) 41 43 91 132 180 181
private def b17 : Fin 7 → ℤ := f7 (-187) (-139) (-137) (-89) (-48) 0 2
private def b18 : Fin 7 → ℤ := f7 (-139) (-91) (-89) (-41) 0 48 (-610)
private def a15 : Fin 7 → ℤ := f7 (-42) (-28) (-14) 0 (-14) (-31) (-45)
private def a16 : Fin 7 → ℤ := f7 (-57) (-42) (-28) (-14) (-28) (-45) (-59)
private def a17 : Fin 7 → ℤ := f7 (-132) 28 0 0 0 28 42
private def b19 : Fin 7 → ℤ := f7 (-1324) (-1356) (-1491) (-1395) (-1402) (-1410) (-1506)
private def b20 : Fin 7 → ℤ := f7 342 246 214 206 199 192 96
private def b21 : Fin 7 → ℤ := f7 32 (-64) (-160) (-192) (-224) (-206) (-214)
private def a18 : Fin 7 → ℤ := f7 0 96 0 (-35) 0 80 61
private def a19 : Fin 7 → ℤ := f7 16 96 0 (-19) (-41) 96 61
private def a20 : Fin 7 → ℤ := f7 (-445) 35 (-61) (-96) 0 19 0
private def b22 : Fin 7 → ℤ := f7 (-1536) (-1440) (-1513) (-1520) (-1513) (-1341) (-2199)
private def b23 : Fin 7 → ℤ := f7 (-781) (-685) (-759) (-765) (-683) (-587) (-651)
private def b24 : Fin 7 → ℤ := f7 (-174) (-92) (-108) (-172) (-76) 6 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a10 (xIdx s) + b10 (yIdx s)
  | 4 => a15 (xIdx s) + b19 (yIdx s)
  | 6 => a12 (xIdx s) + b11 (yIdx s) + b16 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 10 => m4 s
  | 12 => a18 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a11 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 15 => m0 s + m6 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a16 (xIdx s) + b20 (yIdx s)
  | 25 => a19 (xIdx s) + b23 (yIdx s)
  | 26 => m3 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m1 s + m7 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m9 s
  | 34 => a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 37 => m11 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a20 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b24 (yIdx s)
  | 45 => m13 s
  | 48 => a14 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 38 && s.val == 27)) && (!(i.val == 38 && s.val == 36)) && (!(i.val == 38 && s.val == 40)) && (!(i.val == 38 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 1929 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 8 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -19 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 20 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -1353 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 0 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 1806 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -256 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 3 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 74 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (3, a10, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 47 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a11, 0, fun s => 12 * s ^ 2), (6, a12, (-6), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 1 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1321 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a15, 0, fun _ => 0), (24, a16, 0, fun _ => 0), (34, a17, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -14 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 96 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -400 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 3 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -94 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (3, b10, 4, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 281 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b11, (-4), fun _ => 0), (13, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun s => 12 * s ^ 2), (6, b16, 4, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 12 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -679 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b19, (-8), fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -1409 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2198 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 307789 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 153646 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_38_27 : q 38 ≠ 27) (hne_38_36 : q 38 ≠ 36) (hne_38_40 : q 38 ≠ 40) (hne_38_45 : q 38 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 38 && (q i).val == 27)) = true := by
      by_cases hi : i = 38
      · subst hi; have : ((q 38).val == 27) = false := beq_false_of_ne (fun e => hne_38_27 (Fin.ext e)); simp [this]
      · have : (i.val == 38) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 38 && (q i).val == 36)) = true := by
      by_cases hi : i = 38
      · subst hi; have : ((q 38).val == 36) = false := beq_false_of_ne (fun e => hne_38_36 (Fin.ext e)); simp [this]
      · have : (i.val == 38) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 38 && (q i).val == 40)) = true := by
      by_cases hi : i = 38
      · subst hi; have : ((q 38).val == 40) = false := beq_false_of_ne (fun e => hne_38_40 (Fin.ext e)); simp [this]
      · have : (i.val == 38) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 38 && (q i).val == 45)) = true := by
      by_cases hi : i = 38
      · subst hi; have : ((q 38).val == 45) = false := beq_false_of_ne (fun e => hne_38_45 (Fin.ext e)); simp [this]
      · have : (i.val == 38) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 461435 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 1929 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -19 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1353 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m5 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 1806 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -256 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (3 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 74 := by
    convert chainVal_zero_le_dpList xq sx1 74 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) - (4 * Sx q 4 ^ 2) ≤ 47 := by
    convert chainVal_zero_le_dpList xq sx2 47 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_4 : (a11 (xq 13) + a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (12 * Sx q 14 ^ 2 + 1 * Sx q 7 ^ 2) ≤ -1321 := by
    convert chainVal_zero_le_dpList xq sx4 (-1321) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a15 (xq 4) + a16 (xq 24) + a17 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ -14 := by
    convert chainVal_zero_le_dpList xq sx5 (-14) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx6 96 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ -400 := by
    convert chainVal_zero_le_dpList yq sy0 (-400) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (3 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ -94 := by
    convert chainVal_zero_le_dpList yq sy1 (-94) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) - (4 * Sy q 4 ^ 2) ≤ 281 := by
    convert chainVal_zero_le_dpList yq sy2 281 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b11 (yq 6) + b12 (yq 13) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2) ≤ -679 := by
    convert chainVal_zero_le_dpList yq sy4 (-679) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ -1409 := by
    convert chainVal_zero_le_dpList yq sy5 (-1409) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -2198 := by
    convert chainVal_zero_le_dpList yq sy6 (-2198) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 13)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) + (a11 (xq 13) + a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 4) + a16 (xq 24) + a17 (xq 34)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) + (b11 (yq 6) + b12 (yq 13) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a10 (xq 3) + b10 (yq 3)) + (a15 (xq 4) + b19 (yq 4)) + 0 + (a12 (xq 6) + b11 (yq 6) + b16 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a18 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a11 (xq 13) + b12 (yq 13) + b15 (yq 13)) + 0 + (m0 (q 15) + m6 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a16 (xq 24) + b20 (yq 24)) + (a19 (xq 25) + b23 (yq 25)) + (m3 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m7 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m9 (q 33)) + (a13 (xq 34) + a17 (xq 34) + b13 (yq 34) + b17 (yq 34) + b21 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a20 (xq 38) + b3 (yq 38) + b7 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a14 (xq 48) + b14 (yq 48) + b18 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 14 ^ 2 + 1 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 3 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 4 * Sy q 4 ^ 2 + 12 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 432 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 4128 4896 0 6464 5472 19360 0) (f7 17424 0 0 0 33488 0 0) (f7 22560 0 5152 33904 5152 34320 30576) (f7 21280 5760 57888 6528 16120 0 25120) (f7 4128 40976 4128 12588 17424 6860 0) (f7 58464 4128 7500 0 39312 4128 59040) (f7 4128 32656 35568 8492 4128 64800 5772)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6452 1424 16 1328 6304 0) (f7 0 1508 (-2560) (-3344) (-2560) 1360 10272) (f7 0 32 (-3344) (-4128) (-3344) 0 8260) (f7 10196 1508 (-2560) (-3344) (-2560) 1360 10292) (f7 0 6816 1540 180 1444 6388 0) (f7 0 0 0 8672 10576 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1984 1536 1216 (-2596) (-580) 0) (f7 0 1536 1088 (-6756) 576 (-2244) 156) (f7 0 1216 768 448 (-6692) (-3044) 8) (f7 1600 1024 576 (-6224) (-5296) (-2224) 156) (f7 0 960 0 (-2692) 0 (-708) 0) (f7 0 0 0 256 64 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 2180 1732 1412 1056 736 0) (f7 0 1732 (-5376) 964 772 (-2048) 352) (f7 0 1412 964 (-7744) 452 (-2848) 204) (f7 1796 1220 (-4844) 452 (-4588) (-1772) 352) (f7 0 (-428) (-1888) (-2816) 196 0 0) (f7 0 0 0 132 260 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 132 0 (-580) 0 132 0) (f7 0 0 (-132) (-2296) (-1284) 0 132) (f7 0 (-420) (-176) (-220) (-2324) (-464) 176) (f7 60 (-72) (-132) (-176) (-132) 0 132) (f7 0 (-116) (-160) (-116) 0 236 0) (f7 0 0 0 (-72) (-28) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 132 0 (-44) 0 132 0) (f7 0 0 (-1324) (-176) (-1284) 0 132) (f7 0 (-44) (-176) (-3336) (-176) (-44) 176) (f7 60 (-72) (-132) (-2300) (-132) 0 132) (f7 0 (-116) (-160) (-116) (-24) 236 0) (f7 0 0 0 (-72) (-28) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 9664 9856 10176 10624 11200 0) (f7 0 9216 9408 9728 10176 10752 11456) (f7 0 8896 9088 9408 9856 10432 11136) (f7 8640 8704 8896 9216 9664 10240 10944) (f7 0 8640 8832 9152 9600 10176 0) (f7 0 0 0 9216 9664 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 8716 8236 8076 8236 8716 0) (f7 0 7596 7116 6956 7116 7596 8396) (f7 0 6796 6316 6156 6316 6796 7596) (f7 7116 6316 5836 5676 5836 6316 7116) (f7 0 6156 5676 5516 5676 6156 0) (f7 0 0 0 5676 5836 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3840 2784 1920 1248 768 0) (f7 0 3552 2496 1632 960 480 192) (f7 0 3456 2400 1536 864 384 96) (f7 4800 3552 2496 1632 960 480 192) (f7 0 3840 2784 1920 1248 768 0) (f7 0 0 0 2400 1728 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1816) 1536 (-3828) 512 384 0) (f7 0 (-3416) (-6020) 512 128 0 128) (f7 0 (-3908) 512 (-8196) 0 (-128) 0) (f7 1152 (-2884) (-5488) 0 128 0 128) (f7 0 (-1200) 0 (-128) 0 384 0) (f7 0 0 0 0 128 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1792 1152 (-4276) 384 256 0) (f7 0 (-3544) 512 128 (-5892) (-128) 0) (f7 0 (-4036) (-7332) (-256) (-7076) (-256) (-128)) (f7 (-580) (-3012) 0 (-6928) (-512) (-384) 0) (f7 0 256 (-128) (-256) (-384) (-256) 0) (f7 0 0 0 (-128) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-192) (-96) 16 0 (-1088) 0) (f7 0 (-180) 0 (-512) 0 (-32) (-2464)) (f7 0 0 (-512) 512 (-512) 32 (-1748)) (f7 76 (-180) 0 (-512) 0 (-32) (-2484)) (f7 0 (-1600) (-212) 44 (-116) (-1172) 0) (f7 0 0 0 300 140 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 288 116 (-44) 212 276 0) (f7 0 32 0 (-256) 0 180 (-76)) (f7 0 (-172) (-256) 0 (-256) 0 0) (f7 288 32 0 (-256) (-940) 180 0) (f7 0 256 0 (-16) 96 192 0) (f7 0 0 0 240 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-724) 224 512 320 (-576) 0) (f7 0 140 128 0 128 288 256) (f7 0 352 (-448) 704 (-448) 288 544) (f7 (-1748) 140 396 416 128 288 576) (f7 0 (-148) 108 396 204 0 0) (f7 0 0 0 (-1584) (-2128) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-204) (-396) (-108) 148 0) (f7 0 (-288) (-128) (-2412) (-1452) (-140) (-332)) (f7 0 (-556) (-2412) (-3372) (-2412) (-352) (-64)) (f7 (-256) (-288) (-128) (-2412) (-1452) (-140) (-352)) (f7 0 (-364) (-320) (-512) (-224) 64 0) (f7 0 0 0 (-224) (-636) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-96) 256 176 352 0 0) (f7 0 256 608 1056 704 320 (-32)) (f7 0 256 940 1996 1024 672 320) (f7 (-1076) 172 524 940 (-224) 320 (-1172)) (f7 0 (-672) 140 588 236 (-244) 0) (f7 0 0 0 (-1040) 588 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 32 (-236) (-1020) (-236) 180 0) (f7 0 (-320) (-2188) (-3276) (-2188) (-492) (-44)) (f7 0 (-1036) (-3276) (-4364) (-3276) (-588) 96) (f7 32 (-352) (-2188) (-3276) (-2188) (-492) (-64)) (f7 0 0 (-352) (-1184) (-576) 96 0) (f7 0 0 0 176 (-348) 0 0)
private def a0 : Fin 7 → ℤ := f7 5136 5224 5136 5224 5224 5224 5224
private def a1 : Fin 7 → ℤ := f7 (-88) 0 (-88) 0 (-4) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 (-424) 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-2388) 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 (-12) 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 (-164) 0 0
private def a4 : Fin 7 → ℤ := f7 352 164 0 (-40) (-84) (-24) (-120)
private def a5 : Fin 7 → ℤ := f7 7940 7752 7500 7548 7504 7564 7468
private def a6 : Fin 7 → ℤ := f7 280 184 88 32 0 (-96) (-192)
private def a7 : Fin 7 → ℤ := f7 96 128 32 (-64) (-160) (-216) (-248)
private def b4 : Fin 7 → ℤ := f7 7732 7544 7524 7504 7484 7608 7588
private def b5 : Fin 7 → ℤ := f7 144 (-44) (-64) (-84) (-104) 20 0
private def b6 : Fin 7 → ℤ := f7 (-72) (-104) (-72) (-104) (-72) (-72) (-144)
private def b7 : Fin 7 → ℤ := f7 104 32 0 0 (-32) 0 32
private def a8 : Fin 7 → ℤ := f7 (-32) 0 32 0 12 44 76
private def a9 : Fin 7 → ℤ := f7 (-76) (-44) (-12) (-44) (-32) 0 32
private def a10 : Fin 7 → ℤ := f7 (-32) 0 12 (-20) 12 (-84) (-1136)
private def b8 : Fin 7 → ℤ := f7 11844 11940 12100 11876 12356 12452 12612
private def b9 : Fin 7 → ℤ := f7 (-768) (-672) (-512) (-416) (-256) (-160) 0
private def b10 : Fin 7 → ℤ := f7 (-1152) (-224) (-128) (-32) 128 (-76) (-736)
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 (-9558) (-9558) (-9558) (-9558) (-9558) (-10306) (-9558)
private def a13 : Fin 7 → ℤ := f7 9558 9558 9558 9558 9558 9558 9558
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 5794 5794 5794 5794 5794 5794 4708
private def b12 : Fin 7 → ℤ := f7 (-1086) (-1086) (-4542) (-1086) (-1086) (-1086) (-1086)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-676)
private def a15 : Fin 7 → ℤ := f7 (-760) (-760) 20 0 0 (-96) (-96)
private def a16 : Fin 7 → ℤ := f7 (-548) 232 136 136 116 116 20
private def a17 : Fin 7 → ℤ := f7 (-1028) (-76) (-76) (-96) (-96) (-192) (-288)
private def a18 : Fin 7 → ℤ := f7 (-384) 96 (-20) 0 (-20) (-20) (-308)
private def b15 : Fin 7 → ℤ := f7 21124 18136 21292 21282 19716 21356 21440
private def b16 : Fin 7 → ℤ := f7 (-222) (-138) (-148) (-158) (-74) 10 0
private def b17 : Fin 7 → ℤ := f7 (-138) (-148) (-158) (-74) 10 0 (-10)
private def b18 : Fin 7 → ℤ := f7 (-400) 20 (-12) 0 84 168 (-252)
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-576) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 (-64) (-96) (-48) 0 (-32) (-256)
private def b20 : Fin 7 → ℤ := f7 496 544 320 288 256 224 (-1236)
private def b21 : Fin 7 → ℤ := f7 (-1056) (-1120) (-1152) (-1104) (-1056) (-1088) (-2548)
private def b22 : Fin 7 → ℤ := f7 800 608 544 512 464 528 576
private def a23 : Fin 7 → ℤ := f7 5364 5472 5280 5252 5280 5388 5200
private def a24 : Fin 7 → ℤ := f7 164 272 80 52 80 188 0
private def a25 : Fin 7 → ℤ := f7 (-1012) (-52) (-84) (-272) (-164) (-136) (-164)
private def b23 : Fin 7 → ℤ := f7 (-8) 156 0 (-48) 0 188 (-1272)
private def b24 : Fin 7 → ℤ := f7 (-8940) (-8892) (-9048) (-9096) (-8932) (-8744) (-8696)
private def b25 : Fin 7 → ℤ := f7 8744 8588 8172 8588 8752 8940 8892
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a10 (xIdx s) + b10 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 6 => a11 (xIdx s) + a16 (xIdx s) + b11 (yIdx s) + b16 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => m5 s
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m6 s + a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 15 => m0 s + m7 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m1 s + m8 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m10 s
  | 34 => a13 (xIdx s) + a17 (xIdx s) + a22 (xIdx s) + b13 (yIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 37 => m12 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b25 (yIdx s)
  | 45 => m14 s
  | 48 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 288 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 11 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 16 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 8576 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 5516 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 24 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -128 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5224 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 13 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 7332 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (3, a10, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 44 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a11, (-6), fun _ => 0), (13, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a15, 0, fun _ => 0), (6, a16, (-6), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 20 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a19, (-2), fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 5388 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 13 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7452 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (3, b10, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 12100 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b11, (-4), fun _ => 0), (13, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4708 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun _ => 0), (6, b16, 4, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 21 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 21312 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b19, (-2), fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -32 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 769812 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 68184 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 21) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 837996 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 288 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 16 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 8576 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m5 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 5516 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m6 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -128 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 5224 := by
    convert chainVal_zero_le_dpList xq sx0 5224 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (13 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 7332 := by
    convert chainVal_zero_le_dpList xq sx1 7332 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) - (8 * Sx q 4 ^ 2) ≤ 44 := by
    convert chainVal_zero_le_dpList xq sx2 44 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a11 (xq 6) + a12 (xq 13) + a13 (xq 34) + a14 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a15 (xq 13) + a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx4 20 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 5388 := by
    convert chainVal_zero_le_dpList xq sx6 5388 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (13 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 7452 := by
    convert chainVal_zero_le_dpList yq sy1 7452 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) - (8 * Sy q 4 ^ 2) ≤ 12100 := by
    convert chainVal_zero_le_dpList yq sy2 12100 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b11 (yq 6) + b12 (yq 13) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 4708 := by
    convert chainVal_zero_le_dpList yq sy3 4708 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (21 * Sy q 7 ^ 2) ≤ 21312 := by
    convert chainVal_zero_le_dpList yq sy4 21312 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -32 := by
    convert chainVal_zero_le_dpList yq sy5 (-32) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 10)) + (m6 (q 13)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) + (a11 (xq 6) + a12 (xq 13) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 13) + a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) + (b11 (yq 6) + b12 (yq 13) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a10 (xq 3) + b10 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + 0 + (a11 (xq 6) + a16 (xq 6) + b11 (yq 6) + b16 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (m5 (q 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m6 (q 13) + a12 (xq 13) + a15 (xq 13) + b12 (yq 13) + b15 (yq 13)) + 0 + (m0 (q 15) + m7 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m10 (q 33)) + (a13 (xq 34) + a17 (xq 34) + a22 (xq 34) + b13 (yq 34) + b17 (yq 34) + b22 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a25 (xq 38) + b3 (yq 38) + b7 (yq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a14 (xq 48) + a18 (xq 48) + b14 (yq 48) + b18 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 13 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 13 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 8 * Sy q 4 ^ 2 + 21 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 800 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L8


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase H1. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 7 = (3, 0) → g 9 = (4, 0) → g 38 = (6, 3) → g 34 = (5, 5) → g 13 = (2, 6) → g 33 = (1, 4) → g 13 ≠ (4, 6) → g 15 ≠ (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)
/-- Subcase H2. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 7 = (3, 0) → g 9 = (4, 0) → g 38 = (6, 3) → g 34 = (5, 5) → g 13 = (2, 6) → g 33 = (1, 4) → g 15 = (4, 6) → g 13 ≠ (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 he_7_21
  by_cases hg_9_28 : g 9 = (4, 0)
  · by_cases hg_38_45 : g 38 = (6, 3)
    · by_cases hg_34_40 : g 34 = (5, 5)
      · by_cases hg_13_34 : g 13 = (4, 6)
        · let q := toPerm g hinj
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
          have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
          have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
          have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
          have hq_38_45 : q 38 = 45 := Fin.ext (by simp [hq, hg_38_45])
          have hq_34_40 : q 34 = 40 := Fin.ext (by simp [hq, hg_34_40])
          have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, hg_13_34])
          exact L0.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_13_34 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_40 hq35 hq_38_45 hq39 hq41 hq43 hq44 hq47
        · by_cases hg_13_20 : g 13 = (2, 6)
          · by_cases hg_33_11 : g 33 = (1, 4)
            · by_cases hg_15_34 : g 15 = (4, 6)
              · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 he_7_21 hg_9_28 hg_38_45 hg_34_40 hg_13_20 hg_33_11 hg_15_34 hg_13_34
              · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 he_7_21 hg_9_28 hg_38_45 hg_34_40 hg_13_20 hg_33_11 hg_13_34 hg_15_34
            · let q := toPerm g hinj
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
              have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
              have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
              have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
              have hq_38_45 : q 38 = 45 := Fin.ext (by simp [hq, hg_38_45])
              have hq_34_40 : q 34 = 40 := Fin.ext (by simp [hq, hg_34_40])
              have hq_13_20 : q 13 = 20 := Fin.ext (by simp [hq, hg_13_20])
              have hne_13_34 : q 13 ≠ 34 := fun e => hg_13_34 (by
                have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
                have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
              have hne_33_11 : q 33 ≠ 11 := fun e => hg_33_11 (by
                have hv : 7 * (g 33).1.val + (g 33).2.val = 11 := congrArg Fin.val e
                have hlt := (g 33).2.isLt; ext <;> (try simp) <;> omega)
              exact L1.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_40 hq35 hq_38_45 hq39 hq41 hq43 hq44 hq47 hne_33_11
          · let q := toPerm g hinj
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
            have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
            have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
            have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
            have hq_38_45 : q 38 = 45 := Fin.ext (by simp [hq, hg_38_45])
            have hq_34_40 : q 34 = 40 := Fin.ext (by simp [hq, hg_34_40])
            have hne_13_34 : q 13 ≠ 34 := fun e => hg_13_34 (by
              have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
              have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
            have hne_13_20 : q 13 ≠ 20 := fun e => hg_13_20 (by
              have hv : 7 * (g 13).1.val + (g 13).2.val = 20 := congrArg Fin.val e
              have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
            exact L2.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_40 hq35 hq_38_45 hq39 hq41 hq43 hq44 hq47 hne_13_20 hne_13_34
      · let q := toPerm g hinj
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
        have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
        have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
        have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
        have hq_38_45 : q 38 = 45 := Fin.ext (by simp [hq, hg_38_45])
        have hne_34_40 : q 34 ≠ 40 := fun e => hg_34_40 (by
          have hv : 7 * (g 34).1.val + (g 34).2.val = 40 := congrArg Fin.val e
          have hlt := (g 34).2.isLt; ext <;> (try simp) <;> omega)
        exact L3.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq_38_45 hq39 hq41 hq43 hq44 hq47 hne_34_40
    ·
      by_cases hg_38_40 : g 38 = (5, 5)
      · let q := toPerm g hinj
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
        have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
        have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
        have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
        have hq_38_40 : q 38 = 40 := Fin.ext (by simp [hq, hg_38_40])
        have hne_38_45 : q 38 ≠ 45 := fun e => hg_38_45 (by
          have hv : 7 * (g 38).1.val + (g 38).2.val = 45 := congrArg Fin.val e
          have hlt := (g 38).2.isLt; ext <;> (try simp) <;> omega)
        exact L4.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq_38_40 hq39 hq41 hq43 hq44 hq47
      · let q := toPerm g hinj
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
        have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
        have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
        have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
        have hne_38_45 : q 38 ≠ 45 := fun e => hg_38_45 (by
          have hv : 7 * (g 38).1.val + (g 38).2.val = 45 := congrArg Fin.val e
          have hlt := (g 38).2.isLt; ext <;> (try simp) <;> omega)
        have hne_38_40 : q 38 ≠ 40 := fun e => hg_38_40 (by
          have hv : 7 * (g 38).1.val + (g 38).2.val = 40 := congrArg Fin.val e
          have hlt := (g 38).2.isLt; ext <;> (try simp) <;> omega)
        by_cases heq_38_36 : q 38 = 36
        · exact L5.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 heq_38_36 hq39 hq41 hq43 hq44 hq47
        ·
          by_cases heq_38_27 : q 38 = 27
          · exact L6.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 heq_38_27 hq39 hq41 hq43 hq44 hq47
          · exact L7.bound q hq_5_4 hq_7_21 hq_9_28 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_38_27 heq_38_36 hne_38_40 hne_38_45
  · let q := toPerm g hinj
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
    have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
    have hq_7_21 : q 7 = 21 := Fin.ext (by simp [hq, he_7_21])
    have hne_9_28 : q 9 ≠ 28 := fun e => hg_9_28 (by
      have hv : 7 * (g 9).1.val + (g 9).2.val = 28 := congrArg Fin.val e
      have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
    exact L8.bound q hq_5_4 hq_7_21 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
