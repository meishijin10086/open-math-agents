import OMAReductions.R_mo_430385_R1
import Mathlib

/-!
# Finite classification of `X_0(p)^+` for primes `p ≤ 131` (`mo-430385.R1.H1`)

Verifies by kernel reduction for every prime `p ≤ 131` that:
1. `genusX0Plus p = 0 ↔ p ∈ oggGenus0Primes`,
2. `genusX0Plus p = 1 ↔ p ∈ genus1Primes`,
3. for `5 ≤ p`, `4 * genusX0Plus p + fixedPointsWp p = 2 * genusX0 p + 2`.
-/

namespace OMA.P_mo_430385_R1_H1

open OMA.S_mo_430385

private def primes131 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def checkP (p : Nat) : Bool :=
  (decide (genusX0Plus p = 0) == decide (p ∈ oggGenus0Primes)) &&
  (decide (genusX0Plus p = 1) == decide (p ∈ genus1Primes)) &&
  (decide (p < 5) ||
    decide (4 * genusX0Plus p + fixedPointsWp p = 2 * genusX0 p + 2))

private def isPrimeSimple (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || decide (n % d ≠ 0))

private lemma prime_mem_primes131 {p : Nat} (hp : Nat.Prime p) (hle : p ≤ 131) :
    p ∈ primes131 := by
  have hall : (List.range 132).all (fun n => !isPrimeSimple n || decide (n ∈ primes131)) = true := by
    decide +kernel
  have hmem : p ∈ List.range 132 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp hall p hmem
  have hsimp : isPrimeSimple p = true := by
    simp only [isPrimeSimple, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    have hdlt : d < p := List.mem_range.mp hd
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simpa [hsimp] using hchk

set_option maxHeartbeats 8000000 in
private lemma checkP_all : primes131.all checkP = true := by
  decide +kernel

end OMA.P_mo_430385_R1_H1

theorem OMA.solution : OMA.R_mo_430385_R1.H1 := by
  intro p hp hle
  have hp' : Nat.Prime p := (OMA.R_mo_430385_R1.isPrime_iff p).mp hp
  have hmem : p ∈ OMA.P_mo_430385_R1_H1.primes131 :=
    OMA.P_mo_430385_R1_H1.prime_mem_primes131 hp' hle
  have hchk : OMA.P_mo_430385_R1_H1.checkP p = true :=
    List.all_eq_true.mp OMA.P_mo_430385_R1_H1.checkP_all p hmem
  simp only [OMA.P_mo_430385_R1_H1.checkP, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_decide, decide_eq_true_eq] at hchk
  refine ⟨hchk.1.1, hchk.1.2, ?_⟩
  intro h5
  rcases hchk.2 with hlt | heq
  · omega
  · exact heq
