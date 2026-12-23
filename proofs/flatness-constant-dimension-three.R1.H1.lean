import OMAReductions.R_flatness_constant_dimension_three_R1
import Mathlib

/-!
Proof of `OMA.R_flatness_constant_dimension_three_R1.H1`:
a hollow axis-aligned box in `ℝ³` has at least one coordinate interval of length at most `1`,
so its lattice width along that coordinate vector is at most `1 ≤ 2 + √2`.
-/

theorem OMA.solution : OMA.R_flatness_constant_dimension_three_R1.H1 := by
  intro K _ _ hint hhol hbox
  rcases hbox with ⟨a, b, rfl⟩
  let K0 : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}
  let U : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (a i) (b i))
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hU_sub : U ⊆ K0 := by
    intro x hx i
    have hi := hx i (Set.mem_univ i)
    exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hU_int : U ⊆ interior K0 := interior_maximal hU_sub hU_open
  have hex : ∃ i₀ : Fin 3, ∀ z : ℤ, ¬ (a i₀ < (z : ℝ) ∧ (z : ℝ) < b i₀) := by
    by_contra h
    push Not at h
    choose z hz using h
    have hzU : (fun i => (z i : ℝ)) ∈ U := fun i _ => hz i
    exact hhol z (hU_int hzU)
  rcases hex with ⟨i₀, hi₀⟩
  let z₀ : ℤ := ⌊a i₀⌋ + 1
  have hz_gt : a i₀ < (z₀ : ℝ) := by
    simp only [z₀, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one (a i₀)
  have hz_le : (z₀ : ℝ) ≤ a i₀ + 1 := by
    simp only [z₀, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (a i₀)]
  have hb_le : b i₀ ≤ (z₀ : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hi₀ z₀ ⟨hz_gt, hlt⟩
  have hba : b i₀ - a i₀ ≤ 1 := by linarith
  let u : Fin 3 → ℤ := fun i => if i = i₀ then 1 else 0
  refine ⟨u, ?_, ?_⟩
  · intro hu
    have h0 := congr_fun hu i₀
    simp [u] at h0
  · have hpair : ∀ x : Fin 3 → ℝ,
        OMA.S_flatness_constant_dimension_three.pair u x = x i₀ := by
      intro x
      simp [OMA.S_flatness_constant_dimension_three.pair, u]
    have hKne : K0.Nonempty := hint.mono interior_subset
    have himg_ne : (OMA.S_flatness_constant_dimension_three.pair u '' K0).Nonempty :=
      hKne.image _
    have hsup : sSup (OMA.S_flatness_constant_dimension_three.pair u '' K0) ≤ b i₀ := by
      apply csSup_le himg_ne
      rintro y ⟨x, hx, rfl⟩
      rw [hpair]
      exact (hx i₀).2
    have hinf : a i₀ ≤ sInf (OMA.S_flatness_constant_dimension_three.pair u '' K0) := by
      apply le_csInf himg_ne
      rintro y ⟨x, hx, rfl⟩
      rw [hpair]
      exact (hx i₀).1
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    change sSup (OMA.S_flatness_constant_dimension_three.pair u '' K0) -
        sInf (OMA.S_flatness_constant_dimension_three.pair u '' K0) ≤ 2 + Real.sqrt 2
    linarith
