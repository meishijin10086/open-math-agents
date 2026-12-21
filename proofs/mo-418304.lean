import OMAStatements.S_mo_418304
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal NNReal RealInnerProductSpace
namespace OMA.Mo418304
open OMA.S_mo_418304
open ENNReal (ofReal)
open Real (exp sqrt)
abbrev Sp (d : ℕ) := Space d
abbrev ST (d : ℕ) := Space d × ℝ
private noncomputable abbrev piR : ℝ := Real.pi
private noncomputable abbrev toD := InnerProductSpace.toDual
alias rNN := Real.norm_of_nonneg
alias rNA := Real.norm_eq_abs
alias mIoo := measurableSet_Ioo
alias mL := mul_le_mul_of_nonneg_left
alias mR := mul_le_mul_of_nonneg_right
alias mLM := mul_le_mul
alias nN := norm_nonneg
alias aN := abs_nonneg
alias aeA := ae_of_all
alias aeM := ae_restrict_mem
alias iCA := integral_congr_ae
alias iOC := integrableOn_const
alias cC := continuous_const
alias cId := continuous_id
alias cSnd := continuous_snd
alias cFst := continuous_fst
alias mSnd := measurable_snd
alias mFst := measurable_fst
alias mC := measurable_const
alias iM := indicator_of_mem
alias iNM := indicator_of_notMem
alias eR1 := ENNReal.rpow_one
alias z1 := zero_lt_one
alias nM := norm_mul
alias nS := norm_smul
alias oRM := ENNReal.ofReal_mul
alias oRL := ENNReal.ofReal_le_ofReal
alias oRT := ENNReal.ofReal_lt_top
alias mNN := mul_nonneg
alias iMn := integral_mono
alias iMnN := integral_mono_of_nonneg
alias iMnA := integral_mono_ae
alias iCM := integral_const_mul
alias iMC := integral_mul_const
alias nI := norm_integral_le_integral_norm
alias eRM := ENNReal.mul_rpow_of_nonneg
alias oRN := ofReal_norm
alias iIS := integral_integral_swap
alias lIS := lintegral_lintegral_swap
alias lCA := lintegral_congr_ae
alias lMC := lintegral_mul_const
alias lCM := lintegral_const_mul
alias aNN := add_nonneg
alias sNN := sq_nonneg
alias iSC := setIntegral_congr_fun
alias iSL := setIntegral_le_integral
alias iSN := setIntegral_nonneg
alias iSCt := setIntegral_const
alias iA := integral_add
alias iS := integral_sub
alias lM := lintegral_mono
alias lMA := lintegral_mono_ae
alias lC := lintegral_congr
alias eRM2 := ENNReal.rpow_mul
alias eRA := ENNReal.rpow_add
alias oR0 := ENNReal.ofReal_zero
alias oR1 := ENNReal.ofReal_one
alias oRA := ENNReal.ofReal_add
alias tRN := ENNReal.toReal_nonneg
alias tRoR := ENNReal.toReal_ofReal
alias rRM := Real.mul_rpow
alias rRA := Real.rpow_add
alias rRMa := Real.rpow_mul
alias rRN := Real.rpow_nonneg
alias rRP := Real.rpow_pos_of_pos
alias mP := Measure.prod_prod
alias mPR := Measure.prod_restrict
alias mVP := Measure.volume_eq_prod
alias mRA := Measure.restrict_apply_univ
alias aSC := abs_sub_comm
alias aAL := abs_add_le
alias aON := abs_of_nonneg
alias lAL := lintegral_add_left
alias lP := lintegral_prod
alias lPS := lintegral_prod_symm
alias iP := integral_prod
alias oRI := ofReal_integral_eq_lintegral_ofReal
alias eRL := ENNReal.rpow_le_rpow
alias eMT := ENNReal.mul_lt_top
alias eAT := ENNReal.add_lt_top
alias iPM := integral_prod_mul
alias qFst := Measure.quasiMeasurePreserving_fst
alias dC := Differentiable.continuous
noncomputable def hk (d : ℕ) (t : ℝ) (x : Sp d) : ℝ :=
  if 0 < t then (4 * piR * t) ^ (-(d : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) else 0
lemma hk_nn (d : ℕ) (t : ℝ) (x : Sp d) : 0 ≤ hk d t x := by
  unfold hk
  split_ifs
  · positivity
  · exact le_rfl
lemma hk_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Sp d) :
    hk d t x = (4 * piR * t) ^ (-(d : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
  if_pos ht
lemma hk_np {d : ℕ} {t : ℝ} (ht : t ≤ 0) (x : Sp d) :
    hk d t x = 0 :=
  if_neg (not_lt.mpr ht)
lemma heatKernel_le_peak {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Sp d) :
    hk d t x ≤ (4 * piR * t) ^ (-(d : ℝ) / 2) := by
  rw [hk_pos ht]
  have hexp : exp (-‖x‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sNN _)) (by positivity)
  have hc : 0 ≤ (4 * piR * t) ^ (-(d : ℝ) / 2) := by positivity
  nlinarith
lemma m_hk (d : ℕ) :
    Measurable (fun z : ST d => hk d z.2 z.1) := by
  have h1 : Measurable (fun z : ST d =>
      (4 * piR * z.2) ^ (-(d : ℝ) / 2) * exp (-‖z.1‖ ^ 2 / (4 * z.2))) := by
    refine ((mC.mul mSnd).pow_const _).mul ?_
    exact Real.measurable_exp.comp
      (((continuous_norm.comp cFst).measurable.pow_const 2).neg.div (mC.mul mSnd))
  have hset : MeasurableSet {z : ST d | 0 < z.2} :=
    (isOpen_lt cC cSnd).measurableSet
  exact h1.ite hset mC
lemma c_hk (d : ℕ) (t : ℝ) : Continuous (hk d t) := by
  unfold hk
  split_ifs
  · exact cC.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _))
  · exact cC
lemma integral_exp_neg_mul_norm_sq {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Sp d => exp (-b * ‖x‖ ^ 2)) volume ∧
    ∫ x : Sp d, exp (-b * ‖x‖ ^ 2) = (piR / b) ^ ((d : ℝ) / 2) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hprod_eq : ∀ x : Sp d,
      exp (-b * ‖x‖ ^ 2) = ∏ i : Fin d, exp (-b * (e x i) ^ 2) := by
    intro x; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun i _ => ?_; simp only [rNA, sq_abs, e]; rfl
  have h1d_int : Integrable (fun r : ℝ => exp (-b * r ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hpi_int : Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, exp (-b * (y i) ^ 2)) volume := by
    change Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, exp (-b * (y i) ^ 2))
      (Measure.pi fun _ : Fin d => volume)
    exact Integrable.fintype_prod fun _ : Fin d => h1d_int
  have hint : Integrable (fun x : Sp d => exp (-b * ‖x‖ ^ 2)) volume := by
    have heq : (fun x : Sp d => exp (-b * ‖x‖ ^ 2)) =
        (fun y : Fin d → ℝ => ∏ i : Fin d, exp (-b * (y i) ^ 2)) ∘ e := by
      ext x; exact hprod_eq x
    rw [heq]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hpi_int
  refine ⟨hint, ?_⟩
  have hcomp : ∫ x : Sp d, exp (-b * ‖x‖ ^ 2) =
      ∫ y : Fin d → ℝ, ∏ i : Fin d, exp (-b * (y i) ^ 2) := by
    have heq : (fun x : Sp d => exp (-b * ‖x‖ ^ 2)) =
        fun x : Sp d => (fun y : Fin d → ℝ => ∏ i : Fin d, exp (-b * (y i) ^ 2)) (e x) := by
      ext x; exact hprod_eq x
    rw [heq]; exact hmp.integral_comp e.measurableEmbedding (fun y : Fin d → ℝ => ∏ i : Fin d, exp (-b * (y i) ^ 2))
  rw [hcomp]
  have hpi_eval : (∫ y : Fin d → ℝ, ∏ i : Fin d, exp (-b * (y i) ^ 2)) =
      ∏ _i : Fin d, ∫ r : ℝ, exp (-b * r ^ 2) :=
    integral_fintype_prod_eq_prod (fun (_ : Fin d) (r : ℝ) => exp (-b * r ^ 2))
  rw [hpi_eval]; simp only [integral_gaussian b, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← rRMa (div_nonneg Real.pi_pos.le hb.le)]; congr 1; ring
lemma i_hk {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (hk d t) volume ∧ ∫ x : Sp d, hk d t x = 1 := by
  have hb : 0 < (4 * t)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨hint, hval⟩ := integral_exp_neg_mul_norm_sq (d := d) hb
  have heq : hk d t =
      fun x => (4 * piR * t) ^ (-(d : ℝ) / 2) * exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
    ext x; rw [hk_pos ht]; congr 2; ring
  rw [heq]; refine ⟨hint.const_mul _, ?_⟩
  rw [iCM, hval, div_inv_eq_mul,
    show piR * (4 * t) = 4 * piR * t by ring,
    ← rRA (by positivity : 0 < 4 * piR * t)]
  have hexp : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]
lemma integral_heatKernel_rpow {d : ℕ} {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    Integrable (fun x : Sp d => hk d t x ^ m) volume ∧
    ∫ x : Sp d, hk d t x ^ m =
      m ^ (-(d : ℝ) / 2) * (4 * piR * t) ^ (-(d : ℝ) / 2 * (m - 1)) := by
  have hb : 0 < m / (4 * t) := div_pos hm (by positivity)
  obtain ⟨hint, hval⟩ := integral_exp_neg_mul_norm_sq (d := d) hb
  have heq : (fun x : Sp d => hk d t x ^ m) =
      fun x => (4 * piR * t) ^ (-(d : ℝ) / 2 * m) * exp (-(m / (4 * t)) * ‖x‖ ^ 2) := by
    ext x
    rw [hk_pos ht,
      rRM (by positivity) (Real.exp_pos _).le,
      ← rRMa (by positivity), ← Real.exp_mul]
    congr 2; ring
  rw [heq]; refine ⟨hint.const_mul _, ?_⟩; rw [iCM, hval]
  have hpi_eq : piR / (m / (4 * t)) = (4 * piR * t) * m⁻¹ := by field_simp [hm.ne', ht.ne']
  rw [hpi_eq, rRM (by positivity) (inv_nonneg.mpr hm.le),
    Real.inv_rpow hm.le, ← Real.rpow_neg hm.le]
  calc (4 * piR * t) ^ (-(d : ℝ) / 2 * m) * ((4 * piR * t) ^ ((d : ℝ) / 2) * m ^ (-((d : ℝ) / 2)))
      = m ^ (-((d : ℝ) / 2)) * ((4 * piR * t) ^ (-(d : ℝ) / 2 * m) * (4 * piR * t) ^ ((d : ℝ) / 2)) := by ring
    _ = m ^ (-(d : ℝ) / 2) * (4 * piR * t) ^ (-(d : ℝ) / 2 * (m - 1)) := by
        rw [← rRA (by positivity : 0 < 4 * piR * t)]
        congr 2 <;> ring
lemma lintegral_heatKernel_rpow_Ioo {d : ℕ} (hd : 1 ≤ d) {T m : ℝ}
    (hT : 0 < T) (hm0 : 0 < m) (hm_lt : m < ((d : ℝ) + 2) / (d : ℝ)) :
    ∫⁻ z : ST d,
      (if 0 < z.2 ∧ z.2 < T then ofReal (hk d z.2 z.1) ^ m else 0)
      ∂(volume.prod volume) =
    ofReal (m ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)) *
      (T ^ (1 - (d : ℝ) / 2 * (m - 1)) / (1 - (d : ℝ) / 2 * (m - 1)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < 1 - (d : ℝ) / 2 * (m - 1) := by
    have h1 : m * (d : ℝ) < (d : ℝ) + 2 := (lt_div_iff₀ hd_pos).mp hm_lt; linarith
  have hmeas : AEMeasurable (fun z : ST d => if 0 < z.2 ∧ z.2 < T then ofReal (hk d z.2 z.1) ^ m else 0)
      (volume.prod volume) := by
    have h1 := ((m_hk d).ennreal_ofReal.pow_const m)
    have hset : MeasurableSet {z : ST d | 0 < z.2 ∧ z.2 < T} :=
      ((isOpen_lt cC cSnd).inter (isOpen_lt cSnd cC)).measurableSet
    exact (h1.ite hset mC).aemeasurable
  rw [lPS _ hmeas]
  have hinner : ∀ t : ℝ,
      ∫⁻ x : Sp d, (if 0 < t ∧ t < T then ofReal (hk d t x) ^ m else 0) =
      (Ioo 0 T).indicator (fun t => ofReal (m ^ (-(d : ℝ) / 2) *
        (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)) * t ^ (-(d : ℝ) / 2 * (m - 1)))) t := by
    intro t
    by_cases ht : t ∈ Ioo 0 T
    · rw [iM ht]
      simp_rw [if_pos (show 0 < t ∧ t < T from ht)]; obtain ⟨hint, hval⟩ := integral_heatKernel_rpow (d := d) ht.1 hm0
      have hconv : (∫⁻ x : Sp d, ofReal (hk d t x) ^ m) =
          ∫⁻ x : Sp d, ofReal (hk d t x ^ m) := by
        congr 1; ext x; exact ENNReal.ofReal_rpow_of_nonneg (hk_nn d t x) hm0.le
      rw [hconv, ← oRI hint (aeA _ fun x => rRN (hk_nn d t x) _), hval,
        rRM (by positivity) ht.1.le, mul_assoc]
    · rw [iNM ht]
      simp_rw [if_neg (show ¬(0 < t ∧ t < T) from ht)]; exact lintegral_zero
  simp_rw [hinner, lintegral_indicator mIoo]
  have hint_t : IntegrableOn (fun t : ℝ => m ^ (-(d : ℝ) / 2) *
      (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)) * t ^ (-(d : ℝ) / 2 * (m - 1))) (Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(d : ℝ) / 2 * (m - 1))) (Ioo 0 T) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by linarith)).1).mono_set
        Set.Ioo_subset_Ioc_self
    exact h1.const_mul _
  rw [← oRI hint_t (by
    filter_upwards [aeM mIoo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    positivity)]
  congr 1
  rw [iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -(d : ℝ) / 2 * (m - 1)))]
  have hexp_eq : -(d : ℝ) / 2 * (m - 1) + 1 = 1 - (d : ℝ) / 2 * (m - 1) := by ring
  rw [hexp_eq, Real.zero_rpow hα_pos.ne', sub_zero]
lemma lintegral_heatKernel_rpow_Ioi {d : ℕ} (hd : 1 ≤ d) {R m : ℝ}
    (hR : 0 < R) (hm_gt : ((d : ℝ) + 2) / (d : ℝ) < m) :
    ∫⁻ z : ST d,
      (if R < z.2 then ofReal (hk d z.2 z.1) ^ m else 0)
      ∂(volume.prod volume) =
    ofReal (m ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)) *
      (R ^ (1 - (d : ℝ) / 2 * (m - 1)) / ((d : ℝ) / 2 * (m - 1) - 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 < m := lt_trans (div_pos (by linarith) hd_pos) hm_gt
  have hβ_pos : 0 < (d : ℝ) / 2 * (m - 1) - 1 := by
    have h1 : (d : ℝ) + 2 < m * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hm_gt; linarith
  have hmeas : AEMeasurable (fun z : ST d => if R < z.2 then ofReal (hk d z.2 z.1) ^ m else 0)
      (volume.prod volume) := by
    have h1 := ((m_hk d).ennreal_ofReal.pow_const m)
    have hset : MeasurableSet {z : ST d | R < z.2} :=
      (isOpen_lt cC cSnd).measurableSet
    exact (h1.ite hset mC).aemeasurable
  rw [lPS _ hmeas]
  have hinner : ∀ t : ℝ,
      ∫⁻ x : Sp d, (if R < t then ofReal (hk d t x) ^ m else 0) =
      (Ioi R).indicator (fun t => ofReal (m ^ (-(d : ℝ) / 2) *
        (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)) * t ^ (-(d : ℝ) / 2 * (m - 1)))) t := by
    intro t
    by_cases ht : t ∈ Ioi R
    · rw [iM ht]
      simp_rw [if_pos (show R < t from ht)]; have ht0 : 0 < t := lt_trans hR ht; obtain ⟨hint, hval⟩ := integral_heatKernel_rpow (d := d) ht0 hm0
      have hconv : (∫⁻ x : Sp d, ofReal (hk d t x) ^ m) =
          ∫⁻ x : Sp d, ofReal (hk d t x ^ m) := by
        congr 1; ext x; exact ENNReal.ofReal_rpow_of_nonneg (hk_nn d t x) hm0.le
      rw [hconv, ← oRI hint (aeA _ fun x => rRN (hk_nn d t x) _), hval,
        rRM (by positivity) ht0.le, mul_assoc]
    · rw [iNM ht]
      simp_rw [if_neg (show ¬R < t from ht)]; exact lintegral_zero
  simp_rw [hinner, lintegral_indicator measurableSet_Ioi]
  have hint_rpow : IntegrableOn (fun t : ℝ => t ^ (-(d : ℝ) / 2 * (m - 1))) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hint_t := hint_rpow.const_mul
    (m ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (m - 1)))
  rw [← oRI hint_t (by
    filter_upwards [aeM measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (lt_trans hR ht).le
    positivity)]
  congr 1
  rw [iCM, integral_Ioi_rpow_of_lt (by linarith) hR]
  have h1 : -(d : ℝ) / 2 * (m - 1) + 1 = 1 - (d : ℝ) / 2 * (m - 1) := by ring
  rw [h1]
  have h2 : -R ^ (1 - (d : ℝ) / 2 * (m - 1)) / (1 - (d : ℝ) / 2 * (m - 1)) =
      R ^ (1 - (d : ℝ) / 2 * (m - 1)) / ((d : ℝ) / 2 * (m - 1) - 1) := by
    rw [neg_div, ← div_neg]; congr 1; ring
  rw [h2]
noncomputable def ennLp {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = ⊤ then essSup F μ
  else (∫⁻ x, F x ^ p.toReal ∂μ) ^ (1 / p.toReal)
lemma ennLp_top {α : Type*} [MeasurableSpace α] (F : α → ℝ≥0∞) (μ : Measure α) :
    ennLp F ⊤ μ = essSup F μ := if_pos rfl
lemma eLnt {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) {p : ℝ≥0∞} (hp : p ≠ ⊤) (μ : Measure α) :
    ennLp F p μ = (∫⁻ x, F x ^ p.toReal ∂μ) ^ (1 / p.toReal) := if_neg hp
lemma erap (x : ℝ≥0∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x ^ (a + b) = x ^ a * x ^ b := by
  by_cases hx0 : x = 0
  · simp [hx0, ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos hb, ENNReal.zero_rpow_of_pos (add_pos ha hb)]
  by_cases hxt : x = ⊤
  · simp [hxt, ENNReal.top_rpow_of_pos ha, ENNReal.top_rpow_of_pos hb, ENNReal.top_rpow_of_pos (add_pos ha hb)]
  exact eRA a b hx0 hxt
lemma eLpNorm_eq_ennLp {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (μ : Measure α) :
    eLpNorm f p μ = ennLp (fun x => ‖f x‖ₑ) p μ := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top, ennLp_top]; rfl
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le z1 hp1).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top, eLnt _ hp_top]
lemma ennLp_mono_ae {α : Type*} [MeasurableSpace α]
    {F G : α → ℝ≥0∞} {p : ℝ≥0∞} {μ : Measure α} (hFG : F ≤ᵐ[μ] G) :
    ennLp F p μ ≤ ennLp G p μ := by
  unfold ennLp
  split_ifs with hp
  · exact essSup_mono_ae hFG
  · refine eRL (lMA ?_) (by positivity)
    filter_upwards [hFG] with x hx
    exact eRL hx tRN
lemma ennLp_congr_ae {α : Type*} [MeasurableSpace α]
    {F G : α → ℝ≥0∞} {p : ℝ≥0∞} {μ : Measure α} (hFG : F =ᵐ[μ] G) :
    ennLp F p μ = ennLp G p μ :=
  le_antisymm (ennLp_mono_ae hFG.le) (ennLp_mono_ae hFG.symm.le)
lemma ennLp_restrict_mono {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) {s t : Set α} (hst : s ⊆ t) :
    ennLp F p (μ.restrict s) ≤ ennLp F p (μ.restrict t) := by
  have hle : μ.restrict s ≤ μ.restrict t := Measure.restrict_mono hst le_rfl; unfold ennLp
  split_ifs with hp
  · exact essSup_mono_measure (Measure.absolutelyContinuous_of_le hle)
  · exact eRL (lintegral_mono' hle le_rfl) (by positivity)
lemma ennLp_restrict_le_univ {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) (s : Set α) :
    ennLp F p (μ.restrict s) ≤ ennLp F p μ := by
  simpa using ennLp_restrict_mono F p μ (subset_univ s)
lemma eLir {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    ennLp (s.indicator F) p μ = ennLp F p (μ.restrict s) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [ennLp_top, ennLp_top]; refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [(ae_restrict_iff' hs).mp (ae_le_essSup (μ := μ.restrict s) (f := F))] with x hx
      by_cases hxs : x ∈ s
      · rw [iM hxs]; exact hx hxs
      · rw [iNM hxs]; exact bot_le
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_of_ae (ae_le_essSup (μ := μ) (f := s.indicator F)), aeM hs] with x hx hxs
      rwa [iM hxs] at hx
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hp1).ne' hp_top
    rw [eLnt _ hp_top, eLnt _ hp_top]; congr 1
    have hind : (fun x => s.indicator F x ^ p.toReal) = s.indicator (fun x => F x ^ p.toReal) := by
      ext x
      by_cases hxs : x ∈ s
      · simp [iM hxs]
      · simp [iNM hxs, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hind, lintegral_indicator hs]
lemma ennLp_add_le {α : Type*} [MeasurableSpace α]
    {F G : α → ℝ≥0∞} (hF : Measurable F) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (μ : Measure α) :
    ennLp (fun x => F x + G x) p μ ≤ 2 * (ennLp F p μ + ennLp G p μ) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [ennLp_top, ennLp_top, ennLp_top]; refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (μ := μ) (f := F), ae_le_essSup (μ := μ) (f := G)] with x hF' hG'
    calc F x + G x ≤ essSup F μ + essSup G μ := add_le_add hF' hG'
      _ ≤ 2 * (essSup F μ + essSup G μ) := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hp1).ne' hp_top
    have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    rw [eLnt _ hp_top, eLnt _ hp_top, eLnt _ hp_top]
    have hpt : ∀ x, (F x + G x) ^ p.toReal ≤ (2 : ℝ≥0∞) ^ p.toReal * (F x ^ p.toReal + G x ^ p.toReal) := by
      intro x
      have hmax : F x + G x ≤ 2 * max (F x) (G x) := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      calc (F x + G x) ^ p.toReal
          ≤ (2 * max (F x) (G x)) ^ p.toReal := eRL hmax hp_pos.le
        _ = (2 : ℝ≥0∞) ^ p.toReal * (max (F x) (G x)) ^ p.toReal :=
            eRM _ _ hp_pos.le
        _ ≤ (2 : ℝ≥0∞) ^ p.toReal * (F x ^ p.toReal + G x ^ p.toReal) := by
            gcongr
            rcases le_total (F x) (G x) with h | h
            · rw [max_eq_right h]; exact le_add_self
            · rw [max_eq_left h]; exact le_self_add
    have h2ne : (2 : ℝ≥0∞) ^ p.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by simp)
    have hsum : ∫⁻ x, (F x + G x) ^ p.toReal ∂μ ≤
        (2 : ℝ≥0∞) ^ p.toReal * ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ) := by
      calc ∫⁻ x, (F x + G x) ^ p.toReal ∂μ
          ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ p.toReal * (F x ^ p.toReal + G x ^ p.toReal) ∂μ :=
            lM hpt
        _ = (2 : ℝ≥0∞) ^ p.toReal * ∫⁻ x, (F x ^ p.toReal + G x ^ p.toReal) ∂μ :=
            lintegral_const_mul' _ _ h2ne
        _ = (2 : ℝ≥0∞) ^ p.toReal * ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ) := by rw [lAL (hF.pow_const _)]
    have hsub : ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤
        (∫⁻ x, F x ^ p.toReal ∂μ) ^ (1 / p.toReal) + (∫⁻ x, G x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ hp_ge1)
    calc (∫⁻ x, (F x + G x) ^ p.toReal ∂μ) ^ (1 / p.toReal)
        ≤ ((2 : ℝ≥0∞) ^ p.toReal * ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ)) ^ (1 / p.toReal) :=
          eRL hsum (by positivity)
      _ = ((2 : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) *
            ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          eRM _ _ (by positivity)
      _ = 2 * ((∫⁻ x, F x ^ p.toReal ∂μ) + ∫⁻ x, G x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by rw [← eRM2, mul_one_div_cancel hp_pos.ne', eR1]
      _ ≤ 2 * ((∫⁻ x, F x ^ p.toReal ∂μ) ^ (1 / p.toReal) +
            (∫⁻ x, G x ^ p.toReal ∂μ) ^ (1 / p.toReal)) := by gcongr
lemma ennLp_le_ennLp_of_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ univ < ⊤) {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ p₂) :
    ∃ C : ℝ≥0, ∀ F : α → ℝ≥0∞, Measurable F → ennLp F p₁ μ ≤ (C : ℝ≥0∞) * ennLp F p₂ μ := by
  by_cases heq : p₁ = p₂
  · subst heq; exact ⟨1, fun F _ => by simp⟩
  have hlt : p₁ < p₂ := lt_of_le_of_ne hle heq; have hp₁_top : p₁ ≠ ⊤ := hlt.ne_top; have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hp₁).ne' hp₁_top
  by_cases hp₂_top : p₂ = ⊤
  · subst hp₂_top
    refine ⟨((μ univ) ^ (1 / p₁.toReal)).toNNReal, fun F _ => ?_⟩; rw [eLnt _ hp₁_top, ennLp_top]
    have hfin : (μ univ) ^ (1 / p₁.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ.ne
    rw [ENNReal.coe_toNNReal hfin]
    have h1 : ∫⁻ x, F x ^ p₁.toReal ∂μ ≤ ∫⁻ _x, (essSup F μ) ^ p₁.toReal ∂μ := by
      refine lMA ?_
      filter_upwards [ae_le_essSup (μ := μ) (f := F)] with x hx
      exact eRL hx hp₁_pos.le
    rw [lintegral_const] at h1
    calc (∫⁻ x, F x ^ p₁.toReal ∂μ) ^ (1 / p₁.toReal)
        ≤ ((essSup F μ) ^ p₁.toReal * μ univ) ^ (1 / p₁.toReal) :=
          eRL h1 (by positivity)
      _ = ((essSup F μ) ^ p₁.toReal) ^ (1 / p₁.toReal) * (μ univ) ^ (1 / p₁.toReal) :=
          eRM _ _ (by positivity)
      _ = (μ univ) ^ (1 / p₁.toReal) * essSup F μ := by rw [← eRM2, mul_one_div_cancel hp₁_pos.ne', eR1, mul_comm]
  · have hp₂_pos : 0 < p₂.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le z1 (hp₁.trans hle)).ne' hp₂_top
    have hlt_real : p₁.toReal < p₂.toReal := ENNReal.toReal_strict_mono hp₂_top hlt
    set s : ℝ := p₂.toReal / p₁.toReal
    have hs1 : 1 < s := (one_lt_div hp₁_pos).mpr hlt_real
    set s' : ℝ := s / (s - 1)
    have hconj : Real.HolderConjugate s s' := Real.holderConjugate_iff.mpr ⟨hs1, by
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1.ne'; have hs0 : s ≠ 0 := (z1.trans hs1).ne'
      simp only [s']; field_simp [hne, hs0]; ring⟩
    have hexp_pos : 0 < 1 / (s' * p₁.toReal) := div_pos z1 (mul_pos hconj.symm.pos hp₁_pos); refine ⟨((μ univ) ^ (1 / (s' * p₁.toReal))).toNNReal, fun F hF => ?_⟩
    have hfin : (μ univ) ^ (1 / (s' * p₁.toReal)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp_pos.le hμ.ne
    rw [ENNReal.coe_toNNReal hfin, eLnt _ hp₁_top, eLnt _ hp₂_top]
    have hhold : ∫⁻ x, F x ^ p₁.toReal * (1 : ℝ≥0∞) ∂μ ≤
        (∫⁻ x, (F x ^ p₁.toReal) ^ s ∂μ) ^ (1 / s) *
        (∫⁻ _x, (1 : ℝ≥0∞) ^ s' ∂μ) ^ (1 / s') :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hF.pow_const _).aemeasurable aemeasurable_const
    simp only [mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hhold
    have hpow_eq : (fun x => (F x ^ p₁.toReal) ^ s) = fun x => F x ^ p₂.toReal := by
      ext x; rw [← eRM2, mul_div_cancel₀ _ hp₁_pos.ne']
    rw [hpow_eq] at hhold
    calc (∫⁻ x, F x ^ p₁.toReal ∂μ) ^ (1 / p₁.toReal)
        ≤ ((∫⁻ x, F x ^ p₂.toReal ∂μ) ^ (1 / s) * (μ univ) ^ (1 / s')) ^ (1 / p₁.toReal) :=
          eRL hhold (by positivity)
      _ = ((∫⁻ x, F x ^ p₂.toReal ∂μ) ^ (1 / s)) ^ (1 / p₁.toReal) *
            ((μ univ) ^ (1 / s')) ^ (1 / p₁.toReal) :=
          eRM _ _ (by positivity)
      _ = (μ univ) ^ (1 / (s' * p₁.toReal)) *
            (∫⁻ x, F x ^ p₂.toReal ∂μ) ^ (1 / p₂.toReal) := by
          rw [← eRM2, ← eRM2, mul_comm]; congr 2
          · ring
          · simp only [s]; field_simp [hp₁_pos.ne', hp₂_pos.ne']
lemma ycE {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] [SigmaFinite μ]
    {K F : G → ℝ≥0∞} (hK : Measurable K) (hF : Measurable F)
    {p q m : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m)
    (hrel : p⁻¹ + 1 = q⁻¹ + m⁻¹) :
    ennLp (fun z => ∫⁻ w, K (z - w) * F w ∂μ) p μ ≤ ennLp K m μ * ennLp F q μ := by
  have hsub_meas : Measurable (fun p : G × G => K (p.1 - p.2) * F p.2) :=
    (hK.comp (mFst.sub mSnd)).mul (hF.comp mSnd)
  have hK_shift : ∀ z : G, ∫⁻ w, K (z - w) ∂μ = ∫⁻ u, K u ∂μ := fun z =>
    lintegral_sub_left_eq_self K (μ := μ) z
  have hK_pow_shift : ∀ (z : G) (a : ℝ), ∫⁻ w, K (z - w) ^ a ∂μ = ∫⁻ u, K u ^ a ∂μ := fun z a =>
    lintegral_sub_left_eq_self (fun u => K u ^ a) (μ := μ) z
  have hK_pow_shift_r : ∀ (w : G) (a : ℝ), ∫⁻ z, K (z - w) ^ a ∂μ = ∫⁻ u, K u ^ a ∂μ := fun w a =>
    lintegral_sub_right_eq_self (fun u => K u ^ a) (μ := μ) w
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [ENNReal.inv_top, zero_add] at hrel; rw [ennLp_top]; refine essSup_le_of_ae_le _ ?_
    by_cases hq_top : q = ⊤
    · subst hq_top
      rw [ENNReal.inv_top, zero_add] at hrel; have hm1_eq : m = 1 := ENNReal.inv_eq_one.mp hrel.symm
      subst hm1_eq
      rw [eLnt _ ENNReal.one_ne_top, ennLp_top]; simp only [ENNReal.toReal_one, eR1, div_one]; refine aeA _ fun z => ?_; have hKz : Measurable (fun w => K (z - w)) := hK.comp (mC.sub measurable_id)
      calc ∫⁻ w, K (z - w) * F w ∂μ
          ≤ ∫⁻ w, K (z - w) * essSup F μ ∂μ := by
            refine lMA ?_
            filter_upwards [ae_le_essSup (μ := μ) (f := F)] with w hw
            exact mul_le_mul' le_rfl hw
        _ = (∫⁻ w, K (z - w) ∂μ) * essSup F μ := lMC _ hKz
        _ = (∫⁻ u, K u ∂μ) * essSup F μ := by rw [hK_shift]
    · by_cases hm_top : m = ⊤
      · subst hm_top
        rw [ENNReal.inv_top, add_zero] at hrel; have hq1_eq : q = 1 := ENNReal.inv_eq_one.mp hrel.symm
        subst hq1_eq
        rw [ennLp_top, eLnt _ ENNReal.one_ne_top]; simp only [ENNReal.toReal_one, eR1, div_one]; refine aeA _ fun z => ?_
        have hmp : MeasurePreserving (fun w => z - w) μ μ := by
          have hneg : MeasurePreserving (fun w : G => -w) μ μ :=
            ⟨measurable_neg, Measure.map_neg_eq_self μ⟩
          have hcomp := (measurePreserving_add_left μ z).comp hneg
          convert hcomp using 1; ext w; simp [sub_eq_add_neg]
        have hae : ∀ᵐ w ∂μ, K (z - w) ≤ essSup K μ :=
          hmp.quasiMeasurePreserving.ae (ae_le_essSup (μ := μ) (f := K))
        calc ∫⁻ w, K (z - w) * F w ∂μ
            ≤ ∫⁻ w, essSup K μ * F w ∂μ := by
              refine lMA ?_
              filter_upwards [hae] with w hw
              exact mul_le_mul' hw le_rfl
          _ = essSup K μ * ∫⁻ w, F w ∂μ := lCM _ hF
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hq1).ne' hq_top
        have hm_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hm1).ne' hm_top
        have hrel_real : q.toReal⁻¹ + m.toReal⁻¹ = 1 := by
          have := congrArg ENNReal.toReal hrel.symm; rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hq1).ne') (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hm1).ne'), ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this; exact this
        have hconj : Real.HolderConjugate m.toReal q.toReal := by
          rw [Real.holderConjugate_iff_eq_conjExponent (by
            have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
            have hm_ge : 1 ≤ m.toReal := by simpa using ENNReal.toReal_mono hm_top hm1
            have h1 : m.toReal⁻¹ = 1 - q.toReal⁻¹ := by linarith
            have : q.toReal⁻¹ < 1 := by
              have hm0 : 0 < m.toReal⁻¹ := inv_pos.mpr hm_pos; linarith
            have h2 : m.toReal⁻¹ < 1 := by
              have hq0 : 0 < q.toReal⁻¹ := inv_pos.mpr hq_pos; linarith
            exact (inv_lt_one_iff₀.mp h2).resolve_left (not_le.mpr hm_pos))]
          have hm1' : 1 < m.toReal := by
            have h2 : m.toReal⁻¹ < 1 := by
              have hq0 : 0 < q.toReal⁻¹ := inv_pos.mpr hq_pos; linarith
            exact (inv_lt_one_iff₀.mp h2).resolve_left (not_le.mpr hm_pos)
          have hne : m.toReal - 1 ≠ 0 := sub_ne_zero.mpr hm1'.ne'; have hq0 : q.toReal ≠ 0 := hq_pos.ne'; have hm0 : m.toReal ≠ 0 := hm_pos.ne'; field_simp [hne, hq0, hm0] at hrel_real ⊢; nlinarith
        rw [eLnt _ hm_top, eLnt _ hq_top]; refine aeA _ fun z => ?_; have hKz : Measurable (fun w : G => K (z - w)) := hK.comp (mC.sub measurable_id); have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hKz.aemeasurable hF.aemeasurable; rwa [hK_pow_shift z m.toReal] at hhold
  · -- Now `p < ⊤`
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hp1).ne' hp_top
    have hq_top : q ≠ ⊤ := by
      intro hqt; subst hqt; rw [ENNReal.inv_top, zero_add] at hrel
      have hm_le : m⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; exact hm1
      have hp_pos' : (0 : ℝ≥0∞) < p⁻¹ := ENNReal.inv_pos.mpr hp_top
      have hlt : 1 < p⁻¹ + 1 := by simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hp_pos'
      exact not_lt_of_ge hm_le (hrel ▸ hlt)
    have hm_top : m ≠ ⊤ := by
      intro hmt; subst hmt; rw [ENNReal.inv_top, add_zero] at hrel
      have hq_le : q⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; exact hq1
      have hp_pos' : (0 : ℝ≥0∞) < p⁻¹ := ENNReal.inv_pos.mpr hp_top
      have hlt : 1 < p⁻¹ + 1 := by simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hp_pos'
      exact not_lt_of_ge hq_le (hrel ▸ hlt)
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hq1).ne' hq_top; have hm_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hm1).ne' hm_top
    have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    have hq_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
    have hm_ge1 : 1 ≤ m.toReal := by simpa using ENNReal.toReal_mono hm_top hm1
    have hrel_real : p.toReal⁻¹ + 1 = q.toReal⁻¹ + m.toReal⁻¹ := by
      have := congrArg ENNReal.toReal hrel; rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hp1).ne') ENNReal.one_ne_top, ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hq1).ne') (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hm1).ne'), ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this; exact this
    rw [eLnt _ hp_top, eLnt _ hm_top, eLnt _ hq_top]
    suffices hmain : ∫⁻ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ∂μ ≤
        (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal) *
        (∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal) by
      calc (∫⁻ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ∂μ) ^ (1 / p.toReal)
          ≤ ((∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal) * (∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal)) ^ (1 / p.toReal) :=
            eRL hmain (by positivity)
        _ = ((∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal)) ^ (1 / p.toReal) *
              ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal)) ^ (1 / p.toReal) :=
            eRM _ _ (by positivity)
        _ = (∫⁻ u, K u ^ m.toReal ∂μ) ^ (1 / m.toReal) *
              (∫⁻ w, F w ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
            rw [← eRM2, ← eRM2]; congr 2 <;> field_simp [hp_pos.ne', hm_pos.ne', hq_pos.ne']
    by_cases hp1_eq : p.toReal = 1
    · -- p = q = m = 1
      have hq1_eq : q.toReal = 1 := by
        have h1 : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1; have h2 : m.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
        have : q.toReal⁻¹ = 1 := by rw [hp1_eq, inv_one] at hrel_real; linarith
        exact inv_eq_one.mp this
      have hm1_eq : m.toReal = 1 := by
        rw [hp1_eq, hq1_eq, inv_one] at hrel_real
        exact inv_eq_one.mp (by linarith)
      simp only [hp1_eq, hq1_eq, hm1_eq, eR1, div_one]; rw [lIS hsub_meas.aemeasurable]
      have hinner : ∀ w, ∫⁻ z, K (z - w) * F w ∂μ = (∫⁻ u, K u ∂μ) * F w := fun w => by
        have hKw : Measurable (fun z => K (z - w)) := hK.comp (measurable_id.sub mC); rw [lMC _ hKw, lintegral_sub_right_eq_self K (μ := μ) w]
      simp_rw [hinner]; rw [lCM _ hF]
    · have hp_gt1 : 1 < p.toReal := lt_of_le_of_ne hp_ge1 (Ne.symm hp1_eq)
      set p' : ℝ := p.toReal / (p.toReal - 1)
      have hconj_p : Real.HolderConjugate p.toReal p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
        have hne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
        simp only [p']; field_simp [hne, hp_pos.ne']; ring⟩
      by_cases hq1_eq : q.toReal = 1
      · -- q = 1, m = p > 1
        have hm_eq : m.toReal = p.toReal := by
          rw [hq1_eq, inv_one] at hrel_real
          exact inv_injective (by linarith)
        rw [hq1_eq, hm_eq, div_self hp_pos.ne', eR1, div_one]; simp only [eR1]
        have hpt : ∀ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ≤
            (∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ) * (∫⁻ w, F w ∂μ) ^ (p.toReal - 1) := by
          intro z
          have hfac : ∀ w, K (z - w) * F w =
              (K (z - w) * F w ^ (1 / p.toReal)) * F w ^ (1 / p') := by
            intro w
            rw [mul_assoc, ← erap _ (by positivity) (by
              have := hconj_p.symm.pos; positivity),
              show 1 / p.toReal + 1 / p' = p.toReal⁻¹ + p'⁻¹ by simp [one_div],
              hconj_p.inv_add_inv_eq_one, eR1]
          have hm1 : Measurable (fun w => K (z - w) * F w ^ (1 / p.toReal)) :=
            (hK.comp (mC.sub measurable_id)).mul (hF.pow_const _)
          have hm2 : Measurable (fun w => F w ^ (1 / p')) := hF.pow_const _; have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj_p hm1.aemeasurable hm2.aemeasurable
          have hhold' : ∫⁻ w, K (z - w) * F w ∂μ ≤
              (∫⁻ w, (K (z - w) * F w ^ (1 / p.toReal)) ^ p.toReal ∂μ) ^ (1 / p.toReal) *
              (∫⁻ w, (F w ^ (1 / p')) ^ p' ∂μ) ^ (1 / p') := by
            convert hhold using 2
            ext w; exact hfac w
          have h1 : (fun w => (K (z - w) * F w ^ (1 / p.toReal)) ^ p.toReal) =
              fun w => K (z - w) ^ p.toReal * F w := by
            ext w; rw [eRM _ _ hp_pos.le, ← eRM2, one_div_mul_cancel hp_pos.ne', eR1]
          have h2 : (fun w => (F w ^ (1 / p')) ^ p') = F := by
            ext w; rw [← eRM2, one_div_mul_cancel hconj_p.symm.pos.ne', eR1]
          rw [h1, h2] at hhold'
          calc (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal
              ≤ ((∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ) ^ (1 / p.toReal) * (∫⁻ w, F w ∂μ) ^ (1 / p')) ^ p.toReal :=
                eRL hhold' hp_pos.le
            _ = (∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ) * (∫⁻ w, F w ∂μ) ^ (p.toReal - 1) := by
                rw [eRM _ _ hp_pos.le, ← eRM2, ← eRM2, one_div_mul_cancel hp_pos.ne', eR1]; congr 2; have hne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'; simp only [p']; field_simp [hne, hp_pos.ne']
        have hmeas_int : Measurable (fun z => ∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ) :=
          ((hK.comp (mFst.sub mSnd)).pow_const _ |>.mul (hF.comp mSnd)).lintegral_prod_right'
        calc ∫⁻ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ∂μ
            ≤ ∫⁻ z, (∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ) * (∫⁻ w, F w ∂μ) ^ (p.toReal - 1) ∂μ :=
              lM hpt
          _ = (∫⁻ z, ∫⁻ w, K (z - w) ^ p.toReal * F w ∂μ ∂μ) * (∫⁻ w, F w ∂μ) ^ (p.toReal - 1) :=
              lMC _ hmeas_int
          _ = ((∫⁻ u, K u ^ p.toReal ∂μ) * ∫⁻ w, F w ∂μ) * (∫⁻ w, F w ∂μ) ^ (p.toReal - 1) := by
              congr 1; rw [lIS (((hK.comp (mFst.sub mSnd)).pow_const _).mul (hF.comp mSnd)).aemeasurable]
              have hin : ∀ w, ∫⁻ z, K (z - w) ^ p.toReal * F w ∂μ =
                  (∫⁻ u, K u ^ p.toReal ∂μ) * F w := fun w => by
                have hKw : Measurable (fun z => K (z - w) ^ p.toReal) :=
                  (hK.comp (measurable_id.sub mC)).pow_const _
                rw [lMC _ hKw, hK_pow_shift_r w p.toReal]
              simp_rw [hin]; rw [lCM _ hF]
          _ = (∫⁻ u, K u ^ p.toReal ∂μ) * (∫⁻ w, F w ∂μ) ^ p.toReal := by
              rw [mul_assoc]; congr 1
              nth_rw 1 [← eR1 (∫⁻ w, F w ∂μ)]
              rw [← erap _ z1 (sub_pos.mpr hp_gt1)]; congr 1; ring
      · by_cases hm1_eq : m.toReal = 1
        · -- m = 1, q = p > 1
          have hq_eq : q.toReal = p.toReal := by
            rw [hm1_eq, inv_one] at hrel_real
            exact inv_injective (by linarith)
          rw [hm1_eq, hq_eq, div_self hp_pos.ne', eR1, div_one]; simp only [eR1]
          have hpt : ∀ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ≤
              (∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ) * (∫⁻ u, K u ∂μ) ^ (p.toReal - 1) := by
            intro z
            have hfac : ∀ w, K (z - w) * F w =
                (K (z - w) ^ (1 / p.toReal) * F w) * K (z - w) ^ (1 / p') := by
              intro w
              calc K (z - w) * F w
                  = K (z - w) ^ (1 / p.toReal + 1 / p') * F w := by
                    rw [show 1 / p.toReal + 1 / p' = p.toReal⁻¹ + p'⁻¹ by simp [one_div],
                      hconj_p.inv_add_inv_eq_one, eR1]
                _ = K (z - w) ^ (1 / p.toReal) * K (z - w) ^ (1 / p') * F w := by
                    rw [erap _ (by positivity) (by
                      have := hconj_p.symm.pos; positivity)]
                _ = (K (z - w) ^ (1 / p.toReal) * F w) * K (z - w) ^ (1 / p') := by ring
            have hm1 : Measurable (fun w => K (z - w) ^ (1 / p.toReal) * F w) :=
              ((hK.comp (mC.sub measurable_id)).pow_const _).mul hF
            have hm2 : Measurable (fun w => K (z - w) ^ (1 / p')) :=
              (hK.comp (mC.sub measurable_id)).pow_const _
            have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj_p hm1.aemeasurable hm2.aemeasurable
            have hhold' : ∫⁻ w, K (z - w) * F w ∂μ ≤
                (∫⁻ w, (K (z - w) ^ (1 / p.toReal) * F w) ^ p.toReal ∂μ) ^ (1 / p.toReal) *
                (∫⁻ w, (K (z - w) ^ (1 / p')) ^ p' ∂μ) ^ (1 / p') := by
              convert hhold using 2
              ext w; exact hfac w
            have h1 : (fun w => (K (z - w) ^ (1 / p.toReal) * F w) ^ p.toReal) =
                fun w => K (z - w) * F w ^ p.toReal := by
              ext w; rw [eRM _ _ hp_pos.le, ← eRM2, one_div_mul_cancel hp_pos.ne', eR1]
            have h2 : (fun w => (K (z - w) ^ (1 / p')) ^ p') = fun w => K (z - w) := by
              ext w; rw [← eRM2, one_div_mul_cancel hconj_p.symm.pos.ne', eR1]
            rw [h1, h2, hK_shift] at hhold'
            calc (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal
                ≤ ((∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ) ^ (1 / p.toReal) * (∫⁻ u, K u ∂μ) ^ (1 / p')) ^ p.toReal :=
                  eRL hhold' hp_pos.le
              _ = (∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ) * (∫⁻ u, K u ∂μ) ^ (p.toReal - 1) := by
                  rw [eRM _ _ hp_pos.le, ← eRM2, ← eRM2, one_div_mul_cancel hp_pos.ne', eR1]; congr 2; have hne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'; simp only [p']; field_simp [hne, hp_pos.ne']
          have hmeas_int : Measurable (fun z => ∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ) :=
            ((hK.comp (mFst.sub mSnd)).mul ((hF.comp mSnd).pow_const _)).lintegral_prod_right'
          calc ∫⁻ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ∂μ
              ≤ ∫⁻ z, (∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ) * (∫⁻ u, K u ∂μ) ^ (p.toReal - 1) ∂μ :=
                lM hpt
            _ = (∫⁻ z, ∫⁻ w, K (z - w) * F w ^ p.toReal ∂μ ∂μ) * (∫⁻ u, K u ∂μ) ^ (p.toReal - 1) :=
                lMC _ hmeas_int
            _ = ((∫⁻ u, K u ∂μ) * ∫⁻ w, F w ^ p.toReal ∂μ) * (∫⁻ u, K u ∂μ) ^ (p.toReal - 1) := by
                congr 1; rw [lIS ((hK.comp (mFst.sub mSnd)).mul ((hF.comp mSnd).pow_const _)).aemeasurable]
                have hin : ∀ w, ∫⁻ z, K (z - w) * F w ^ p.toReal ∂μ =
                    (∫⁻ u, K u ∂μ) * F w ^ p.toReal := fun w => by
                  have hKw : Measurable (fun z => K (z - w)) := hK.comp (measurable_id.sub mC); rw [lMC _ hKw, lintegral_sub_right_eq_self K (μ := μ) w]
                simp_rw [hin]; rw [lCM _ (hF.pow_const _)]
            _ = (∫⁻ u, K u ∂μ) ^ p.toReal * (∫⁻ w, F w ^ p.toReal ∂μ) := by
                rw [mul_right_comm]; congr 1
                nth_rw 1 [← eR1 (∫⁻ u, K u ∂μ)]
                rw [← erap _ z1 (sub_pos.mpr hp_gt1)]; congr 1; ring
        · -- General interior case: 1 < q < p < ⊤ and 1 < m < p < ⊤
          have hq_gt1 : 1 < q.toReal := lt_of_le_of_ne hq_ge1 (Ne.symm hq1_eq); have hm_gt1 : 1 < m.toReal := lt_of_le_of_ne hm_ge1 (Ne.symm hm1_eq)
          have hq_lt_p : q.toReal < p.toReal := by
            have h1 : m.toReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt1
            have h2 : p.toReal⁻¹ < q.toReal⁻¹ := by linarith
            exact (inv_lt_inv₀ hp_pos hq_pos).mp h2
          have hm_lt_p : m.toReal < p.toReal := by
            have h1 : q.toReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
            have h2 : p.toReal⁻¹ < m.toReal⁻¹ := by linarith
            exact (inv_lt_inv₀ hp_pos hm_pos).mp h2
          set α : ℝ := q.toReal⁻¹ - p.toReal⁻¹
          set β : ℝ := m.toReal⁻¹ - p.toReal⁻¹
          have hα_pos : 0 < α := sub_pos.mpr ((inv_lt_inv₀ hp_pos hq_pos).mpr hq_lt_p); have hβ_pos : 0 < β := sub_pos.mpr ((inv_lt_inv₀ hp_pos hm_pos).mpr hm_lt_p)
          have hαβ : α + β = 1 / p' := by
            have hne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'; simp only [α, β, p']
            have h1 : α + β = 1 - p.toReal⁻¹ := by simp only [α, β]; linarith
            rw [show q.toReal⁻¹ - p.toReal⁻¹ + (m.toReal⁻¹ - p.toReal⁻¹) = 1 - p.toReal⁻¹ by linarith]
            field_simp [hne, hp_pos.ne']
          set r₁ : ℝ := 1 / (p' * α)
          set r₂ : ℝ := 1 / (p' * β)
          have hconj2 : Real.HolderConjugate r₁ r₂ := by
            have hr1_gt1 : 1 < r₁ := by
              rw [show r₁ = (p' * α)⁻¹ by simp [r₁]]
              rw [one_lt_inv₀ (mul_pos hconj_p.symm.pos hα_pos)]
              have h1 : p' * (α + β) = 1 := by rw [hαβ, mul_one_div_cancel hconj_p.symm.pos.ne']
              nlinarith [hconj_p.symm.pos, hβ_pos]
            refine Real.holderConjugate_iff.mpr ⟨hr1_gt1, ?_⟩; simp only [r₁, r₂, one_div, inv_inv]; rw [← mul_add, hαβ, mul_one_div_cancel hconj_p.symm.pos.ne']
          have hpt : ∀ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ≤
              (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) *
              ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) *
                (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1)) := by
            intro z; have hm_rat : 0 < 1 - m.toReal / p.toReal := sub_pos.mpr ((div_lt_one hp_pos).mpr hm_lt_p); have hq_rat : 0 < 1 - q.toReal / p.toReal := sub_pos.mpr ((div_lt_one hp_pos).mpr hq_lt_p)
            have hfac : ∀ w, K (z - w) * F w =
                (K (z - w) ^ (m.toReal / p.toReal) * F w ^ (q.toReal / p.toReal)) *
                (F w ^ (1 - q.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) := by
              intro w
              have hK1 : K (z - w) ^ (m.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal) = K (z - w) := by rw [← erap _ (div_pos hm_pos hp_pos) hm_rat, add_sub_cancel, eR1]
              have hF1 : F w ^ (q.toReal / p.toReal) * F w ^ (1 - q.toReal / p.toReal) = F w := by rw [← erap _ (div_pos hq_pos hp_pos) hq_rat, add_sub_cancel, eR1]
              calc K (z - w) * F w
                  = (K (z - w) ^ (m.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) *
                      (F w ^ (q.toReal / p.toReal) * F w ^ (1 - q.toReal / p.toReal)) := by
                    rw [hK1, hF1]
                _ = (K (z - w) ^ (m.toReal / p.toReal) * F w ^ (q.toReal / p.toReal)) *
                      (F w ^ (1 - q.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) := by
                    ring
            have hm1 : Measurable (fun w => K (z - w) ^ (m.toReal / p.toReal) * F w ^ (q.toReal / p.toReal)) :=
              ((hK.comp (mC.sub measurable_id)).pow_const _).mul (hF.pow_const _)
            have hm2 : Measurable (fun w => F w ^ (1 - q.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) :=
              (hF.pow_const _).mul ((hK.comp (mC.sub measurable_id)).pow_const _)
            have hhold1_raw := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj_p hm1.aemeasurable hm2.aemeasurable
            have hhold1 : ∫⁻ w, K (z - w) * F w ∂μ ≤
                (∫⁻ w, (K (z - w) ^ (m.toReal / p.toReal) * F w ^ (q.toReal / p.toReal)) ^ p.toReal ∂μ) ^ (1 / p.toReal) *
                (∫⁻ w, (F w ^ (1 - q.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) ^ p' ∂μ) ^ (1 / p') := by
              convert hhold1_raw using 2
              ext w; exact hfac w
            have hstep1 : (fun w => (K (z - w) ^ (m.toReal / p.toReal) * F w ^ (q.toReal / p.toReal)) ^ p.toReal) =
                fun w => K (z - w) ^ m.toReal * F w ^ q.toReal := by
              ext w; rw [eRM _ _ hp_pos.le, ← eRM2, ← eRM2, div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne']
            rw [hstep1] at hhold1; have hm3 : Measurable (fun w => F w ^ ((1 - q.toReal / p.toReal) * p')) := hF.pow_const _
            have hm4 : Measurable (fun w => K (z - w) ^ ((1 - m.toReal / p.toReal) * p')) :=
              (hK.comp (mC.sub measurable_id)).pow_const _
            have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2 hm3.aemeasurable hm4.aemeasurable
            have hpow_split : (fun w => (F w ^ (1 - q.toReal / p.toReal) * K (z - w) ^ (1 - m.toReal / p.toReal)) ^ p') =
                fun w => F w ^ ((1 - q.toReal / p.toReal) * p') * K (z - w) ^ ((1 - m.toReal / p.toReal) * p') := by
              ext w; rw [eRM _ _ hconj_p.symm.pos.le, ← eRM2, ← eRM2]
            have hexpF : (1 - q.toReal / p.toReal) * p' * r₁ = q.toReal := by
              simp only [r₁, α]
              have h1 : 1 - q.toReal / p.toReal = q.toReal * (q.toReal⁻¹ - p.toReal⁻¹) := by field_simp [hq_pos.ne', hp_pos.ne']
              rw [h1]; have hne1 : p' ≠ 0 := hconj_p.symm.pos.ne'; have hne2 : q.toReal⁻¹ - p.toReal⁻¹ ≠ 0 := hα_pos.ne'; field_simp [hne1, hne2]; exact div_self (sub_ne_zero.mpr hq_lt_p.ne')
            have hexpK : (1 - m.toReal / p.toReal) * p' * r₂ = m.toReal := by
              simp only [r₂, β]
              have h1 : 1 - m.toReal / p.toReal = m.toReal * (m.toReal⁻¹ - p.toReal⁻¹) := by field_simp [hm_pos.ne', hp_pos.ne']
              rw [h1]; have hne1 : p' ≠ 0 := hconj_p.symm.pos.ne'; have hne2 : m.toReal⁻¹ - p.toReal⁻¹ ≠ 0 := hβ_pos.ne'; field_simp [hne1, hne2]; exact div_self (sub_ne_zero.mpr hm_lt_p.ne')
            have hF_r1 : (fun w => (F w ^ ((1 - q.toReal / p.toReal) * p')) ^ r₁) = fun w => F w ^ q.toReal := by ext w; rw [← eRM2, hexpF]
            have hK_r2 : (fun w => (K (z - w) ^ ((1 - m.toReal / p.toReal) * p')) ^ r₂) = fun w => K (z - w) ^ m.toReal := by ext w; rw [← eRM2, hexpK]
            rw [hF_r1, hK_r2, hK_pow_shift z m.toReal] at hhold2; rw [hpow_split] at hhold1
            have hcomb : ∫⁻ w, K (z - w) * F w ∂μ ≤
                (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) ^ (1 / p.toReal) *
                ((∫⁻ w, F w ^ q.toReal ∂μ) ^ α * (∫⁻ u, K u ^ m.toReal ∂μ) ^ β) := by
              calc ∫⁻ w, K (z - w) * F w ∂μ
                  ≤ (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) ^ (1 / p.toReal) *
                      ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (1 / r₁) * (∫⁻ u, K u ^ m.toReal ∂μ) ^ (1 / r₂)) ^ (1 / p') :=
                    hhold1.trans (mul_le_mul' le_rfl (eRL hhold2 (by positivity)))
                _ = (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) ^ (1 / p.toReal) *
                      ((∫⁻ w, F w ^ q.toReal ∂μ) ^ α * (∫⁻ u, K u ^ m.toReal ∂μ) ^ β) := by
                    congr 1
                    rw [eRM _ _ (by positivity), ← eRM2,
                      ← eRM2]
                    congr 2
                    · simp only [r₁]; field_simp [hconj_p.symm.pos.ne']
                    · simp only [r₂]; field_simp [hconj_p.symm.pos.ne']
            calc (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal
                ≤ ((∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) ^ (1 / p.toReal) * ((∫⁻ w, F w ^ q.toReal ∂μ) ^ α * (∫⁻ u, K u ^ m.toReal ∂μ) ^ β)) ^ p.toReal :=
                  eRL hcomb hp_pos.le
              _ = (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) *
                    ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) *
                      (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1)) := by
                  rw [eRM _ _ hp_pos.le, ← eRM2, one_div_mul_cancel hp_pos.ne', eR1, eRM _ _ hp_pos.le, ← eRM2, ← eRM2]; congr 3
                  · simp only [α]; field_simp [hq_pos.ne', hp_pos.ne']
                  · simp only [β]; field_simp [hm_pos.ne', hp_pos.ne']
          have hmeas_int : Measurable (fun z => ∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) :=
            (((hK.comp (mFst.sub mSnd)).pow_const _).mul ((hF.comp mSnd).pow_const _)).lintegral_prod_right'
          calc ∫⁻ z, (∫⁻ w, K (z - w) * F w ∂μ) ^ p.toReal ∂μ
              ≤ ∫⁻ z, (∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ) *
                  ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) * (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1)) ∂μ :=
                lM hpt
            _ = (∫⁻ z, ∫⁻ w, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ ∂μ) *
                  ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) * (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1)) :=
                lMC _ hmeas_int
            _ = ((∫⁻ u, K u ^ m.toReal ∂μ) * (∫⁻ w, F w ^ q.toReal ∂μ)) *
                  ((∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) *
                    (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1)) := by
                congr 1; rw [lIS (((hK.comp (mFst.sub mSnd)).pow_const _).mul ((hF.comp mSnd).pow_const _)).aemeasurable]
                have hin : ∀ w, ∫⁻ z, K (z - w) ^ m.toReal * F w ^ q.toReal ∂μ =
                    (∫⁻ u, K u ^ m.toReal ∂μ) * F w ^ q.toReal := fun w => by
                  have hKw : Measurable (fun z => K (z - w) ^ m.toReal) :=
                    (hK.comp (measurable_id.sub mC)).pow_const _
                  rw [lMC _ hKw, hK_pow_shift_r w m.toReal]
                simp_rw [hin]; rw [lCM _ (hF.pow_const _)]
            _ = (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal) *
                  (∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal) := by
                have hK_add : (∫⁻ u, K u ^ m.toReal ∂μ) * (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal - 1) =
                    (∫⁻ u, K u ^ m.toReal ∂μ) ^ (p.toReal / m.toReal) := by
                  nth_rw 1 [← eR1 (∫⁻ u, K u ^ m.toReal ∂μ)]
                  rw [← erap _ z1 (sub_pos.mpr ((one_lt_div hm_pos).mpr hm_lt_p))]; congr 1; ring
                have hF_add : (∫⁻ w, F w ^ q.toReal ∂μ) * (∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal - 1) =
                    (∫⁻ w, F w ^ q.toReal ∂μ) ^ (p.toReal / q.toReal) := by
                  nth_rw 1 [← eR1 (∫⁻ w, F w ^ q.toReal ∂μ)]
                  rw [← erap _ z1 (sub_pos.mpr ((one_lt_div hq_pos).mpr hq_lt_p))]; congr 1; ring
                rw [← hK_add, ← hF_add]; ring
noncomputable def Ti (d : ℕ) (g : Sp d → ℝ≥0∞) (z : ST d) : ℝ≥0∞ :=
  if 0 < z.2 then ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * g y else 0
noncomputable def Tf (d : ℕ) (F : ST d → ℝ≥0∞) (z : ST d) : ℝ≥0∞ :=
  ∫⁻ w : ST d, ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * F w
lemma mTi {d : ℕ} {g : Sp d → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Ti d g) := by
  have h1 : Measurable (fun p : (ST d) × Sp d =>
      ofReal (hk d p.1.2 (p.1.1 - p.2)) * g p.2) := by
    refine ((m_hk d).comp ((mFst.comp mFst |>.sub mSnd).prodMk (mSnd.comp mFst))).ennreal_ofReal.mul (hg.comp mSnd)
  have hset : MeasurableSet {z : ST d | 0 < z.2} :=
    (isOpen_lt cC cSnd).measurableSet
  exact h1.lintegral_prod_right'.ite hset mC
lemma mTf {d : ℕ} {F : ST d → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Tf d F) := by
  have h1 : Measurable (fun p : (ST d) × (ST d) =>
      ofReal (hk d (p.1.2 - p.2.2) (p.1.1 - p.2.1)) * F p.2) := by
    refine ((m_hk d).comp (((mFst.comp mFst).sub (mFst.comp mSnd)).prodMk ((mSnd.comp mFst).sub (mSnd.comp mSnd)))).ennreal_ofReal.mul
      (hF.comp mSnd)
  exact h1.lintegral_prod_right'
lemma lintegral_rpow_eq_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : α → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, F x ^ p ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ofReal (p * t ^ (p - 1)) * μ {x | ofReal t < F x} := by
  have hmeas_prod : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      if ofReal t < F x then ofReal (p * t ^ (p - 1)) else 0) := by
    have hset : MeasurableSet {z : α × ℝ | ofReal z.2 < F z.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp mSnd) (hF.comp mFst)
    exact ((mC.mul (mSnd.pow_const _)).ennreal_ofReal).ite hset mC
  have hswap : ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), (if ofReal t < F x then ofReal (p * t ^ (p - 1)) else 0) ∂volume) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ofReal (p * t ^ (p - 1)) * μ {x | ofReal t < F x} := by
    have h := lIS (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
      hmeas_prod.aemeasurable
    rw [h]; refine lC fun t => ?_; have hset : MeasurableSet {x | ofReal t < F x} := measurableSet_lt mC hF
    have hind : (fun x => if ofReal t < F x then ofReal (p * t ^ (p - 1)) else 0) =
        {x | ofReal t < F x}.indicator (fun _ => ofReal (p * t ^ (p - 1))) := by
      ext x; by_cases hx : ofReal t < F x <;> simp [hx]
    rw [hind, lintegral_indicator_const hset]
  rw [← hswap]; refine lC fun x => ?_
  by_cases hx0 : F x = 0
  · simp [hx0, ENNReal.zero_rpow_of_pos hp]
  by_cases hxtop : F x = ⊤
  · rw [hxtop, ENNReal.top_rpow_of_pos hp]
    have hcond : ∀ t : ℝ, ofReal t < ⊤ := fun _ => oRT; simp_rw [if_pos (hcond _)]
    symm
    rw [eq_top_iff]; refine le_of_forall_lt fun c hc => ?_
    obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ c < ofReal (M ^ p) := by
      refine ⟨max 1 ((c.toReal + 1) ^ (1 / p)), lt_of_lt_of_le z1 (le_max_left _ _), ?_⟩
      have hM0 : 0 ≤ (c.toReal + 1) ^ (1 / p) := by positivity
      have hle : (c.toReal + 1) ^ (1 / p) ≤ max 1 ((c.toReal + 1) ^ (1 / p)) := le_max_right _ _
      have hpow : c.toReal + 1 ≤ (max 1 ((c.toReal + 1) ^ (1 / p))) ^ p := by
        calc c.toReal + 1 = ((c.toReal + 1) ^ (1 / p)) ^ p := by
              rw [← rRMa (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
          _ ≤ (max 1 ((c.toReal + 1) ^ (1 / p))) ^ p := Real.rpow_le_rpow hM0 hle hp.le
      calc c = ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
        _ < ofReal (c.toReal + 1) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
        _ ≤ ofReal ((max 1 ((c.toReal + 1) ^ (1 / p))) ^ p) := oRL hpow
    have hsub : Ioo 0 M ⊆ Ioi 0 := fun _ ht => ht.1; refine lt_of_lt_of_le hM.2 ?_
    calc ofReal (M ^ p)
        = ∫⁻ t in Ioo 0 M, ofReal (p * t ^ (p - 1)) := by
          have hint : IntegrableOn (fun t : ℝ => p * t ^ (p - 1)) (Ioo 0 M) volume :=
            (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (by linarith : (-1 : ℝ) < p - 1)).1).mono_set
              Set.Ioo_subset_Ioc_self).const_mul p
          rw [← oRI hint (by
            filter_upwards [aeM mIoo] with t ht
            have ht0 : 0 ≤ t := ht.1.le; positivity)]
          congr 1
          rw [iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.1.le,
            integral_rpow (Or.inl (by linarith)),
            sub_add_cancel, Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne']
      _ ≤ ∫⁻ t in Ioi 0, ofReal (p * t ^ (p - 1)) :=
          lintegral_mono_set hsub
  · set a : ℝ := (F x).toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hx0 hxtop; have hFx : F x = ofReal a := (ENNReal.ofReal_toReal hxtop).symm; rw [hFx, ENNReal.ofReal_rpow_of_nonneg ha_pos.le hp.le]
    have hset_eq : (∫⁻ t in Ioi (0 : ℝ), if ofReal t < ofReal a then ofReal (p * t ^ (p - 1)) else 0) =
        ∫⁻ t in Ioo (0 : ℝ) a, ofReal (p * t ^ (p - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator mIoo]; refine lC fun t => ?_
      by_cases ht0 : 0 < t
      · rw [iM (show t ∈ Ioi 0 from ht0)]
        by_cases hta : t < a
        · rw [iM (show t ∈ Ioo 0 a from ⟨ht0, hta⟩), if_pos ((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hta)]
        · rw [iNM (show t ∉ Ioo 0 a from fun h => hta h.2), if_neg (not_lt.mpr (oRL (not_lt.mp hta)))]
      · rw [iNM (show t ∉ Ioi 0 from ht0), iNM (show t ∉ Ioo 0 a from fun h => ht0 h.1)]
    rw [hset_eq]
    have hint : IntegrableOn (fun t : ℝ => p * t ^ (p - 1)) (Ioo 0 a) volume :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith : (-1 : ℝ) < p - 1)).1).mono_set
        Set.Ioo_subset_Ioc_self).const_mul p
    rw [← oRI hint (by
      filter_upwards [aeM mIoo] with t ht
      have ht0 : 0 ≤ t := ht.1.le; positivity)]
    congr 1
    rw [iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_pos.le,
      integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne']
lemma T_init_le_const {d : ℕ} {g : Sp d → ℝ≥0∞} {M : ℝ≥0∞} (hg : ∀ y, g y ≤ M)
    (z : ST d) : Ti d g z ≤ M := by
  unfold Ti
  split_ifs with ht
  · have h1 : ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * g y ≤
        ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * M :=
      lM fun y => mul_le_mul' le_rfl (hg y)
    have hK_meas : Measurable (fun y : Sp d => ofReal (hk d z.2 (z.1 - y))) :=
      ((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal
    rw [lMC _ hK_meas] at h1
    have hK1 : ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) = 1 := by
      rw [lintegral_sub_left_eq_self (fun u => ofReal (hk d z.2 u)) z.1]; obtain ⟨hint, hval⟩ := i_hk (d := d) ht; rw [← oRI hint (aeA _ fun x => hk_nn d z.2 x), hval, oR1]
    rwa [hK1, one_mul] at h1
  · exact bot_le
lemma T_init_le_essSup {d : ℕ} (g : Sp d → ℝ≥0∞) (z : ST d) :
    Ti d g z ≤ essSup g volume := by
  unfold Ti
  split_ifs with ht
  · have h1 : ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * g y ≤
        ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * essSup g volume := by
      refine lMA ?_
      filter_upwards [ae_le_essSup (μ := volume) (f := g)] with y hy
      exact mul_le_mul' le_rfl hy
    have hK_meas : Measurable (fun y : Sp d => ofReal (hk d z.2 (z.1 - y))) :=
      ((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal
    rw [lMC _ hK_meas] at h1
    have hK1 : ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) = 1 := by
      rw [lintegral_sub_left_eq_self (fun u => ofReal (hk d z.2 u)) z.1]; obtain ⟨hint, hval⟩ := i_hk (d := d) ht; rw [← oRI hint (aeA _ fun x => hk_nn d z.2 x), hval, oR1]
    rwa [hK1, one_mul] at h1
  · exact bot_le
lemma T_init_weak_one {d : ℕ} (hd : 1 ≤ d) {g : Sp d → ℝ≥0∞} (hg : Measurable g)
    {lam : ℝ} (hlam : 0 < lam) :
    (volume.prod volume) {z : ST d | ofReal lam < Ti d g z} ≤
      ofReal ((4 * piR)⁻¹ * lam ^ (-(((d : ℝ) + 2) / (d : ℝ)))) *
        (∫⁻ y : Sp d, g y) ^ (((d : ℝ) + 2) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set p₀ : ℝ := ((d : ℝ) + 2) / (d : ℝ)
  have hp₀_pos : 0 < p₀ := by positivity
  set I : ℝ≥0∞ := ∫⁻ y : Sp d, g y
  by_cases hI0 : I = 0
  · have hgae : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).mp hI0
    have hT0 : ∀ z, Ti d g z = 0 := by
      intro z; unfold Ti
      split_ifs
      · refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · exact (((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal.mul hg).aemeasurable
        · filter_upwards [hgae] with y hy; simp [hy]
      · rfl
    have hempty : {z : ST d | ofReal lam < Ti d g z} = ∅ := by ext z; simp [hT0 z]
    simp [hempty]
  by_cases hItop : I = ⊤
  · rw [hItop, ENNReal.top_rpow_of_pos hp₀_pos]
    have hc_pos : 0 < (4 * piR)⁻¹ * lam ^ (-p₀) := by positivity
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top
  set I_r : ℝ := I.toReal
  have hIr_pos : 0 < I_r := ENNReal.toReal_pos hI0 hItop; have hI_eq : I = ofReal I_r := (ENNReal.ofReal_toReal hItop).symm
  set t₀ : ℝ := (4 * piR)⁻¹ * (I_r / lam) ^ (2 / (d : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  have hsub : {z : ST d | ofReal lam < Ti d g z} ⊆
      {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z} := by
    intro z hz
    have hpos : 0 < z.2 := by
      by_contra hle
      have : Ti d g z = 0 := if_neg hle; change ofReal lam < Ti d g z at hz; rw [this] at hz; exact not_lt_of_ge bot_le hz
    refine ⟨⟨hpos, ?_⟩, hz⟩
    by_contra hge
    push Not at hge
    have hpeak : Ti d g z ≤ ofReal ((4 * piR * z.2) ^ (-(d : ℝ) / 2)) * I := by
      unfold Ti; rw [if_pos hpos]
      calc ∫⁻ y : Sp d, ofReal (hk d z.2 (z.1 - y)) * g y
          ≤ ∫⁻ y : Sp d, ofReal ((4 * piR * z.2) ^ (-(d : ℝ) / 2)) * g y :=
            lM fun y => mul_le_mul' (oRL (heatKernel_le_peak hpos _)) le_rfl
        _ = ofReal ((4 * piR * z.2) ^ (-(d : ℝ) / 2)) * I :=
            lCM _ hg
    have hle_t0 : (4 * piR * z.2) ^ (-(d : ℝ) / 2) ≤ (4 * piR * t₀) ^ (-(d : ℝ) / 2) := by
      have h1 : 4 * piR * t₀ ≤ 4 * piR * z.2 := by nlinarith [Real.pi_pos]
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    have ht0_val : (4 * piR * t₀) ^ (-(d : ℝ) / 2) * I_r = lam := by
      have h4pi : 4 * piR * t₀ = (I_r / lam) ^ (2 / (d : ℝ)) := by simp only [t₀]; field_simp [Real.pi_pos.ne']
      rw [h4pi, ← rRMa (by positivity),
        show 2 / (d : ℝ) * (-(d : ℝ) / 2) = -1 by field_simp [hd_pos.ne'],
        Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ hIr_pos.ne']
    have hle_lam : Ti d g z ≤ ofReal lam := by
      calc Ti d g z
          ≤ ofReal ((4 * piR * z.2) ^ (-(d : ℝ) / 2)) * ofReal I_r :=
            hI_eq ▸ hpeak
        _ ≤ ofReal ((4 * piR * t₀) ^ (-(d : ℝ) / 2)) * ofReal I_r :=
            mul_le_mul' (oRL hle_t0) le_rfl
        _ = ofReal ((4 * piR * t₀) ^ (-(d : ℝ) / 2) * I_r) :=
            (oRM (by positivity)).symm
        _ = ofReal lam := by rw [ht0_val]
    exact not_lt_of_ge hle_lam hz
  have hS_meas : MeasurableSet {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z} :=
    (mIoo.preimage mSnd).inter (measurableSet_lt mC (mTi hg))
  have hmarkov : ofReal lam *
      (volume.prod volume) {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z} ≤
      ∫⁻ z in (univ : Set (Sp d)) ×ˢ Ioo 0 t₀, Ti d g z ∂(volume.prod volume) := by
    rw [← lintegral_indicator_const hS_meas]
    calc ∫⁻ z, {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z}.indicator
            (fun _ => ofReal lam) z ∂(volume.prod volume)
        ≤ ∫⁻ z, ((univ : Set (Sp d)) ×ˢ Ioo 0 t₀).indicator (Ti d g) z ∂(volume.prod volume) := by
          refine lM fun z => ?_
          by_cases hz : z ∈ {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z}
          · rw [iM hz, iM (show z ∈ univ ×ˢ Ioo 0 t₀ from ⟨trivial, hz.1⟩)]
            exact hz.2.le
          · rw [iNM hz]; exact bot_le
      _ = ∫⁻ z in (univ : Set (Sp d)) ×ˢ Ioo 0 t₀, Ti d g z ∂(volume.prod volume) :=
          lintegral_indicator (MeasurableSet.univ.prod mIoo) _
  have hint_strip : ∫⁻ z in (univ : Set (Sp d)) ×ˢ Ioo 0 t₀, Ti d g z ∂(volume.prod volume) =
      ofReal t₀ * I := by
    rw [← lintegral_indicator (MeasurableSet.univ.prod mIoo), lPS _ ((mTi hg).indicator (MeasurableSet.univ.prod mIoo)).aemeasurable]
    have hinner : ∀ t : ℝ,
        ∫⁻ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 t₀).indicator (Ti d g) (x, t) =
        (Ioo 0 t₀).indicator (fun _ => I) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 t₀
      · rw [iM ht]
        have heq : ∀ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 t₀).indicator (Ti d g) (x, t) =
            ∫⁻ y : Sp d, ofReal (hk d t (x - y)) * g y := fun x => by
          rw [iM (show (x, t) ∈ univ ×ˢ Ioo 0 t₀ from ⟨trivial, ht⟩)]; unfold Ti; exact if_pos ht.1
        simp_rw [heq]
        have hK_prod : Measurable (Function.uncurry fun (x y : Sp d) => ofReal (hk d t (x - y)) * g y) :=
          (((c_hk d t).comp (cFst.sub cSnd)).measurable.ennreal_ofReal).mul
            (hg.comp mSnd)
        rw [lIS hK_prod.aemeasurable]
        have hK1 : ∀ y : Sp d, ∫⁻ x : Sp d, ofReal (hk d t (x - y)) * g y = g y := fun y => by
          have hKy : Measurable (fun x : Sp d => ofReal (hk d t (x - y))) :=
            ((c_hk d t).comp (cId.sub cC)).measurable.ennreal_ofReal
          rw [lMC _ hKy, lintegral_sub_right_eq_self (fun u => ofReal (hk d t u)) y]; obtain ⟨hint, hval⟩ := i_hk (d := d) ht.1; rw [← oRI hint (aeA _ fun u => hk_nn d t u), hval, oR1, one_mul]
        simp_rw [hK1]; rfl
      · rw [iNM ht]
        have heq : ∀ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 t₀).indicator (Ti d g) (x, t) = 0 := fun x =>
          iNM (fun h => ht h.2) _
        simp_rw [heq]; exact lintegral_zero
    simp_rw [hinner, lintegral_indicator_const mIoo, Real.volume_Ioo, sub_zero, mul_comm]
  rw [hint_strip] at hmarkov; have hlam_ne0 : ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'; have hlam_netop : ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (volume.prod volume) {z : ST d | ofReal lam < Ti d g z}
      ≤ (volume.prod volume) {z : ST d | z.2 ∈ Ioo 0 t₀ ∧ ofReal lam < Ti d g z} :=
        measure_mono hsub
    _ ≤ (ofReal t₀ * I) / ofReal lam :=
        (ENNReal.le_div_iff_mul_le (Or.inl hlam_ne0) (Or.inl hlam_netop)).mpr (by rwa [mul_comm])
    _ = ofReal ((4 * piR)⁻¹ * lam ^ (-p₀)) * I ^ p₀ := by
        rw [hI_eq, ← oRM ht₀_pos.le, ← ENNReal.ofReal_div_of_pos hlam, ENNReal.ofReal_rpow_of_nonneg hIr_pos.le hp₀_pos.le,
          ← oRM (by positivity)]
        congr 1; simp only [t₀, p₀]; rw [Real.div_rpow hIr_pos.le hlam.le, Real.rpow_neg hlam.le]
        have hexp : 2 / (d : ℝ) + 1 = ((d : ℝ) + 2) / (d : ℝ) := by field_simp [hd_pos.ne']; ring
        calc (4 * piR)⁻¹ * (I_r ^ (2 / (d : ℝ)) / lam ^ (2 / (d : ℝ))) * I_r / lam
            = (4 * piR)⁻¹ * (lam ^ (2 / (d : ℝ)) * lam)⁻¹ * (I_r ^ (2 / (d : ℝ)) * I_r) := by field_simp [hlam.ne', (rRP hlam _).ne', Real.pi_pos.ne']
          _ = (4 * piR)⁻¹ * (lam ^ (((d : ℝ) + 2) / (d : ℝ)))⁻¹ * I_r ^ (((d : ℝ) + 2) / (d : ℝ)) := by rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_add_one hIr_pos.ne', hexp]
lemma T_init_critical_bound {d : ℕ} (hd : 1 ≤ d) {p r : ℝ≥0∞}
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (hp_top : p ≠ ⊤)
    (hcrit : (d : ℝ≥0∞) * r⁻¹ = (d + 2 : ℝ≥0∞) * p⁻¹) :
    ∃ C : ℝ≥0, ∀ g : Sp d → ℝ≥0∞, Measurable g →
      ennLp (Ti d g) p (volume.prod volume) ≤ (C : ℝ≥0∞) * ennLp g r volume := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_gt1 : 1 < r.toReal := by
    have := ENNReal.toReal_strict_mono hr_top hr1; simpa using this
  have hr_pos : 0 < r.toReal := z1.trans hr_gt1
  set p₀ : ℝ := ((d : ℝ) + 2) / (d : ℝ)
  have hp₀_gt1 : 1 < p₀ := (one_lt_div hd_pos).mpr (by linarith)
  have hp₀_pos : 0 < p₀ := z1.trans hp₀_gt1
  have hp_pos : 0 < p.toReal := by
    have hp0 : p ≠ 0 := by
      intro hp0; subst hp0
      rw [ENNReal.inv_zero, ENNReal.mul_top (by positivity)] at hcrit
      have hne : (d : ℝ≥0∞) * r⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.inv_ne_top.mpr (z1.trans hr1).ne')
      exact hne hcrit
    exact ENNReal.toReal_pos hp0 hp_top
  have hp_eq : p.toReal = r.toReal * p₀ := by
    have h := congrArg ENNReal.toReal hcrit
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    simp only [p₀]; field_simp [hd_pos.ne', hr_pos.ne', hp_pos.ne'] at h ⊢; linarith
  have hp_ge1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_toReal hp_top, ← oR1]
    exact oRL (by nlinarith)
  set K : ℝ := p.toReal * (4 * piR)⁻¹ * (2 : ℝ) ^ (p₀ + (r.toReal - 1) * (p₀ - 1)) *
    ((2 : ℝ) ^ (r.toReal - 1) / (r.toReal - 1))
  have hK_pos : 0 < K := by
    have hrsub : 0 < r.toReal - 1 := sub_pos.mpr hr_gt1; positivity
  refine ⟨(ofReal (K ^ (1 / p.toReal))).toNNReal, fun g hg => ?_⟩; rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, eLnt _ hp_top, eLnt _ hr_top]
  set Ir : ℝ≥0∞ := ∫⁻ y : Sp d, g y ^ r.toReal
  by_cases hIr0 : Ir = 0
  · have hgae : g =ᵐ[volume] 0 := by
      have h := (lintegral_eq_zero_iff (hg.pow_const _)).mp hIr0
      filter_upwards [h] with y hy
      exact (ENNReal.rpow_eq_zero_iff.mp hy).elim And.left (fun h => absurd h.2 (not_lt_of_ge hr_pos.le))
    have hT0 : ∀ z, Ti d g z = 0 := by
      intro z; unfold Ti
      split_ifs
      · refine (lintegral_eq_zero_iff' ?_).mpr ?_
        · exact (((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal.mul hg).aemeasurable
        · filter_upwards [hgae] with y hy; simp [hy]
      · rfl
    simp [hT0, ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)]
  by_cases hIrtop : Ir = ⊤
  · rw [hIrtop, ENNReal.top_rpow_of_pos (div_pos z1 hr_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  set N : ℝ≥0∞ := Ir ^ (1 / r.toReal)
  have hN0 : N ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIr0) hIrtop).ne'
  have hNtop : N ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIrtop
  let gn : Sp d → ℝ≥0∞ := fun y => N⁻¹ * g y; have hgn_meas : Measurable gn := mC.mul hg
  have hgn_norm : ∫⁻ y : Sp d, gn y ^ r.toReal = 1 := by
    simp only [gn, eRM _ _ hr_pos.le]; rw [lCM _ (hg.pow_const _)]; change (N⁻¹) ^ r.toReal * Ir = 1; rw [ENNReal.inv_rpow, ← eRM2, one_div_mul_cancel hr_pos.ne', eR1, ENNReal.inv_mul_cancel hIr0 hIrtop]
  have hT_scale : ∀ z, Ti d g z = N * Ti d gn z := by
    intro z; unfold Ti
    split_ifs with ht
    · have hEq : ∀ y, ofReal (hk d z.2 (z.1 - y)) * g y =
          N * (ofReal (hk d z.2 (z.1 - y)) * gn y) := fun y => by
        simp only [gn]; rw [← mul_assoc, mul_comm N, mul_assoc, ← mul_assoc N N⁻¹, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]
      simp_rw [hEq]; exact lCM _ (((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal.mul hgn_meas)
    · simp
  suffices hnorm_bound : ∫⁻ z : ST d, Ti d gn z ^ p.toReal ∂(volume.prod volume) ≤ ofReal K by
    calc (∫⁻ z : ST d, Ti d g z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal)
        = (∫⁻ z : ST d, (N * Ti d gn z) ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by simp_rw [hT_scale]
      _ = (N ^ p.toReal * ∫⁻ z : ST d, Ti d gn z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by
          congr 1; simp_rw [eRM _ _ hp_pos.le]; exact lCM _ ((mTi hgn_meas).pow_const _)
      _ = N * (∫⁻ z : ST d, Ti d gn z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by
          rw [eRM _ _ (by positivity), ← eRM2,
            mul_one_div_cancel hp_pos.ne', eR1]
      _ ≤ N * (ofReal K) ^ (1 / p.toReal) := mul_le_mul' le_rfl (eRL hnorm_bound (by positivity))
      _ = ofReal (K ^ (1 / p.toReal)) * N := by
          rw [ENNReal.ofReal_rpow_of_nonneg hK_pos.le (by positivity), mul_comm]
  rw [lintegral_rpow_eq_layercake (mTi hgn_meas) hp_pos]
  have hpointwise : ∀ t : ℝ, 0 < t →
      ofReal (p.toReal * t ^ (p.toReal - 1)) *
        (volume.prod volume) {z : ST d | ofReal t < Ti d gn z} ≤
      ofReal (p.toReal * (4 * piR)⁻¹ * (2 : ℝ) ^ (p₀ + (r.toReal - 1) * (p₀ - 1)) * t ^ (r.toReal - 2)) *
        ∫⁻ y : Sp d, (if ofReal (t / 2) < gn y then gn y else 0) := by
    intro t ht; let g₁ : Sp d → ℝ≥0∞ := fun y => if ofReal (t / 2) < gn y then gn y else 0; let g₂ : Sp d → ℝ≥0∞ := fun y => if ofReal (t / 2) < gn y then 0 else gn y; have hg₁_meas : Measurable g₁ := hgn_meas.ite (measurableSet_lt mC hgn_meas) mC
    have hsplit_T : ∀ z, Ti d gn z = Ti d g₁ z + Ti d g₂ z := by
      intro z; unfold Ti
      split_ifs with hz
      · have hsum : ∀ y, ofReal (hk d z.2 (z.1 - y)) * gn y =
            ofReal (hk d z.2 (z.1 - y)) * g₁ y +
            ofReal (hk d z.2 (z.1 - y)) * g₂ y := fun y => by
          simp only [g₁, g₂]; split_ifs <;> simp
        simp_rw [hsum]; exact lAL (((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal.mul hg₁_meas) _
      · simp
    have hg₂_le : ∀ z, Ti d g₂ z ≤ ofReal (t / 2) :=
      T_init_le_const fun y => by
        simp only [g₂]; split_ifs with h
        · exact bot_le
        · exact not_lt.mp h
    have hsub : {z : ST d | ofReal t < Ti d gn z} ⊆
        {z : ST d | ofReal (t / 2) < Ti d g₁ z} := by
      intro z hz
      by_contra hle
      change ¬ofReal (t / 2) < Ti d g₁ z at hle; rw [not_lt] at hle
      have hsum_le : Ti d gn z ≤ ofReal t := by
        rw [hsplit_T z]
        calc Ti d g₁ z + Ti d g₂ z
            ≤ ofReal (t / 2) + ofReal (t / 2) := add_le_add hle (hg₂_le z)
          _ = ofReal (t / 2 + t / 2) := (oRA (by positivity) (by positivity)).symm
          _ = ofReal t := by ring_nf
      exact not_lt_of_ge hsum_le hz
    have hweak := (measure_mono hsub).trans (T_init_weak_one hd hg₁_meas (by positivity : 0 < t / 2))
    have hg₁_L1_le : ∫⁻ y : Sp d, g₁ y ≤ ofReal ((t / 2) ^ (-(r.toReal - 1))) := by
      have hpt : ∀ y, g₁ y ≤ ofReal ((t / 2) ^ (-(r.toReal - 1))) * gn y ^ r.toReal := by
        intro y; simp only [g₁]
        split_ifs with hy
        · have h1 : ofReal ((t / 2) ^ (r.toReal - 1)) ≤ gn y ^ (r.toReal - 1) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hr_gt1.le)]
            exact eRL hy.le (sub_nonneg.mpr hr_gt1.le)
          have h2 : ofReal ((t / 2) ^ (-(r.toReal - 1))) * ofReal ((t / 2) ^ (r.toReal - 1)) = 1 := by
            rw [← oRM (by positivity), ← rRA (by positivity),
              neg_add_cancel, Real.rpow_zero, oR1]
          calc gn y = 1 * gn y := (one_mul _).symm
            _ = (ofReal ((t / 2) ^ (-(r.toReal - 1))) * ofReal ((t / 2) ^ (r.toReal - 1))) * gn y := by rw [h2]
            _ = ofReal ((t / 2) ^ (-(r.toReal - 1))) *
                  (ofReal ((t / 2) ^ (r.toReal - 1)) * gn y) := mul_assoc _ _ _
            _ ≤ ofReal ((t / 2) ^ (-(r.toReal - 1))) * (gn y ^ (r.toReal - 1) * gn y) :=
                mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
            _ = ofReal ((t / 2) ^ (-(r.toReal - 1))) * gn y ^ r.toReal := by
                congr 1
                nth_rw 2 [← eR1 (gn y)]
                rw [← erap _ (sub_pos.mpr hr_gt1) z1, sub_add_cancel]
        · exact bot_le
      calc ∫⁻ y, g₁ y
          ≤ ∫⁻ y, ofReal ((t / 2) ^ (-(r.toReal - 1))) * gn y ^ r.toReal := lM hpt
        _ = ofReal ((t / 2) ^ (-(r.toReal - 1))) * ∫⁻ y, gn y ^ r.toReal :=
            lCM _ (hgn_meas.pow_const _)
        _ = ofReal ((t / 2) ^ (-(r.toReal - 1))) := by rw [hgn_norm, mul_one]
    have hg₁_pow : (∫⁻ y, g₁ y) ^ p₀ ≤
        ofReal ((t / 2) ^ (-(r.toReal - 1) * (p₀ - 1))) * ∫⁻ y, g₁ y := by
      have hsplit : (∫⁻ y, g₁ y) ^ p₀ = (∫⁻ y, g₁ y) ^ (p₀ - 1) * (∫⁻ y, g₁ y) := by
        nth_rw 3 [← eR1 (∫⁻ y, g₁ y)]
        rw [← erap _ (sub_pos.mpr hp₀_gt1) z1, sub_add_cancel]
      rw [hsplit]; refine mul_le_mul' ?_ le_rfl
      calc (∫⁻ y, g₁ y) ^ (p₀ - 1)
          ≤ (ofReal ((t / 2) ^ (-(r.toReal - 1)))) ^ (p₀ - 1) :=
            eRL hg₁_L1_le (sub_nonneg.mpr hp₀_gt1.le)
        _ = ofReal ((t / 2) ^ (-(r.toReal - 1) * (p₀ - 1))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp₀_gt1.le),
              ← rRMa (by positivity)]
    calc ofReal (p.toReal * t ^ (p.toReal - 1)) *
            (volume.prod volume) {z | ofReal t < Ti d gn z}
        ≤ ofReal (p.toReal * t ^ (p.toReal - 1)) *
            (ofReal ((4 * piR)⁻¹ * (t / 2) ^ (-p₀)) * (ofReal ((t / 2) ^ (-(r.toReal - 1) * (p₀ - 1))) * ∫⁻ y, g₁ y)) :=
          mul_le_mul' le_rfl (hweak.trans (mul_le_mul' le_rfl hg₁_pow))
      _ = ofReal (p.toReal * t ^ (p.toReal - 1) * ((4 * piR)⁻¹ * (t / 2) ^ (-p₀)) * (t / 2) ^ (-(r.toReal - 1) * (p₀ - 1))) *
            ∫⁻ y, g₁ y := by
          rw [← mul_assoc, ← mul_assoc, ← oRM (by positivity),
            ← oRM (by positivity)]
      _ = ofReal (p.toReal * (4 * piR)⁻¹ * (2 : ℝ) ^ (p₀ + (r.toReal - 1) * (p₀ - 1)) *
            t ^ (r.toReal - 2)) * ∫⁻ y, g₁ y := by
          congr 2
          rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
          have h2a : (2 : ℝ) ^ (-p₀) = ((2 : ℝ) ^ p₀)⁻¹ := Real.rpow_neg (by norm_num) p₀
          have h2b : (2 : ℝ) ^ (-(r.toReal - 1) * (p₀ - 1)) = ((2 : ℝ) ^ ((r.toReal - 1) * (p₀ - 1)))⁻¹ := by
            rw [show -(r.toReal - 1) * (p₀ - 1) = -((r.toReal - 1) * (p₀ - 1)) by ring,
              Real.rpow_neg (by norm_num)]
          have h2pow : (2 : ℝ) ^ (p₀ + (r.toReal - 1) * (p₀ - 1)) =
              ((2 : ℝ) ^ p₀) * ((2 : ℝ) ^ ((r.toReal - 1) * (p₀ - 1))) :=
            rRA (by norm_num) _ _
          have htpow : t ^ (p.toReal - 1) * t ^ (-p₀) * t ^ (-(r.toReal - 1) * (p₀ - 1)) =
              t ^ (r.toReal - 2) := by
            rw [← rRA ht, ← rRA ht]; congr 1; rw [hp_eq]; ring
          rw [h2a, h2b, div_inv_eq_mul, div_inv_eq_mul, h2pow, ← htpow]; ring
  set C₁ : ℝ := p.toReal * (4 * piR)⁻¹ * (2 : ℝ) ^ (p₀ + (r.toReal - 1) * (p₀ - 1))
  have hC₁_pos : 0 < C₁ := by positivity
  have hmeas_swap : Measurable (Function.uncurry fun (t : ℝ) (y : Sp d) =>
      ofReal (C₁ * t ^ (r.toReal - 2)) * (if ofReal (t / 2) < gn y then gn y else 0)) := by
    have hset : MeasurableSet {p : ℝ × Sp d | ofReal (p.1 / 2) < gn p.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (mFst.div_const 2)) (hgn_meas.comp mSnd)
    exact ((mC.mul (mFst.pow_const _)).ennreal_ofReal).mul
      ((hgn_meas.comp mSnd).ite hset mC)
  calc ∫⁻ t in Ioi (0 : ℝ), ofReal (p.toReal * t ^ (p.toReal - 1)) *
          (volume.prod volume) {z | ofReal t < Ti d gn z}
      ≤ ∫⁻ t in Ioi (0 : ℝ), ofReal (C₁ * t ^ (r.toReal - 2)) *
          ∫⁻ y : Sp d, (if ofReal (t / 2) < gn y then gn y else 0) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi ?_; exact aeA _ fun t ht => hpointwise t ht
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Sp d,
          ofReal (C₁ * t ^ (r.toReal - 2)) * (if ofReal (t / 2) < gn y then gn y else 0) := by
        refine lC fun t => ?_; exact (lCM _ (hgn_meas.ite (measurableSet_lt mC hgn_meas) mC)).symm
    _ = ∫⁻ y : Sp d, ∫⁻ t in Ioi (0 : ℝ),
          ofReal (C₁ * t ^ (r.toReal - 2)) * (if ofReal (t / 2) < gn y then gn y else 0) :=
        lIS hmeas_swap.aemeasurable
    _ ≤ ∫⁻ y : Sp d, ofReal K * gn y ^ r.toReal := by
        have hgn_fin : ∀ᵐ y : Sp d ∂volume, gn y ≠ ⊤ := by
          have hfin : ∫⁻ y : Sp d, gn y ^ r.toReal ≠ ⊤ := by rw [hgn_norm]; simp
          filter_upwards [ae_lt_top (hgn_meas.pow_const _) hfin] with y hy
          intro htop; rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hy; exact lt_irrefl _ hy
        refine lMA ?_
        filter_upwards [hgn_fin] with y hytop
        by_cases hy0 : gn y = 0
        · simp [hy0]
        set a : ℝ := (gn y).toReal
        have ha_pos : 0 < a := ENNReal.toReal_pos hy0 hytop; have hgy : gn y = ofReal a := (ENNReal.ofReal_toReal hytop).symm
        have hinner_eq : (∫⁻ t in Ioi (0 : ℝ), ofReal (C₁ * t ^ (r.toReal - 2)) * (if ofReal (t / 2) < gn y then gn y else 0)) =
            (∫⁻ t in Ioo (0 : ℝ) (2 * a), ofReal (C₁ * t ^ (r.toReal - 2))) * gn y := by
          have hm : Measurable (fun t : ℝ => ofReal (C₁ * t ^ (r.toReal - 2))) :=
            (mC.mul (measurable_id.pow_const _)).ennreal_ofReal
          rw [← lMC _ hm, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator mIoo]; refine lC fun t => ?_
          by_cases ht0 : 0 < t
          · rw [iM (show t ∈ Ioi 0 from ht0)]
            by_cases hta : t < 2 * a
            · have hlt : ofReal (t / 2) < gn y := by
                rw [hgy]; exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (by linarith)
              rw [iM (show t ∈ Ioo 0 (2 * a) from ⟨ht0, hta⟩), if_pos hlt]
            · have hge : ¬ofReal (t / 2) < gn y := by
                rw [hgy]; exact not_lt.mpr (oRL (by linarith))
              rw [iNM (show t ∉ Ioo 0 (2 * a) from fun h => hta h.2), if_neg hge, mul_zero]
          · rw [iNM (show t ∉ Ioi 0 from ht0), iNM (show t ∉ Ioo 0 (2 * a) from fun h => ht0 h.1)]
        rw [hinner_eq]
        have hint : IntegrableOn (fun t : ℝ => C₁ * t ^ (r.toReal - 2)) (Ioo 0 (2 * a)) volume :=
          (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * a) (by linarith : (-1 : ℝ) < r.toReal - 2)).1).mono_set
            Set.Ioo_subset_Ioc_self).const_mul C₁
        rw [← oRI hint (by
          filter_upwards [aeM mIoo] with t ht
          have ht0 : 0 ≤ t := ht.1.le; positivity),
          iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * a),
          integral_rpow (Or.inl (by linarith)),
          show r.toReal - 2 + 1 = r.toReal - 1 by ring,
          Real.zero_rpow (sub_pos.mpr hr_gt1).ne', sub_zero,
          rRM (by norm_num) ha_pos.le, hgy,
          ← oRM (by positivity), ENNReal.ofReal_rpow_of_nonneg ha_pos.le hr_pos.le,
          ← oRM hK_pos.le]
        refine le_of_eq (congrArg ofReal ?_)
        have ha_r : a ^ (r.toReal - 1) * a = a ^ r.toReal := by
          nth_rw 2 [← Real.rpow_one a]
          rw [← rRA ha_pos, sub_add_cancel]
        calc C₁ * ((2 : ℝ) ^ (r.toReal - 1) * a ^ (r.toReal - 1) / (r.toReal - 1)) * a
            = (C₁ * ((2 : ℝ) ^ (r.toReal - 1) / (r.toReal - 1))) * (a ^ (r.toReal - 1) * a) := by ring
          _ = K * a ^ r.toReal := by rw [ha_r]
    _ = ofReal K := by rw [lCM _ (hgn_meas.pow_const _), hgn_norm, mul_one]
lemma T_init_admissible_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T : ℝ} (hT : 0 < T)
    {p r : ℝ≥0∞} (hp1 : 1 ≤ p) (hr1 : 1 ≤ r)
    (hpr : (d : ℝ≥0∞) * r⁻¹ < (d + 2 : ℝ≥0∞) * p⁻¹ ∨ ((d : ℝ≥0∞) * r⁻¹ = (d + 2 : ℝ≥0∞) * p⁻¹ ∧ 1 < r)) :
    ∃ C : ℝ≥0, ∀ g : Sp d → ℝ≥0∞, Measurable g →
      ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p
        (volume.restrict (cylinder Ω T : Set (ST d))) ≤
      (C : ℝ≥0∞) * ennLp g r (volume.restrict (Ω : Set (Sp d))) := by
  have hQ_fin : (volume.restrict (cylinder Ω T : Set (ST d))) univ < ⊤ := by
    rw [mRA]; have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top; change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_fin oRT
  by_cases hr_top : r = ⊤
  · subst hr_top
    obtain ⟨C_hold, hC_hold⟩ := ennLp_le_ennLp_of_le hQ_fin hp1 le_top; refine ⟨C_hold, fun g hg => ?_⟩; have hg_ind : Measurable ((Ω : Set (Sp d)).indicator g) := hg.indicator Ω.isOpen.measurableSet
    calc ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p (volume.restrict (cylinder Ω T : Set (ST d)))
        ≤ (C_hold : ℝ≥0∞) * ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) ⊤
            (volume.restrict (cylinder Ω T : Set (ST d))) :=
          hC_hold _ (mTi hg_ind)
      _ ≤ (C_hold : ℝ≥0∞) * ennLp ((Ω : Set (Sp d)).indicator g) ⊤ volume := by
          gcongr
          rw [ennLp_top, ennLp_top]; exact essSup_le_of_ae_le _ (aeA _ fun z => T_init_le_essSup _ z)
      _ = (C_hold : ℝ≥0∞) * ennLp g ⊤ (volume.restrict (Ω : Set (Sp d))) := by rw [eLir g le_top volume Ω.isOpen.measurableSet]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_top : p ≠ ⊤ := by
    intro hpt; subst hpt; rw [ENNReal.inv_top, mul_zero] at hpr
    rcases hpr with hlt | ⟨heq, _⟩
    · exact not_lt_of_ge bot_le hlt
    · have h1 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have h2 : r⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr hr_top).ne'; exact mul_ne_zero h1 h2 heq
  rcases hpr with hsub | ⟨hcrit, hr_gt1⟩
  · -- Strictly subcritical: `d * r⁻¹ < (d + 2) * p⁻¹`
    by_cases hpr_le : p ≤ r
    · -- `p ≤ r`: Young with `m = 1` gives `L^r(Q)` bound, then finite-measure Hölder to `L^p(Q)`
      obtain ⟨C_hold, hC_hold⟩ := ennLp_le_ennLp_of_le hQ_fin hp1 hpr_le; have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hr1).ne' hr_top; refine ⟨C_hold * (ofReal (T ^ (1 / r.toReal))).toNNReal, fun g hg => ?_⟩; have hg_ind : Measurable ((Ω : Set (Sp d)).indicator g) := hg.indicator Ω.isOpen.measurableSet
      have hLr : ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) r
          (volume.restrict (cylinder Ω T : Set (ST d))) ≤
          ofReal (T ^ (1 / r.toReal)) * ennLp ((Ω : Set (Sp d)).indicator g) r volume := by
        calc ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) r
              (volume.restrict (cylinder Ω T : Set (ST d)))
            ≤ ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) r
                (volume.restrict ((univ : Set (Sp d)) ×ˢ Ioo 0 T)) :=
              ennLp_restrict_mono _ _ _ (Set.prod_mono (subset_univ _) subset_rfl)
          _ ≤ ofReal (T ^ (1 / r.toReal)) * ennLp ((Ω : Set (Sp d)).indicator g) r volume := by
              rw [eLnt _ hr_top, eLnt _ hr_top]; rw [← lintegral_indicator (MeasurableSet.univ.prod mIoo), mVP, lPS _ (((mTi hg_ind).pow_const _).indicator (MeasurableSet.univ.prod mIoo)).aemeasurable]
              have hslice : ∀ t : ℝ,
                  ∫⁻ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                    (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ r.toReal) (x, t) ≤
                  (Ioo 0 T).indicator (fun _ => ∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) t := by
                intro t
                by_cases ht : t ∈ Ioo 0 T
                · rw [iM ht]
                  have heq : ∀ x : Sp d,
                      ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                        (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ r.toReal) (x, t) =
                      (∫⁻ y : Sp d, ofReal (hk d t (x - y)) *
                        (Ω : Set (Sp d)).indicator g y) ^ r.toReal := fun x => by
                    rw [iM (show (x, t) ∈ univ ×ˢ Ioo 0 T from ⟨trivial, ht⟩)]; unfold Ti; rw [if_pos ht.1]
                  simp_rw [heq]
                  have hyoung := ycE (G := Sp d) (μ := volume)
                    (K := fun x => ofReal (hk d t x))
                    (F := (Ω : Set (Sp d)).indicator g)
                    (c_hk d t).measurable.ennreal_ofReal hg_ind
                    hr1 hr1 le_rfl (by simp)
                  rw [eLnt _ hr_top, eLnt _ ENNReal.one_ne_top, eLnt _ hr_top] at hyoung; simp only [ENNReal.toReal_one, eR1, div_one] at hyoung; obtain ⟨hint, hval⟩ := i_hk (d := d) ht.1
                  have hK1 : ∫⁻ u : Sp d, ofReal (hk d t u) = 1 := by rw [← oRI hint (aeA _ fun u => hk_nn d t u), hval, oR1]
                  rw [hK1, one_mul] at hyoung; have hpow := eRL hyoung hr_pos.le; rwa [← eRM2, ← eRM2, one_div_mul_cancel hr_pos.ne', eR1, eR1] at hpow
                · rw [iNM ht]
                  have heq : ∀ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                      (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ r.toReal) (x, t) = 0 := fun x =>
                    iNM (fun h => ht h.2) _
                  simp_rw [heq, lintegral_zero]; exact le_rfl
              calc (∫⁻ t : ℝ, ∫⁻ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ r.toReal) (x, t)) ^ (1 / r.toReal)
                  ≤ (∫⁻ t : ℝ, (Ioo 0 T).indicator (fun _ => ∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) t) ^ (1 / r.toReal) :=
                    eRL (lM hslice) (by positivity)
                _ = (ofReal T * ∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (1 / r.toReal) := by rw [lintegral_indicator_const mIoo, Real.volume_Ioo, sub_zero, mul_comm]
                _ = ofReal (T ^ (1 / r.toReal)) *
                      (∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (1 / r.toReal) := by
                    rw [eRM _ _ (by positivity),
                      ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity)]
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, mul_assoc, ← eLir g hr1 volume Ω.isOpen.measurableSet]; exact (hC_hold _ (mTi hg_ind)).trans (mul_le_mul' le_rfl hLr)
    · -- `r < p < ⊤` and `d * r⁻¹ < (d + 2) * p⁻¹`: spatial Young with `m` + integrate `t ∈ (0, T)`!
      push Not at hpr_le; have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hr1).ne' hr_top; have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hp1).ne' hp_top; have hr_lt_p : r.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hpr_le
      have hsub_real : (d : ℝ) * r.toReal⁻¹ < ((d : ℝ) + 2) * p.toReal⁻¹ := by
        have h1 := ENNReal.toReal_strict_mono (by
          exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, by simp⟩)
            (ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hp1).ne')) hsub
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by simp), ENNReal.toReal_natCast,
          ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
        exact h1
      set inv_m : ℝ := 1 - (r.toReal⁻¹ - p.toReal⁻¹)
      have hinv_m_pos : 0 < inv_m := by
        have h1 : r.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hr_top hr1)
        have h2 : 0 < p.toReal⁻¹ := inv_pos.mpr hp_pos; linarith
      have hinv_m_lt1 : inv_m < 1 := by
        have : p.toReal⁻¹ < r.toReal⁻¹ := (inv_lt_inv₀ hp_pos hr_pos).mpr hr_lt_p; linarith
      set m_r : ℝ := inv_m⁻¹
      have hm_gt1 : 1 < m_r := (one_lt_inv₀ hinv_m_pos).mpr hinv_m_lt1; have hm_pos : 0 < m_r := z1.trans hm_gt1
      set m : ℝ≥0∞ := ofReal m_r
      have hm1 : 1 ≤ m := by rw [← oR1]; exact oRL hm_gt1.le
      have hm_top : m ≠ ⊤ := ENNReal.ofReal_ne_top; have hm_toReal : m.toReal = m_r := tRoR hm_pos.le
      have hrel : p⁻¹ + 1 = r⁻¹ + m⁻¹ := by
        have hne1 : p ≠ 0 := (lt_of_lt_of_le z1 hp1).ne'; have hne2 : r ≠ 0 := (lt_of_lt_of_le z1 hr1).ne'; have hne3 : m ≠ 0 := (lt_of_lt_of_le z1 hm1).ne'; rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hne1), ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hne2), ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hne3), ← oR1, ← oRA tRN zero_le_one, ← oRA tRN tRN]; congr 1; rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, hm_toReal]; simp only [m_r, inv_inv, inv_m]; ring
      set α : ℝ := -(d : ℝ) / 2 * (r.toReal⁻¹ - p.toReal⁻¹) * p.toReal
      have hα_gt : -1 < α := by
        have h1 : (d : ℝ) / 2 * (r.toReal⁻¹ - p.toReal⁻¹) < p.toReal⁻¹ := by linarith
        have h2 := (mul_lt_mul_iff_left₀ hp_pos).mpr h1; rw [inv_mul_cancel₀ hp_pos.ne'] at h2; simp only [α]; linarith
      set c_space : ℝ := (m_r ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (m_r - 1))) ^ (p.toReal / m_r)
      have hc_space_pos : 0 < c_space := by positivity
      set K_time : ℝ := c_space * (T ^ (α + 1) / (α + 1))
      have hK_time_pos : 0 < K_time := by
        have : 0 < α + 1 := by linarith
        positivity
      refine ⟨(ofReal (K_time ^ (1 / p.toReal))).toNNReal, fun g hg => ?_⟩; have hg_ind : Measurable ((Ω : Set (Sp d)).indicator g) := hg.indicator Ω.isOpen.measurableSet; rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ← eLir g hr1 volume Ω.isOpen.measurableSet]
      calc ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p
            (volume.restrict (cylinder Ω T : Set (ST d)))
          ≤ ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p
              (volume.restrict ((univ : Set (Sp d)) ×ˢ Ioo 0 T)) :=
            ennLp_restrict_mono _ _ _ (Set.prod_mono (subset_univ _) subset_rfl)
        _ ≤ ofReal (K_time ^ (1 / p.toReal)) * ennLp ((Ω : Set (Sp d)).indicator g) r volume := by
            rw [eLnt _ hp_top, eLnt _ hr_top, ← lintegral_indicator (MeasurableSet.univ.prod mIoo), mVP, lPS _ (((mTi hg_ind).pow_const _).indicator (MeasurableSet.univ.prod mIoo)).aemeasurable]
            have hslice : ∀ t : ℝ,
                ∫⁻ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                  (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ p.toReal) (x, t) ≤
                (Ioo 0 T).indicator (fun t => ofReal (c_space * t ^ α)) t *
                  (∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (p.toReal / r.toReal) := by
              intro t
              by_cases ht : t ∈ Ioo 0 T
              · rw [iM ht]
                have heq : ∀ x : Sp d,
                    ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                      (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ p.toReal) (x, t) =
                    (∫⁻ y : Sp d, ofReal (hk d t (x - y)) *
                      (Ω : Set (Sp d)).indicator g y) ^ p.toReal := fun x => by
                  rw [iM (show (x, t) ∈ univ ×ˢ Ioo 0 T from ⟨trivial, ht⟩)]; unfold Ti; rw [if_pos ht.1]
                simp_rw [heq]
                have hyoung := ycE (G := Sp d) (μ := volume)
                  (K := fun x => ofReal (hk d t x))
                  (F := (Ω : Set (Sp d)).indicator g)
                  (c_hk d t).measurable.ennreal_ofReal hg_ind
                  hp1 hr1 hm1 hrel
                rw [eLnt _ hp_top, eLnt _ hm_top, eLnt _ hr_top, hm_toReal] at hyoung; have hpow := eRL hyoung hp_pos.le; rw [← eRM2, one_div_mul_cancel hp_pos.ne', eR1, eRM _ _ hp_pos.le, ← eRM2, ← eRM2, one_div_mul_eq_div, one_div_mul_eq_div] at hpow; refine hpow.trans (mul_le_mul' ?_ le_rfl); obtain ⟨hint, hval⟩ := integral_heatKernel_rpow (d := d) ht.1 hm_pos
                have hconv : (∫⁻ u : Sp d, ofReal (hk d t u) ^ m_r) =
                    ofReal (m_r ^ (-(d : ℝ) / 2) * (4 * piR * t) ^ (-(d : ℝ) / 2 * (m_r - 1))) := by
                  have h1 : ∀ u, ofReal (hk d t u) ^ m_r = ofReal (hk d t u ^ m_r) :=
                    fun u => ENNReal.ofReal_rpow_of_nonneg (hk_nn d t u) hm_pos.le
                  simp_rw [h1]; rw [← oRI hint (aeA _ fun u => rRN (hk_nn d t u) _), hval]
                have ht0 : 0 < t := ht.1
                rw [hconv, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
                refine le_of_eq (congrArg ofReal ?_)
                rw [rRM (by positivity) ht0.le, ← mul_assoc,
                  rRM (by positivity) (by positivity), ← rRMa ht0.le]
                congr 2
                have hm_sub : (m_r - 1) / m_r = r.toReal⁻¹ - p.toReal⁻¹ := by
                  have h1 : 1 - m_r⁻¹ = r.toReal⁻¹ - p.toReal⁻¹ := by simp only [m_r, inv_inv, inv_m]; ring
                  rw [← h1]; field_simp [hm_pos.ne']
                simp only [α]
                calc -(d : ℝ) / 2 * (m_r - 1) * (p.toReal / m_r)
                    = -(d : ℝ) / 2 * ((m_r - 1) / m_r) * p.toReal := by ring
                  _ = -(d : ℝ) / 2 * (r.toReal⁻¹ - p.toReal⁻¹) * p.toReal := by rw [hm_sub]
              · rw [iNM ht, zero_mul]
                have heq : ∀ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator
                    (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ p.toReal) (x, t) = 0 := fun x =>
                  iNM (fun h => ht h.2) _
                simp_rw [heq, lintegral_zero]; exact le_rfl
            have hmeas_t : Measurable (fun t : ℝ => (Ioo 0 T).indicator (fun t => ofReal (c_space * t ^ α)) t) :=
              ((mC.mul (measurable_id.pow_const _)).ennreal_ofReal).indicator mIoo
            have hint_t : IntegrableOn (fun t : ℝ => c_space * t ^ α) (Ioo 0 T) volume :=
              (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hα_gt).1).mono_set Set.Ioo_subset_Ioc_self).const_mul c_space
            have hK_eval : ∫⁻ t : ℝ, (Ioo 0 T).indicator (fun t => ofReal (c_space * t ^ α)) t =
                ofReal K_time := by
              rw [lintegral_indicator mIoo,
                ← oRI hint_t (by
                  filter_upwards [aeM mIoo] with t ht
                  have ht0 : 0 ≤ t := ht.1.le; positivity),
                iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hα_gt),
                Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
            calc (∫⁻ t : ℝ, ∫⁻ x : Sp d, ((univ : Set (Sp d)) ×ˢ Ioo 0 T).indicator (fun z => Ti d ((Ω : Set (Sp d)).indicator g) z ^ p.toReal) (x, t)) ^ (1 / p.toReal)
                ≤ (∫⁻ t : ℝ, (Ioo 0 T).indicator (fun t => ofReal (c_space * t ^ α)) t * (∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (p.toReal / r.toReal)) ^ (1 / p.toReal) :=
                  eRL (lM hslice) (by positivity)
              _ = (ofReal K_time *
                    (∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (p.toReal / r.toReal)) ^ (1 / p.toReal) := by
                  rw [lMC _ hmeas_t, hK_eval]
              _ = ofReal (K_time ^ (1 / p.toReal)) *
                    (∫⁻ y : Sp d, (Ω : Set (Sp d)).indicator g y ^ r.toReal) ^ (1 / r.toReal) := by
                  rw [eRM _ _ (by positivity),
                    ENNReal.ofReal_rpow_of_nonneg hK_time_pos.le (by positivity),
                    ← eRM2]
                  congr 2; field_simp [hp_pos.ne', hr_pos.ne']
  · -- Critical line: `d * r⁻¹ = (d + 2) * p⁻¹ ∧ 1 < r`
    obtain ⟨C, hC⟩ := T_init_critical_bound hd hr_gt1 hr_top hp_top hcrit; refine ⟨C, fun g hg => ?_⟩; have hg_ind : Measurable ((Ω : Set (Sp d)).indicator g) := hg.indicator Ω.isOpen.measurableSet
    calc ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p (volume.restrict (cylinder Ω T : Set (ST d)))
        ≤ ennLp (Ti d ((Ω : Set (Sp d)).indicator g)) p volume :=
          ennLp_restrict_le_univ _ _ volume _
      _ ≤ (C : ℝ≥0∞) * ennLp ((Ω : Set (Sp d)).indicator g) r volume := by simpa only [mVP] using hC _ hg_ind
      _ = (C : ℝ≥0∞) * ennLp g r (volume.restrict (Ω : Set (Sp d))) := by rw [eLir g hr1 volume Ω.isOpen.measurableSet]
lemma vpL (d : ℕ) :
    (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := by
  refine ⟨fun c => ?_⟩; have h1 : (fun w : ST d => c + w) = Prod.map (c.1 + ·) (c.2 + ·) := rfl; rw [h1, ← Measure.map_prod_map volume volume (measurable_const_add c.1) (measurable_const_add c.2), map_add_left_eq_self, map_add_left_eq_self]
lemma vpR (d : ℕ) :
    (volume.prod volume : Measure (ST d)).IsAddRightInvariant := by
  refine ⟨fun c => ?_⟩; have h1 : (fun w : ST d => w + c) = Prod.map (· + c.1) (· + c.2) := rfl; rw [h1, ← Measure.map_prod_map volume volume (measurable_add_const c.1) (measurable_add_const c.2), map_add_right_eq_self, map_add_right_eq_self]
lemma vpN (d : ℕ) :
    (volume.prod volume : Measure (ST d)).IsNegInvariant := by
  refine ⟨?_⟩; change Measure.map (fun w : ST d => -w) (volume.prod volume) = volume.prod volume; have h1 : (fun w : ST d => -w) = Prod.map (-·) (-·) := rfl; rw [h1, ← Measure.map_prod_map volume volume measurable_neg measurable_neg, Measure.map_neg_eq_self, Measure.map_neg_eq_self]
lemma T_force_weak_type {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) (hs_lt : s < ((d : ℝ) + 2) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ST d → ℝ≥0∞), Measurable F → ∀ lam : ℝ, 0 < lam →
      (volume.prod volume) {z : ST d | ofReal lam < Tf d F z} ≤
        ofReal (C * lam ^ (-(s⁻¹ - 2 / ((d : ℝ) + 2))⁻¹)) *
          (∫⁻ w : ST d, F w ^ s ∂(volume.prod volume)) ^ ((s⁻¹ - 2 / ((d : ℝ) + 2))⁻¹ / s) := by
  have : (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := vpL d; have : (volume.prod volume : Measure (ST d)).IsAddRightInvariant := vpR d; have : (volume.prod volume : Measure (ST d)).IsNegInvariant := vpN d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := z1.trans_le hs1
  have hinv_diff_pos : 0 < s⁻¹ - 2 / ((d : ℝ) + 2) := by
    have h1 : 2 / ((d : ℝ) + 2) < s⁻¹ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
      have := (mul_lt_mul_iff_left₀ (inv_pos.mpr hs_pos)).mpr hs_lt; rw [mul_inv_cancel₀ hs_pos.ne'] at this; linarith
    linarith
  set p_s : ℝ := (s⁻¹ - 2 / ((d : ℝ) + 2))⁻¹
  have hps_pos : 0 < p_s := inv_pos.mpr hinv_diff_pos
  have hexist_tail : ∃ c_tail : ℝ, 0 < c_tail ∧
      ∀ (F : ST d → ℝ≥0∞), Measurable F → ∀ R : ℝ, 0 < R → ∀ z : ST d,
        (∫⁻ w : ST d, (if R < z.2 - w.2 then ofReal (hk d (z.2 - w.2) (z.1 - w.1)) else 0) * F w ∂(volume.prod volume)) ≤
        ofReal (c_tail * R ^ (-((d : ℝ) + 2) / (2 * p_s))) *
          (∫⁻ w : ST d, F w ^ s ∂(volume.prod volume)) ^ (1 / s) := by
    by_cases hs1_eq : s = 1
    · subst hs1_eq
      refine ⟨(4 * piR) ^ (-(d : ℝ) / 2), by positivity, fun F hF R hR z => ?_⟩
      simp only [div_one, eR1]
      have hexp : -((d : ℝ) + 2) / (2 * p_s) = -(d : ℝ) / 2 := by
        simp only [p_s, inv_one]
        have h1 : 1 - 2 / ((d : ℝ) + 2) = (d : ℝ) / ((d : ℝ) + 2) := by field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
        rw [h1, inv_div]; field_simp [(by positivity : (d : ℝ) + 2 ≠ 0), hd_pos.ne']
      rw [hexp, ← rRM (by positivity) hR.le]
      calc ∫⁻ w : ST d, (if R < z.2 - w.2 then ofReal (hk d (z.2 - w.2) (z.1 - w.1)) else 0) * F w
              ∂(volume.prod volume)
          ≤ ∫⁻ w : ST d, ofReal ((4 * piR * R) ^ (-(d : ℝ) / 2)) * F w
              ∂(volume.prod volume) := by
            refine lM fun w => mul_le_mul' ?_ le_rfl
            split_ifs with hgt
            · have hpos : 0 < z.2 - w.2 := lt_trans hR hgt
              refine oRL ((heatKernel_le_peak hpos _).trans ?_)
              rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
                Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity))
            · exact bot_le
        _ = ofReal ((4 * piR * R) ^ (-(d : ℝ) / 2)) * ∫⁻ w : ST d, F w ∂(volume.prod volume) :=
            lCM _ hF
    · have hs_gt1 : 1 < s := lt_of_le_of_ne hs1 (Ne.symm hs1_eq)
      set s' : ℝ := s / (s - 1)
      have hconj : Real.HolderConjugate s s' := Real.holderConjugate_iff.mpr ⟨hs_gt1, by
        have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_gt1.ne'
        simp only [s']; field_simp [hne, hs_pos.ne']; ring⟩
      have hs'_pos : 0 < s' := hconj.symm.pos
      have hs'_gt : ((d : ℝ) + 2) / (d : ℝ) < s' := by
        have h1 : s'⁻¹ = 1 - s⁻¹ := by linarith [hconj.inv_add_inv_eq_one]
        have h2 : s'⁻¹ < (d : ℝ) / ((d : ℝ) + 2) := by
          rw [h1]
          have : 2 / ((d : ℝ) + 2) < s⁻¹ := by linarith
          have h3 : 1 - 2 / ((d : ℝ) + 2) = (d : ℝ) / ((d : ℝ) + 2) := by
            field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
          linarith
        rw [← inv_div] at h2
        exact (inv_lt_inv₀ hs'_pos (div_pos (by positivity) hd_pos)).mp h2
      have hβ_pos : 0 < (d : ℝ) / 2 * (s' - 1) - 1 := by
        have h1 : (d : ℝ) + 2 < s' * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hs'_gt; linarith
      set c_tail : ℝ := (s' ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (s' - 1)) / ((d : ℝ) / 2 * (s' - 1) - 1)) ^ (1 / s')
      refine ⟨c_tail, by positivity, fun F hF R hR z => ?_⟩
      let K_gt : ST d → ℝ≥0∞ := fun u => if R < u.2 then ofReal (hk d u.2 u.1) else 0
      have hK_gt_meas : Measurable K_gt :=
        (m_hk d).ennreal_ofReal.ite
          (isOpen_lt cC cSnd).measurableSet mC
      have hK_z : Measurable (fun w : ST d => K_gt (z - w)) :=
        hK_gt_meas.comp (mC.sub measurable_id)
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) hconj.symm
        hK_z.aemeasurable hF.aemeasurable
      refine hhold.trans (mul_le_mul' ?_ le_rfl)
      have hshift : ∫⁻ w : ST d, K_gt (z - w) ^ s' ∂(volume.prod volume) =
          ∫⁻ u : ST d, K_gt u ^ s' ∂(volume.prod volume) :=
        lintegral_sub_left_eq_self (fun u => K_gt u ^ s') z
      rw [hshift]
      have hpow_eq : (fun u : ST d => K_gt u ^ s') =
          fun u => if R < u.2 then ofReal (hk d u.2 u.1) ^ s' else 0 := by
        ext u; simp only [K_gt]; split_ifs <;> simp [ENNReal.zero_rpow_of_pos hs'_pos]
      rw [hpow_eq, lintegral_heatKernel_rpow_Ioi hd hR hs'_gt,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      refine le_of_eq (congrArg ofReal ?_)
      have hrearr : s' ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (s' - 1)) *
          (R ^ (1 - (d : ℝ) / 2 * (s' - 1)) / ((d : ℝ) / 2 * (s' - 1) - 1)) =
          (s' ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (s' - 1)) /
            ((d : ℝ) / 2 * (s' - 1) - 1)) * R ^ (1 - (d : ℝ) / 2 * (s' - 1)) := by ring
      rw [hrearr, rRM (by positivity) (by positivity), ← rRMa hR.le]
      congr 2
      have hinv_s' : s'⁻¹ = 1 - s⁻¹ := by linarith [hconj.inv_add_inv_eq_one]
      have h1 : (1 - (d : ℝ) / 2 * (s' - 1)) * (1 / s') = 1 - ((d : ℝ) + 2) / 2 * s⁻¹ := by
        have h2 : (s' - 1) / s' = s⁻¹ := by
          have : 1 - s'⁻¹ = s⁻¹ := by linarith
          rw [← this]; field_simp [hs'_pos.ne']
        calc (1 - (d : ℝ) / 2 * (s' - 1)) * (1 / s')
            = s'⁻¹ - (d : ℝ) / 2 * ((s' - 1) / s') := by ring
          _ = (1 - s⁻¹) - (d : ℝ) / 2 * s⁻¹ := by rw [hinv_s', h2]
          _ = 1 - ((d : ℝ) + 2) / 2 * s⁻¹ := by ring
      rw [h1]; have hps_inv : p_s⁻¹ = s⁻¹ - 2 / ((d : ℝ) + 2) := inv_inv _
      calc 1 - ((d : ℝ) + 2) / 2 * s⁻¹
          = -((d : ℝ) + 2) / 2 * (s⁻¹ - 2 / ((d : ℝ) + 2)) := by field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
        _ = -((d : ℝ) + 2) / 2 * p_s⁻¹ := by rw [hps_inv]
        _ = -((d : ℝ) + 2) / (2 * p_s) := by field_simp [hps_pos.ne']
  obtain ⟨c_tail, hc_tail_pos, htail_bound⟩ := hexist_tail
  set C_weak : ℝ := (2 : ℝ) ^ s * (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2))
  refine ⟨C_weak, by positivity, fun F hF lam hlam => ?_⟩
  set Is : ℝ≥0∞ := ∫⁻ w : ST d, F w ^ s ∂(volume.prod volume)
  by_cases hIs0 : Is = 0
  · have hFae : F =ᵐ[volume.prod volume] 0 := by
      have h := (lintegral_eq_zero_iff (hF.pow_const _)).mp hIs0
      filter_upwards [h] with w hw
      exact (ENNReal.rpow_eq_zero_iff.mp hw).elim And.left (fun h => absurd h.2 (not_lt_of_ge hs_pos.le))
    have hT0 : ∀ z, Tf d F z = 0 := by
      intro z; unfold Tf; refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).ennreal_ofReal.mul hF).aemeasurable
      · filter_upwards [hFae] with w hw; simp [hw]
    have hempty : {z : ST d | ofReal lam < Tf d F z} = ∅ := by ext z; simp [hT0 z]
    simp [hempty]
  by_cases hIstop : Is = ⊤
  · rw [hIstop, ENNReal.top_rpow_of_pos (div_pos hps_pos hs_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  set N : ℝ := Is.toReal ^ (1 / s)
  have hIs_pos : 0 < Is.toReal := ENNReal.toReal_pos hIs0 hIstop
  have hN_pos : 0 < N := by positivity
  have hIs_eq : Is = ofReal Is.toReal := (ENNReal.ofReal_toReal hIstop).symm
  have hIs_pow : Is ^ (1 / s) = ofReal N := by
    rw [hIs_eq, ENNReal.ofReal_rpow_of_nonneg hIs_pos.le (by positivity)]
  set R : ℝ := (2 * c_tail * N / lam) ^ (2 * p_s / ((d : ℝ) + 2))
  have hR_pos : 0 < R := by positivity
  let K_le : ST d → ℝ≥0∞ := fun u => if u.2 ≤ R then ofReal (hk d u.2 u.1) else 0; let K_gt : ST d → ℝ≥0∞ := fun u => if R < u.2 then ofReal (hk d u.2 u.1) else 0
  have hK_le_meas : Measurable K_le :=
    (m_hk d).ennreal_ofReal.ite
      (isClosed_le cSnd cC).measurableSet mC
  have hsplit_T : ∀ z, Tf d F z =
      (∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)) +
      (∫⁻ w, K_gt (z - w) * F w ∂(volume.prod volume)) := by
    intro z; unfold Tf
    have hpt : ∀ w, ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * F w =
        K_le (z - w) * F w + K_gt (z - w) * F w := fun w => by
      simp only [K_le, K_gt, Prod.fst_sub, Prod.snd_sub]
      by_cases hle : z.2 - w.2 ≤ R
      · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
      · rw [if_neg hle, if_pos (not_le.mp hle), zero_mul, zero_add]
    simp_rw [hpt]; exact lAL ((hK_le_meas.comp (mC.sub measurable_id)).mul hF) _
  have htail_le : ∀ z, (∫⁻ w, K_gt (z - w) * F w ∂(volume.prod volume)) ≤ ofReal (lam / 2) := by
    intro z; refine (htail_bound F hF R hR_pos z).trans ?_
    rw [hIs_pow, ← oRM (by positivity)]
    refine oRL (le_of_eq ?_); simp only [R]
    rw [← rRMa (by positivity),
      show 2 * p_s / ((d : ℝ) + 2) * (-((d : ℝ) + 2) / (2 * p_s)) = -1 by
        field_simp [hps_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)],
      Real.rpow_neg_one, inv_div]
    field_simp [hc_tail_pos.ne', hN_pos.ne', hlam.ne']
  have hsub : {z : ST d | ofReal lam < Tf d F z} ⊆
      {z : ST d | ofReal (lam / 2) < ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)} := by
    intro z hz
    by_contra hle
    change ¬ofReal (lam / 2) < _ at hle; rw [not_lt] at hle
    have hsum_le : Tf d F z ≤ ofReal lam := by
      rw [hsplit_T z]
      calc (∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)) + (∫⁻ w, K_gt (z - w) * F w ∂(volume.prod volume))
          ≤ ofReal (lam / 2) + ofReal (lam / 2) := add_le_add hle (htail_le z)
        _ = ofReal lam := by rw [← oRA (by positivity) (by positivity)]; ring_nf
    exact not_lt_of_ge hsum_le hz
  have hK_le_L1 : ∫⁻ u : ST d, K_le u ∂(volume.prod volume) = ofReal R := by
    rw [lPS _ hK_le_meas.aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ x : Sp d, K_le (x, t) = (Ioc 0 R).indicator (fun _ => 1) t := by
      intro t
      by_cases ht : t ∈ Ioc 0 R
      · rw [iM ht]
        have heq : ∀ x : Sp d, K_le (x, t) = ofReal (hk d t x) := fun x => if_pos ht.2; simp_rw [heq]; obtain ⟨hint, hval⟩ := i_hk (d := d) ht.1; rw [← oRI hint (aeA _ fun x => hk_nn d t x), hval, oR1]
      · rw [iNM ht]
        have heq : ∀ x : Sp d, K_le (x, t) = 0 := fun x => by
          simp only [K_le]
          by_cases hle : t ≤ R
          · have hnonpos : t ≤ 0 := by
              by_contra hpos; push Not at hpos; exact ht ⟨hpos, hle⟩
            rw [if_pos hle, hk_np hnonpos, oR0]
          · exact if_neg hle
        simp_rw [heq]; exact lintegral_zero
    simp_rw [hinner, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero, one_mul]
  set sE : ℝ≥0∞ := ofReal s
  have hsE1 : 1 ≤ sE := by rw [← oR1]; exact oRL hs1
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top; have hsE_toReal : sE.toReal = s := tRoR hs_pos.le
  have hyoung := ycE (G := ST d) (μ := volume.prod volume)
    hK_le_meas hF hsE1 hsE1 le_rfl (by simp)
  rw [eLnt _ hsE_top, eLnt _ ENNReal.one_ne_top, eLnt _ hsE_top, hsE_toReal, ENNReal.toReal_one, div_one] at hyoung; simp only [eR1] at hyoung; rw [hK_le_L1] at hyoung
  have hyoung_s : ∫⁻ z : ST d, (∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)) ^ s ∂(volume.prod volume) ≤
      ofReal (R ^ s) * Is := by
    have hpow := eRL hyoung hs_pos.le; rw [← eRM2, one_div_mul_cancel hs_pos.ne', eR1, eRM _ _ hs_pos.le, ← eRM2, one_div_mul_cancel hs_pos.ne', eR1, ENNReal.ofReal_rpow_of_nonneg hR_pos.le hs_pos.le] at hpow; exact hpow
  have hmeas_conv : Measurable (fun z : ST d => ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)) :=
    ((hK_le_meas.comp (mFst.sub mSnd)).mul (hF.comp mSnd)).lintegral_prod_right'
  have hS_meas : MeasurableSet {z : ST d | ofReal (lam / 2) < ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)} :=
    measurableSet_lt mC hmeas_conv
  have hcheb : ofReal ((lam / 2) ^ s) *
      (volume.prod volume) {z : ST d | ofReal (lam / 2) < ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)} ≤
      ofReal (R ^ s) * Is := by
    rw [← lintegral_indicator_const hS_meas]; refine (lM fun z => ?_).trans hyoung_s
    by_cases hz : z ∈ {z : ST d | ofReal (lam / 2) < ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)}
    · rw [iM hz, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le]
      exact eRL (show ofReal (lam / 2) ≤ _ from hz.le) hs_pos.le
    · rw [iNM hz]; exact bot_le
  have hlam_s_ne0 : ofReal ((lam / 2) ^ s) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  calc (volume.prod volume) {z : ST d | ofReal lam < Tf d F z}
      ≤ (volume.prod volume) {z : ST d | ofReal (lam / 2) < ∫⁻ w, K_le (z - w) * F w ∂(volume.prod volume)} :=
        measure_mono hsub
    _ ≤ (ofReal (R ^ s) * Is) / ofReal ((lam / 2) ^ s) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hlam_s_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    _ = ofReal (C_weak * lam ^ (-p_s)) * Is ^ (p_s / s) := by
        rw [hIs_eq, ← oRM (by positivity),
          ← ENNReal.ofReal_div_of_pos (by positivity : 0 < (lam / 2) ^ s),
          ENNReal.ofReal_rpow_of_nonneg hIs_pos.le (by positivity),
          ← oRM (by positivity)]
        congr 1
        have hNs : N ^ s = Is.toReal := by simp only [N]; rw [← rRMa hIs_pos.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
        have hNp : N ^ p_s = Is.toReal ^ (p_s / s) := by simp only [N]; rw [← rRMa hIs_pos.le, one_div_mul_eq_div]
        have hexp_tot : s + 2 * s * p_s / ((d : ℝ) + 2) = p_s := by
          have hps_inv : p_s⁻¹ = s⁻¹ - 2 / ((d : ℝ) + 2) := inv_inv _
          have h1 : 1 / p_s + 2 / ((d : ℝ) + 2) = 1 / s := by rw [one_div, one_div, hps_inv]; ring
          have h2 := congrArg (fun x => s * p_s * x) h1
          field_simp [hs_pos.ne', hps_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)] at h2 ⊢
          linarith
        have hR_s : R ^ s = (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2)) *
            (N / lam) ^ (2 * s * p_s / ((d : ℝ) + 2)) := by
          simp only [R]
          rw [← rRMa (by positivity),
            show 2 * p_s / ((d : ℝ) + 2) * s = 2 * s * p_s / ((d : ℝ) + 2) by ring,
            mul_div_assoc, rRM (by positivity) (by positivity)]
        rw [hR_s, ← hNp, ← hNs, Real.div_rpow hlam.le (by norm_num : (0 : ℝ) ≤ 2),
          show C_weak = (2 : ℝ) ^ s * (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2)) from rfl,
          Real.rpow_neg hlam.le,
          show (N / lam) ^ (2 * s * p_s / ((d : ℝ) + 2)) =
            N ^ (2 * s * p_s / ((d : ℝ) + 2)) / lam ^ (2 * s * p_s / ((d : ℝ) + 2)) from
            Real.div_rpow hN_pos.le hlam.le _]
        have hNcomb : N ^ (2 * s * p_s / ((d : ℝ) + 2)) * N ^ s = N ^ p_s := by rw [← rRA hN_pos, add_comm, hexp_tot]
        have hLcomb : lam ^ (2 * s * p_s / ((d : ℝ) + 2)) * lam ^ s = lam ^ p_s := by rw [← rRA hlam, add_comm, hexp_tot]
        calc (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2)) *
              (N ^ (2 * s * p_s / ((d : ℝ) + 2)) / lam ^ (2 * s * p_s / ((d : ℝ) + 2))) * N ^ s /
              (lam ^ s / (2 : ℝ) ^ s)
            = (2 : ℝ) ^ s * (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2)) *
              (lam ^ (2 * s * p_s / ((d : ℝ) + 2)) * lam ^ s)⁻¹ *
              (N ^ (2 * s * p_s / ((d : ℝ) + 2)) * N ^ s) := by
              field_simp [(rRP hlam _).ne', (rRP (by norm_num : (0 : ℝ) < 2) _).ne']
          _ = (2 : ℝ) ^ s * (2 * c_tail) ^ (2 * s * p_s / ((d : ℝ) + 2)) * (lam ^ p_s)⁻¹ * N ^ p_s := by rw [hLcomb, hNcomb]
lemma T_force_critical_bound {d : ℕ} (hd : 1 ≤ d) {p q : ℝ≥0∞}
    (hq1 : 1 < q) (hp_top : p ≠ ⊤)
    (hcrit : q⁻¹ = p⁻¹ + 2 / (d + 2 : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ F : ST d → ℝ≥0∞, Measurable F →
      ennLp (Tf d F) p (volume.prod volume) ≤ (C : ℝ≥0∞) * ennLp F q (volume.prod volume) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_top : q ≠ ⊤ := by
    intro hqt; subst hqt; rw [ENNReal.inv_top] at hcrit
    have hpos : (0 : ℝ≥0∞) < 2 / (d + 2 : ℝ≥0∞) :=
      ENNReal.div_pos (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, by simp⟩)
    exact (lt_of_lt_of_le hpos le_add_self).ne hcrit
  have hp0 : p ≠ 0 := by
    intro hpz; subst hpz; rw [ENNReal.inv_zero, top_add] at hcrit; exact ENNReal.inv_ne_top.mpr (z1.trans hq1).ne' hcrit
  have hq_gt1 : 1 < q.toReal := by
    have := ENNReal.toReal_strict_mono hq_top hq1; simpa using this
  have hq_pos : 0 < q.toReal := z1.trans hq_gt1; have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hrel_real : q.toReal⁻¹ = p.toReal⁻¹ + 2 / ((d : ℝ) + 2) := by
    have h := congrArg ENNReal.toReal hcrit
    have hd2_ne : (d + 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, by simp⟩
    have hdiv_ne : (2 : ℝ≥0∞) / (d + 2 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (by simp) (by positivity)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) hdiv_ne, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by simp),
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h
    exact h
  have hq_lt_max : q.toReal < ((d : ℝ) + 2) / 2 := by
    have h1 : 2 / ((d : ℝ) + 2) < q.toReal⁻¹ := by linarith [inv_pos.mpr hp_pos]
    have h2 := (inv_lt_inv₀ (inv_pos.mpr hq_pos) (div_pos (by norm_num) (by positivity))).mpr h1
    rwa [inv_inv, inv_div] at h2
  set s₁ : ℝ := (q.toReal + ((d : ℝ) + 2) / 2) / 2
  have hq_lt_s1 : q.toReal < s₁ := by simp only [s₁]; linarith
  have hs1_lt_max : s₁ < ((d : ℝ) + 2) / 2 := by simp only [s₁]; linarith
  have hs1_gt1 : 1 < s₁ := hq_gt1.trans hq_lt_s1; have hs1_pos : 0 < s₁ := z1.trans hs1_gt1
  obtain ⟨C₀, hC₀_pos, hweak₀⟩ := T_force_weak_type hd (s := 1) le_rfl (by linarith)
  obtain ⟨C₁, hC₁_pos, hweak₁⟩ := T_force_weak_type hd (s := s₁) hs1_gt1.le hs1_lt_max
  set p₀ : ℝ := ((1 : ℝ)⁻¹ - 2 / ((d : ℝ) + 2))⁻¹
  set p₁ : ℝ := (s₁⁻¹ - 2 / ((d : ℝ) + 2))⁻¹
  have hp₀_eq : p₀ = ((d : ℝ) + 2) / (d : ℝ) := by
    simp only [p₀, inv_one]
    have h1 : 1 - 2 / ((d : ℝ) + 2) = (d : ℝ) / ((d : ℝ) + 2) := by
      field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
    rw [h1, inv_div]
  have hp₀_gt1 : 1 < p₀ := by rw [hp₀_eq]; exact (one_lt_div hd_pos).mpr (by linarith)
  have hp₀_pos : 0 < p₀ := z1.trans hp₀_gt1
  have hp₀_lt_p : p₀ < p.toReal := by
    have h1 : p.toReal⁻¹ < p₀⁻¹ := by
      simp only [p₀, inv_inv, inv_one]; have : q.toReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1; linarith
    exact (inv_lt_inv₀ hp_pos hp₀_pos).mp h1
  have hp₁_pos : 0 < p₁ := by
    simp only [p₁]; refine inv_pos.mpr ?_
    have : 2 / ((d : ℝ) + 2) < s₁⁻¹ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (mul_lt_mul_iff_left₀ (inv_pos.mpr hs1_pos)).mpr hs1_lt_max; rw [mul_inv_cancel₀ hs1_pos.ne'] at this; linarith
    linarith
  have hp_lt_p1 : p.toReal < p₁ := by
    have h1 : p₁⁻¹ < p.toReal⁻¹ := by
      simp only [p₁, inv_inv]; have : s₁⁻¹ < q.toReal⁻¹ := (inv_lt_inv₀ hs1_pos hq_pos).mpr hq_lt_s1; linarith
    exact (inv_lt_inv₀ hp₁_pos hp_pos).mp h1
  have hs1_lt_p1 : s₁ < p₁ := by
    have h1 : p₁⁻¹ < s₁⁻¹ := by simp only [p₁, inv_inv]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
    exact (inv_lt_inv₀ hp₁_pos hs1_pos).mp h1
  set E₁ : ℝ := p.toReal / p₀ - 2
  set E₂ : ℝ := -(p.toReal / q.toReal) * (s₁ - q.toReal) - 1
  have hE1_gt : -1 < E₁ := by
    have : 1 < p.toReal / p₀ := (one_lt_div hp₀_pos).mpr hp₀_lt_p; simp only [E₁]; linarith
  have hE2_lt : E₂ < -1 := by
    have : 0 < (p.toReal / q.toReal) * (s₁ - q.toReal) := mul_pos (div_pos hp_pos hq_pos) (sub_pos.mpr hq_lt_s1); simp only [E₂]; linarith
  have hE1_add : E₁ + 1 = p.toReal / q.toReal * (q.toReal - 1) := by
    have h1 : p₀⁻¹ = 1 - 2 / ((d : ℝ) + 2) := by simp only [p₀, inv_inv, inv_one]
    have h2 : p₀⁻¹ - p.toReal⁻¹ = 1 - q.toReal⁻¹ := by linarith
    have h3 := congrArg (fun x => p.toReal * x) h2; simp only [E₁]; field_simp [hp₀_pos.ne', hq_pos.ne', hp_pos.ne'] at h3 ⊢; linarith
  set K₁ : ℝ := p.toReal * C₀ * (2 : ℝ) ^ p₀ / (E₁ + 1)
  set K₂ : ℝ := p.toReal * C₁ * (2 : ℝ) ^ p₁ / (-(E₂ + 1))
  set K : ℝ := K₁ + K₂
  have hK₁_pos : 0 < K₁ := by
    have hE1p : 0 < E₁ + 1 := by linarith
    exact div_pos (by positivity) hE1p
  have hK₂_pos : 0 < K₂ := by
    have hE2p : 0 < -(E₂ + 1) := by linarith
    exact div_pos (by positivity) hE2p
  have hK_pos : 0 < K := add_pos hK₁_pos hK₂_pos; refine ⟨(ofReal (K ^ (1 / p.toReal))).toNNReal, fun F hF => ?_⟩; rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, eLnt _ hp_top, eLnt _ hq_top]
  set Iq : ℝ≥0∞ := ∫⁻ w : ST d, F w ^ q.toReal ∂(volume.prod volume)
  by_cases hIq0 : Iq = 0
  · have hFae : F =ᵐ[volume.prod volume] 0 := by
      have h := (lintegral_eq_zero_iff (hF.pow_const _)).mp hIq0
      filter_upwards [h] with w hw
      exact (ENNReal.rpow_eq_zero_iff.mp hw).elim And.left (fun h => absurd h.2 (not_lt_of_ge hq_pos.le))
    have hT0 : ∀ z, Tf d F z = 0 := by
      intro z; unfold Tf; refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).ennreal_ofReal.mul hF).aemeasurable
      · filter_upwards [hFae] with w hw; simp [hw]
    simp [hT0, ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)]
  by_cases hIqtop : Iq = ⊤
  · rw [hIqtop, ENNReal.top_rpow_of_pos (div_pos z1 hq_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  set N : ℝ≥0∞ := Iq ^ (1 / q.toReal)
  have hN0 : N ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIq0) hIqtop).ne'
  have hNtop : N ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIqtop
  let Fn : ST d → ℝ≥0∞ := fun w => N⁻¹ * F w; have hFn_meas : Measurable Fn := mC.mul hF
  have hFn_norm : ∫⁻ w : ST d, Fn w ^ q.toReal ∂(volume.prod volume) = 1 := by
    simp only [Fn, eRM _ _ hq_pos.le]; rw [lCM _ (hF.pow_const _)]; change (N⁻¹) ^ q.toReal * Iq = 1; rw [ENNReal.inv_rpow, ← eRM2, one_div_mul_cancel hq_pos.ne', eR1, ENNReal.inv_mul_cancel hIq0 hIqtop]
  have hT_scale : ∀ z, Tf d F z = N * Tf d Fn z := by
    intro z; unfold Tf
    have hEq : ∀ w, ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * F w =
        N * (ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * Fn w) := fun w => by
      simp only [Fn]; rw [← mul_assoc, mul_comm N, mul_assoc, ← mul_assoc N N⁻¹, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]
    simp_rw [hEq]; exact lCM _ (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).ennreal_ofReal.mul hFn_meas)
  suffices hnorm_bound : ∫⁻ z : ST d, Tf d Fn z ^ p.toReal ∂(volume.prod volume) ≤ ofReal K by
    calc (∫⁻ z : ST d, Tf d F z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal)
        = (∫⁻ z : ST d, (N * Tf d Fn z) ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by simp_rw [hT_scale]
      _ = (N ^ p.toReal * ∫⁻ z : ST d, Tf d Fn z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by
          congr 1; simp_rw [eRM _ _ hp_pos.le]; exact lCM _ ((mTf hFn_meas).pow_const _)
      _ = N * (∫⁻ z : ST d, Tf d Fn z ^ p.toReal ∂(volume.prod volume)) ^ (1 / p.toReal) := by
          rw [eRM _ _ (by positivity), ← eRM2,
            mul_one_div_cancel hp_pos.ne', eR1]
      _ ≤ N * (ofReal K) ^ (1 / p.toReal) := mul_le_mul' le_rfl (eRL hnorm_bound (by positivity))
      _ = ofReal (K ^ (1 / p.toReal)) * N := by
          rw [ENNReal.ofReal_rpow_of_nonneg hK_pos.le (by positivity), mul_comm]
  rw [lintegral_rpow_eq_layercake (mTf hFn_meas) hp_pos]
  set A₁ : ℝ := p.toReal * C₀ * (2 : ℝ) ^ p₀
  set A₂ : ℝ := p.toReal * C₁ * (2 : ℝ) ^ p₁
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hpt_lam : ∀ lam : ℝ, 0 < lam →
      ofReal (p.toReal * lam ^ (p.toReal - 1)) *
        (volume.prod volume) {z : ST d | ofReal lam < Tf d Fn z} ≤
      ofReal (A₁ * lam ^ E₁) *
        (∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) +
      ofReal (A₂ * lam ^ E₂) *
        (∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁)
          ∂(volume.prod volume)) := by
    intro lam hlam
    set γ : ℝ := lam ^ (p.toReal / q.toReal)
    have hγ_pos : 0 < γ := by positivity
    let F₁ : ST d → ℝ≥0∞ := fun w => if ofReal γ < Fn w then Fn w else 0; let F₂ : ST d → ℝ≥0∞ := fun w => if ofReal γ < Fn w then 0 else Fn w; have hF₁_meas : Measurable F₁ := hFn_meas.ite (measurableSet_lt mC hFn_meas) mC; have hF₂_meas : Measurable F₂ := mC.ite (measurableSet_lt mC hFn_meas) hFn_meas
    have hsplit : ∀ z, Tf d Fn z = Tf d F₁ z + Tf d F₂ z := by
      intro z; unfold Tf
      have hsum : ∀ w, ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * Fn w =
          ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * F₁ w +
          ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * F₂ w := fun w => by
        simp only [F₁, F₂]; split_ifs <;> simp
      simp_rw [hsum]; exact lAL (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).ennreal_ofReal.mul hF₁_meas) _
    have hsub : {z : ST d | ofReal lam < Tf d Fn z} ⊆
        {z | ofReal (lam / 2) < Tf d F₁ z} ∪
        {z | ofReal (lam / 2) < Tf d F₂ z} := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hle : Tf d Fn z ≤ ofReal lam := by
        rw [hsplit z]
        calc Tf d F₁ z + Tf d F₂ z
            ≤ ofReal (lam / 2) + ofReal (lam / 2) := add_le_add hnot.1 hnot.2
          _ = ofReal lam := by rw [← oRA (by positivity) (by positivity)]; ring_nf
      exact not_lt_of_ge hle hz
    have hmeas_union := (measure_mono (μ := volume.prod volume) hsub).trans
      (measure_union_le (μ := volume.prod volume) _ _)
    refine (mul_le_mul' le_rfl hmeas_union).trans ?_; rw [mul_add]; refine add_le_add ?_ ?_
    · -- Term 1 (`F₁` via weak-type `(1, p₀)`)
      have hw0 := hweak₀ F₁ hF₁_meas (lam / 2) (by positivity)
      simp only [div_one, eR1] at hw0
      have hF₁_L1 : ∫⁻ w : ST d, F₁ w ∂(volume.prod volume) ≤ ofReal (γ ^ (1 - q.toReal)) := by
        have hpt : ∀ w, F₁ w ≤ ofReal (γ ^ (1 - q.toReal)) * Fn w ^ q.toReal := by
          intro w; simp only [F₁]
          split_ifs with hw
          · have h1 : ofReal (γ ^ (q.toReal - 1)) ≤ Fn w ^ (q.toReal - 1) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg hγ_pos.le (sub_nonneg.mpr hq_gt1.le)]; exact eRL hw.le (sub_nonneg.mpr hq_gt1.le)
            have h2 : ofReal (γ ^ (1 - q.toReal)) * ofReal (γ ^ (q.toReal - 1)) = 1 := by
              rw [← oRM (by positivity), ← rRA hγ_pos,
                show 1 - q.toReal + (q.toReal - 1) = 0 by ring, Real.rpow_zero, oR1]
            calc Fn w = 1 * Fn w := (one_mul _).symm
              _ = (ofReal (γ ^ (1 - q.toReal)) * ofReal (γ ^ (q.toReal - 1))) * Fn w := by rw [h2]
              _ = ofReal (γ ^ (1 - q.toReal)) * (ofReal (γ ^ (q.toReal - 1)) * Fn w) :=
                  mul_assoc _ _ _
              _ ≤ ofReal (γ ^ (1 - q.toReal)) * (Fn w ^ (q.toReal - 1) * Fn w) :=
                  mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
              _ = ofReal (γ ^ (1 - q.toReal)) * Fn w ^ q.toReal := by
                  congr 1; nth_rw 2 [← eR1 (Fn w)]; rw [← erap _ (sub_pos.mpr hq_gt1) z1, sub_add_cancel]
          · exact bot_le
        calc ∫⁻ w, F₁ w ∂(volume.prod volume)
            ≤ ∫⁻ w, ofReal (γ ^ (1 - q.toReal)) * Fn w ^ q.toReal ∂(volume.prod volume) := lM hpt
          _ = ofReal (γ ^ (1 - q.toReal)) * ∫⁻ w, Fn w ^ q.toReal ∂(volume.prod volume) :=
              lCM _ (hFn_meas.pow_const _)
          _ = ofReal (γ ^ (1 - q.toReal)) := by rw [hFn_norm, mul_one]
      have hF₁_pow : (∫⁻ w, F₁ w ∂(volume.prod volume)) ^ p₀ ≤
          ofReal (γ ^ ((1 - q.toReal) * (p₀ - 1))) * ∫⁻ w, F₁ w ∂(volume.prod volume) := by
        have hs : (∫⁻ w, F₁ w ∂(volume.prod volume)) ^ p₀ =
            (∫⁻ w, F₁ w ∂(volume.prod volume)) ^ (p₀ - 1) * ∫⁻ w, F₁ w ∂(volume.prod volume) := by
          nth_rw 3 [← eR1 (∫⁻ w, F₁ w ∂(volume.prod volume))]
          rw [← erap _ (sub_pos.mpr hp₀_gt1) z1, sub_add_cancel]
        rw [hs]; refine mul_le_mul' ?_ le_rfl
        calc (∫⁻ w, F₁ w ∂(volume.prod volume)) ^ (p₀ - 1)
            ≤ (ofReal (γ ^ (1 - q.toReal))) ^ (p₀ - 1) :=
              eRL hF₁_L1 (sub_nonneg.mpr hp₀_gt1.le)
          _ = ofReal (γ ^ ((1 - q.toReal) * (p₀ - 1))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp₀_gt1.le),
                ← rRMa hγ_pos.le]
      calc ofReal (p.toReal * lam ^ (p.toReal - 1)) *
              (volume.prod volume) {z | ofReal (lam / 2) < Tf d F₁ z}
          ≤ ofReal (p.toReal * lam ^ (p.toReal - 1)) *
              (ofReal (C₀ * (lam / 2) ^ (-p₀)) * (ofReal (γ ^ ((1 - q.toReal) * (p₀ - 1))) * ∫⁻ w, F₁ w ∂(volume.prod volume))) :=
            mul_le_mul' le_rfl (hw0.trans (mul_le_mul' le_rfl hF₁_pow))
        _ = ofReal (p.toReal * lam ^ (p.toReal - 1) * (C₀ * (lam / 2) ^ (-p₀)) *
              γ ^ ((1 - q.toReal) * (p₀ - 1))) * ∫⁻ w, F₁ w ∂(volume.prod volume) := by
            rw [← mul_assoc, ← mul_assoc, ← oRM (by positivity),
              ← oRM (by positivity)]
        _ = ofReal (A₁ * lam ^ E₁) * ∫⁻ w, F₁ w ∂(volume.prod volume) := by
            congr 2; simp only [γ, A₁]
            rw [← rRMa hlam.le, Real.div_rpow hlam.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
            have hexp1 : (p.toReal - 1) + (-p₀) + p.toReal / q.toReal * ((1 - q.toReal) * (p₀ - 1)) = E₁ := by
              have h1 : p.toReal / q.toReal * (1 - q.toReal) = 1 - p.toReal / p₀ := by
                have hp0i : p₀⁻¹ = 1 - 2 / ((d : ℝ) + 2) := by simp only [p₀, inv_inv, inv_one]
                have h2 : q.toReal⁻¹ - 1 = p.toReal⁻¹ - p₀⁻¹ := by linarith
                have h3 := congrArg (fun x => p.toReal * x) h2; field_simp [hq_pos.ne', hp_pos.ne', hp₀_pos.ne'] at h3 ⊢; linarith
              simp only [E₁]
              calc (p.toReal - 1) + (-p₀) + p.toReal / q.toReal * ((1 - q.toReal) * (p₀ - 1))
                  = (p.toReal - 1) + (-p₀) + (p.toReal / q.toReal * (1 - q.toReal)) * (p₀ - 1) := by ring
                _ = (p.toReal - 1) + (-p₀) + (1 - p.toReal / p₀) * (p₀ - 1) := by rw [h1]
                _ = p.toReal / p₀ - 2 := by field_simp [hp₀_pos.ne']; ring
            calc p.toReal * lam ^ (p.toReal - 1) * (C₀ * (lam ^ (-p₀) * (2 : ℝ) ^ p₀)) *
                  lam ^ (p.toReal / q.toReal * ((1 - q.toReal) * (p₀ - 1)))
                = p.toReal * C₀ * (2 : ℝ) ^ p₀ *
                  (lam ^ (p.toReal - 1) * lam ^ (-p₀) * lam ^ (p.toReal / q.toReal * ((1 - q.toReal) * (p₀ - 1)))) := by ring
              _ = p.toReal * C₀ * (2 : ℝ) ^ p₀ * lam ^ E₁ := by rw [← rRA hlam, ← rRA hlam, hexp1]
    · -- Term 2 (`F₂` via weak-type `(s₁, p₁)`)
      have hw1 := hweak₁ F₂ hF₂_meas (lam / 2) (by positivity)
      have hF₂_pow_eq : (fun w => F₂ w ^ s₁) = fun w => if ofReal γ < Fn w then 0 else Fn w ^ s₁ := by ext w; simp only [F₂]; split_ifs <;> simp [ENNReal.zero_rpow_of_pos hs1_pos]
      have hF₂_Ls : ∫⁻ w : ST d, F₂ w ^ s₁ ∂(volume.prod volume) ≤ ofReal (γ ^ (s₁ - q.toReal)) := by
        have hpt : ∀ w, F₂ w ^ s₁ ≤ ofReal (γ ^ (s₁ - q.toReal)) * Fn w ^ q.toReal := by
          intro w; simp only [F₂]
          split_ifs with hw
          · simp [ENNReal.zero_rpow_of_pos hs1_pos]
          · have hle : Fn w ≤ ofReal γ := not_lt.mp hw
            have h1 : Fn w ^ (s₁ - q.toReal) ≤ ofReal (γ ^ (s₁ - q.toReal)) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg hγ_pos.le (sub_nonneg.mpr hq_lt_s1.le)]; exact eRL hle (sub_nonneg.mpr hq_lt_s1.le)
            calc Fn w ^ s₁ = Fn w ^ ((s₁ - q.toReal) + q.toReal) := by congr 1; ring
              _ = Fn w ^ (s₁ - q.toReal) * Fn w ^ q.toReal :=
                  erap _ (sub_pos.mpr hq_lt_s1) hq_pos
              _ ≤ ofReal (γ ^ (s₁ - q.toReal)) * Fn w ^ q.toReal := mul_le_mul' h1 le_rfl
        calc ∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume)
            ≤ ∫⁻ w, ofReal (γ ^ (s₁ - q.toReal)) * Fn w ^ q.toReal ∂(volume.prod volume) := lM hpt
          _ = ofReal (γ ^ (s₁ - q.toReal)) * ∫⁻ w, Fn w ^ q.toReal ∂(volume.prod volume) :=
              lCM _ (hFn_meas.pow_const _)
          _ = ofReal (γ ^ (s₁ - q.toReal)) := by rw [hFn_norm, mul_one]
      have hrat_gt1 : 1 < p₁ / s₁ := (one_lt_div hs1_pos).mpr hs1_lt_p1
      have hF₂_pow : (∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume)) ^ (p₁ / s₁) ≤
          ofReal (γ ^ ((s₁ - q.toReal) * (p₁ / s₁ - 1))) *
            ∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume) := by
        have hs : (∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume)) ^ (p₁ / s₁) =
            (∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume)) ^ (p₁ / s₁ - 1) *
              ∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume) := by
          nth_rw 3 [← eR1 (∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume))]
          rw [← erap _ (sub_pos.mpr hrat_gt1) z1, sub_add_cancel]
        rw [hs]; refine mul_le_mul' ?_ le_rfl
        calc (∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume)) ^ (p₁ / s₁ - 1)
            ≤ (ofReal (γ ^ (s₁ - q.toReal))) ^ (p₁ / s₁ - 1) :=
              eRL hF₂_Ls (sub_nonneg.mpr hrat_gt1.le)
          _ = ofReal (γ ^ ((s₁ - q.toReal) * (p₁ / s₁ - 1))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hrat_gt1.le),
                ← rRMa hγ_pos.le]
      calc ofReal (p.toReal * lam ^ (p.toReal - 1)) *
              (volume.prod volume) {z | ofReal (lam / 2) < Tf d F₂ z}
          ≤ ofReal (p.toReal * lam ^ (p.toReal - 1)) *
              (ofReal (C₁ * (lam / 2) ^ (-p₁)) * (ofReal (γ ^ ((s₁ - q.toReal) * (p₁ / s₁ - 1))) * ∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume))) :=
            mul_le_mul' le_rfl (hw1.trans (mul_le_mul' le_rfl hF₂_pow))
        _ = ofReal (p.toReal * lam ^ (p.toReal - 1) * (C₁ * (lam / 2) ^ (-p₁)) *
              γ ^ ((s₁ - q.toReal) * (p₁ / s₁ - 1))) * ∫⁻ w, F₂ w ^ s₁ ∂(volume.prod volume) := by
            rw [← mul_assoc, ← mul_assoc, ← oRM (by positivity),
              ← oRM (by positivity)]
        _ = ofReal (A₂ * lam ^ E₂) *
              ∫⁻ w, (if ofReal γ < Fn w then 0 else Fn w ^ s₁) ∂(volume.prod volume) := by
            rw [hF₂_pow_eq]; congr 2; simp only [γ, A₂]
            rw [← rRMa hlam.le, Real.div_rpow hlam.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
            have hexp2 : (p.toReal - 1) + (-p₁) + p.toReal / q.toReal * ((s₁ - q.toReal) * (p₁ / s₁ - 1)) = E₂ := by
              have h1 : p.toReal⁻¹ - p₁⁻¹ = q.toReal⁻¹ - s₁⁻¹ := by
                have hp1i : p₁⁻¹ = s₁⁻¹ - 2 / ((d : ℝ) + 2) := inv_inv _; linarith
              have h2 : p.toReal / q.toReal * (s₁ - q.toReal) = s₁ * (1 - p.toReal / p₁) := by
                have h3 := congrArg (fun x => p.toReal * s₁ * x) h1; field_simp [hp_pos.ne', hp₁_pos.ne', hq_pos.ne', hs1_pos.ne'] at h3 ⊢; linarith
              simp only [E₂]
              calc (p.toReal - 1) + (-p₁) + p.toReal / q.toReal * ((s₁ - q.toReal) * (p₁ / s₁ - 1))
                  = (p.toReal - 1) + (-p₁) + (p.toReal / q.toReal * (s₁ - q.toReal)) * (p₁ / s₁ - 1) := by ring
                _ = (p.toReal - 1) + (-p₁) + (s₁ * (1 - p.toReal / p₁)) * (p₁ / s₁ - 1) := by rw [h2]
                _ = -(s₁ * (1 - p.toReal / p₁)) - 1 := by field_simp [hs1_pos.ne', hp₁_pos.ne']; ring
                _ = -(p.toReal / q.toReal * (s₁ - q.toReal)) - 1 := by rw [← h2]
                _ = -(p.toReal / q.toReal) * (s₁ - q.toReal) - 1 := by ring
            calc p.toReal * lam ^ (p.toReal - 1) * (C₁ * (lam ^ (-p₁) * (2 : ℝ) ^ p₁)) *
                  lam ^ (p.toReal / q.toReal * ((s₁ - q.toReal) * (p₁ / s₁ - 1)))
                = p.toReal * C₁ * (2 : ℝ) ^ p₁ *
                  (lam ^ (p.toReal - 1) * lam ^ (-p₁) * lam ^ (p.toReal / q.toReal * ((s₁ - q.toReal) * (p₁ / s₁ - 1)))) := by ring
              _ = p.toReal * C₁ * (2 : ℝ) ^ p₁ * lam ^ E₂ := by rw [← rRA hlam, ← rRA hlam, hexp2]
  have hFn_fin : ∀ᵐ w : ST d ∂(volume.prod volume), Fn w ≠ ⊤ := by
    have hfin : ∫⁻ w : ST d, Fn w ^ q.toReal ∂(volume.prod volume) ≠ ⊤ := by rw [hFn_norm]; simp
    filter_upwards [ae_lt_top (hFn_meas.pow_const _) hfin] with w hw
    intro htop; rw [htop, ENNReal.top_rpow_of_pos hq_pos] at hw; exact lt_irrefl _ hw
  have hmeas_t1 : Measurable (Function.uncurry fun (lam : ℝ) (w : ST d) =>
      ofReal (A₁ * lam ^ E₁) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0)) := by
    have hset : MeasurableSet {z : ℝ × (ST d) | ofReal (z.1 ^ (p.toReal / q.toReal)) < Fn z.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (mFst.pow_const _)) (hFn_meas.comp mSnd)
    exact ((mC.mul (mFst.pow_const _)).ennreal_ofReal).mul
      ((hFn_meas.comp mSnd).ite hset mC)
  have hmeas_t2 : Measurable (Function.uncurry fun (lam : ℝ) (w : ST d) =>
      ofReal (A₂ * lam ^ E₂) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁)) := by
    have hset : MeasurableSet {z : ℝ × (ST d) | ofReal (z.1 ^ (p.toReal / q.toReal)) < Fn z.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (mFst.pow_const _)) (hFn_meas.comp mSnd)
    exact ((mC.mul (mFst.pow_const _)).ennreal_ofReal).mul
      (mC.ite hset ((hFn_meas.comp mSnd).pow_const _))
  have hterm1 : ∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) *
      (∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) ≤
      ofReal K₁ := by
    have heq : (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) =
        ∫⁻ w : ST d, (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂volume)
          ∂(volume.prod volume) := by
      rw [← lIS hmeas_t1.aemeasurable]; refine lC fun lam => (lCM _ (hFn_meas.ite (measurableSet_lt mC hFn_meas) mC)).symm
    rw [heq]
    calc ∫⁻ w : ST d, (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂volume)
            ∂(volume.prod volume)
        ≤ ∫⁻ w : ST d, ofReal K₁ * Fn w ^ q.toReal ∂(volume.prod volume) := by
          refine lMA ?_
          filter_upwards [hFn_fin] with w hwtop
          by_cases hw0 : Fn w = 0
          · simp [hw0]
          set a : ℝ := (Fn w).toReal
          have ha_pos : 0 < a := ENNReal.toReal_pos hw0 hwtop; have hFw : Fn w = ofReal a := (ENNReal.ofReal_toReal hwtop).symm
          set B : ℝ := a ^ (q.toReal / p.toReal)
          have hB_pos : 0 < B := by positivity
          have hinner_eq : (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0)) =
              (∫⁻ lam in Ioo (0 : ℝ) B, ofReal (A₁ * lam ^ E₁)) * Fn w := by
            have hm : Measurable (fun lam : ℝ => ofReal (A₁ * lam ^ E₁)) :=
              (mC.mul (measurable_id.pow_const _)).ennreal_ofReal
            rw [← lMC _ hm, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator mIoo]; refine lC fun lam => ?_
            by_cases hlam0 : 0 < lam
            · rw [iM (show lam ∈ Ioi 0 from hlam0)]
              have hiff : lam ^ (p.toReal / q.toReal) < a ↔ lam < B := by
                constructor
                · intro h
                  have h1 := Real.rpow_lt_rpow (by positivity) h (div_pos hq_pos hp_pos)
                  rwa [← rRMa hlam0.le, div_mul_div_cancel₀ hq_pos.ne', div_self hp_pos.ne', Real.rpow_one] at h1
                · intro h
                  have h1 := Real.rpow_lt_rpow hlam0.le h (div_pos hp_pos hq_pos); rwa [← rRMa ha_pos.le, div_mul_div_cancel₀ hp_pos.ne', div_self hq_pos.ne', Real.rpow_one] at h1
              by_cases hlamB : lam < B
              · rw [iM (show lam ∈ Ioo 0 B from ⟨hlam0, hlamB⟩),
                  if_pos (by rw [hFw]; exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (hiff.mpr hlamB))]
              · rw [iNM (show lam ∉ Ioo 0 B from fun h => hlamB h.2),
                  if_neg (by rw [hFw]; exact not_lt.mpr (oRL (not_lt.mp (mt hiff.mp hlamB)))),
                  mul_zero]
            · rw [iNM (show lam ∉ Ioi 0 from hlam0), iNM (show lam ∉ Ioo 0 B from fun h => hlam0 h.1)]
          rw [hinner_eq]
          have hint : IntegrableOn (fun lam : ℝ => A₁ * lam ^ E₁) (Ioo 0 B) volume :=
            (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := B) hE1_gt).1).mono_set Set.Ioo_subset_Ioc_self).const_mul A₁
          have hE1p : 0 < E₁ + 1 := by linarith
          rw [← oRI hint (by
            filter_upwards [aeM mIoo] with lam hlam
            have h0 : 0 ≤ lam := hlam.1.le; positivity),
            iCM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hB_pos.le, integral_rpow (Or.inl hE1_gt),
            Real.zero_rpow hE1p.ne', sub_zero, hFw,
            ← oRM (by positivity), ENNReal.ofReal_rpow_of_nonneg ha_pos.le hq_pos.le,
            ← oRM hK₁_pos.le]
          refine le_of_eq (congrArg ofReal ?_)
          have hB_pow : B ^ (E₁ + 1) * a = a ^ q.toReal := by
            simp only [B]
            rw [← rRMa ha_pos.le, hE1_add,
              show q.toReal / p.toReal * (p.toReal / q.toReal * (q.toReal - 1)) = q.toReal - 1 by
                field_simp [hq_pos.ne', hp_pos.ne']]
            nth_rw 2 [← Real.rpow_one a]
            rw [← rRA ha_pos, sub_add_cancel]
          calc A₁ * (B ^ (E₁ + 1) / (E₁ + 1)) * a
              = (A₁ / (E₁ + 1)) * (B ^ (E₁ + 1) * a) := by ring
            _ = K₁ * a ^ q.toReal := by rw [hB_pow]
      _ = ofReal K₁ := by rw [lCM _ (hFn_meas.pow_const _), hFn_norm, mul_one]
  have hterm2 : ∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) *
      (∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂(volume.prod volume)) ≤
      ofReal K₂ := by
    have heq : (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂(volume.prod volume)) =
        ∫⁻ w : ST d, (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂volume)
          ∂(volume.prod volume) := by
      rw [← lIS hmeas_t2.aemeasurable]; refine lC fun lam => (lCM _ (mC.ite (measurableSet_lt mC hFn_meas) (hFn_meas.pow_const _))).symm
    rw [heq]
    calc ∫⁻ w : ST d, (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂volume)
            ∂(volume.prod volume)
        ≤ ∫⁻ w : ST d, ofReal K₂ * Fn w ^ q.toReal ∂(volume.prod volume) := by
          refine lMA ?_
          filter_upwards [hFn_fin] with w hwtop
          by_cases hw0 : Fn w = 0
          · simp [hw0, ENNReal.zero_rpow_of_pos hs1_pos]
          set a : ℝ := (Fn w).toReal
          have ha_pos : 0 < a := ENNReal.toReal_pos hw0 hwtop; have hFw : Fn w = ofReal a := (ENNReal.ofReal_toReal hwtop).symm
          set B : ℝ := a ^ (q.toReal / p.toReal)
          have hB_pos : 0 < B := by positivity
          have hinner_eq : (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) * (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁)) =
              (∫⁻ lam in Ioi B, ofReal (A₂ * lam ^ E₂)) * Fn w ^ s₁ := by
            have hm : Measurable (fun lam : ℝ => ofReal (A₂ * lam ^ E₂)) :=
              (mC.mul (measurable_id.pow_const _)).ennreal_ofReal
            rw [← lMC _ hm, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]; refine lCA ?_
            have hneB : ∀ᵐ lam : ℝ ∂volume, lam ≠ B := by rw [ae_iff]; simp
            filter_upwards [hneB] with lam hlam_ne
            by_cases hlam0 : 0 < lam
            · rw [iM (show lam ∈ Ioi 0 from hlam0)]
              have hiff : lam ^ (p.toReal / q.toReal) < a ↔ lam < B := by
                constructor
                · intro h
                  have h1 := Real.rpow_lt_rpow (by positivity) h (div_pos hq_pos hp_pos)
                  rwa [← rRMa hlam0.le, div_mul_div_cancel₀ hq_pos.ne', div_self hp_pos.ne', Real.rpow_one] at h1
                · intro h
                  have h1 := Real.rpow_lt_rpow hlam0.le h (div_pos hp_pos hq_pos); rwa [← rRMa ha_pos.le, div_mul_div_cancel₀ hp_pos.ne', div_self hq_pos.ne', Real.rpow_one] at h1
              by_cases hlamB : B < lam
              · rw [iM (show lam ∈ Ioi B from hlamB),
                  if_neg (by rw [hFw]; exact not_lt.mpr (oRL (not_lt.mp (mt hiff.mp (not_lt.mpr hlamB.le)))))]
              · have hlt : lam < B := lt_of_le_of_ne (not_lt.mp hlamB) hlam_ne
                rw [iNM (show lam ∉ Ioi B from hlamB),
                  if_pos (by rw [hFw]; exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (hiff.mpr hlt)),
                  mul_zero]
            · rw [iNM (show lam ∉ Ioi 0 from hlam0), iNM (show lam ∉ Ioi B from fun h => hlam0 (lt_trans hB_pos h))]
          rw [hinner_eq]
          have hint : IntegrableOn (fun lam : ℝ => A₂ * lam ^ E₂) (Ioi B) volume :=
            (integrableOn_Ioi_rpow_of_lt hE2_lt hB_pos).const_mul A₂
          rw [← oRI hint (by
            filter_upwards [aeM measurableSet_Ioi] with lam hlam
            have h0 : 0 ≤ lam := (lt_trans hB_pos hlam).le; positivity),
            iCM, integral_Ioi_rpow_of_lt hE2_lt hB_pos, hFw,
            ENNReal.ofReal_rpow_of_nonneg ha_pos.le hs1_pos.le,
            ← oRM (by
              have : 0 ≤ -B ^ (E₂ + 1) / (E₂ + 1) := div_nonneg_of_nonpos (neg_nonpos.mpr (by positivity)) (by linarith)
              exact mNN hA₂_pos.le this),
            ENNReal.ofReal_rpow_of_nonneg ha_pos.le hq_pos.le,
            ← oRM hK₂_pos.le]
          refine le_of_eq (congrArg ofReal ?_)
          have hB_pow : B ^ (E₂ + 1) * a ^ s₁ = a ^ q.toReal := by
            simp only [B, E₂]
            rw [← rRMa ha_pos.le,
              show q.toReal / p.toReal * (-(p.toReal / q.toReal) * (s₁ - q.toReal) - 1 + 1) = q.toReal - s₁ by
                field_simp [hq_pos.ne', hp_pos.ne']; ring,
              ← rRA ha_pos, sub_add_cancel]
          calc A₂ * (-B ^ (E₂ + 1) / (E₂ + 1)) * a ^ s₁
              = (A₂ / (-(E₂ + 1))) * (B ^ (E₂ + 1) * a ^ s₁) := by
                have hne : E₂ + 1 ≠ 0 := by linarith
                field_simp [hne]
            _ = K₂ * a ^ q.toReal := by rw [hB_pow]
      _ = ofReal K₂ := by rw [lCM _ (hFn_meas.pow_const _), hFn_norm, mul_one]
  have hmeas_int1 : Measurable (fun lam : ℝ => ofReal (A₁ * lam ^ E₁) *
      ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) := by
    have h1 := hmeas_t1.lintegral_prod_right' (ν := volume.prod volume)
    have heq : (fun lam : ℝ => ofReal (A₁ * lam ^ E₁) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) =
        fun lam => ∫⁻ w : ST d, ofReal (A₁ * lam ^ E₁) *
          (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume) := by
      ext lam; exact (lCM _ (hFn_meas.ite (measurableSet_lt mC hFn_meas) mC)).symm
    rwa [heq]
  calc ∫⁻ lam in Ioi (0 : ℝ), ofReal (p.toReal * lam ^ (p.toReal - 1)) *
          (volume.prod volume) {z | ofReal lam < Tf d Fn z}
      ≤ ∫⁻ lam in Ioi (0 : ℝ),
          (ofReal (A₁ * lam ^ E₁) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume) + ofReal (A₂ * lam ^ E₂) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂(volume.prod volume)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (aeA _ fun lam hlam => hpt_lam lam hlam)
    _ = (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₁ * lam ^ E₁) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then Fn w else 0) ∂(volume.prod volume)) +
        (∫⁻ lam in Ioi (0 : ℝ), ofReal (A₂ * lam ^ E₂) * ∫⁻ w : ST d, (if ofReal (lam ^ (p.toReal / q.toReal)) < Fn w then 0 else Fn w ^ s₁) ∂(volume.prod volume)) :=
        lAL hmeas_int1 _
    _ ≤ ofReal K₁ + ofReal K₂ := add_le_add hterm1 hterm2
    _ = ofReal K := (oRA hK₁_pos.le hK₂_pos.le).symm
lemma T_force_admissible_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : q⁻¹ < p⁻¹ + 2 / (d + 2 : ℝ≥0∞) ∨ (q⁻¹ = p⁻¹ + 2 / (d + 2 : ℝ≥0∞) ∧ 1 < q ∧ p < ⊤)) :
    ∃ C : ℝ≥0, ∀ F : ST d → ℝ≥0∞, Measurable F →
      ennLp (Tf d ((cylinder Ω T : Set (ST d)).indicator F)) p
        (volume.restrict (cylinder Ω T : Set (ST d))) ≤
      (C : ℝ≥0∞) * ennLp F q (volume.restrict (cylinder Ω T : Set (ST d))) := by
  have : (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := vpL d; have : (volume.prod volume : Measure (ST d)).IsAddRightInvariant := vpR d; have : (volume.prod volume : Measure (ST d)).IsNegInvariant := vpN d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_meas : MeasurableSet (cylinder Ω T : Set (ST d)) := (cylinder Ω T).isOpen.measurableSet
  have hQ_fin : (volume.restrict (cylinder Ω T : Set (ST d))) univ < ⊤ := by
    rw [mRA]; have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top; change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_fin oRT
  rcases hpq with hsub | ⟨hcrit, hq_gt1, hp_lt_top⟩
  · -- Strictly subcritical: `q⁻¹ < p⁻¹ + 2 / (d + 2)`
    let K_T : ST d → ℝ≥0∞ := fun u =>
      if 0 < u.2 ∧ u.2 < T then ofReal (hk d u.2 u.1) else 0
    have hK_T_meas : Measurable K_T :=
      (m_hk d).ennreal_ofReal.ite
        ((isOpen_lt cC cSnd).inter (isOpen_lt cSnd cC)).measurableSet mC
    have hT_eq_KT : ∀ (F : ST d → ℝ≥0∞) (z : ST d),
        z ∈ (cylinder Ω T : Set (ST d)) →
        Tf d ((cylinder Ω T : Set (ST d)).indicator F) z =
        ∫⁻ w : ST d, K_T (z - w) * (cylinder Ω T : Set (ST d)).indicator F w
          ∂(volume.prod volume) := by
      intro F z hz; unfold Tf; refine lC fun w => ?_
      by_cases hw : w ∈ (cylinder Ω T : Set (ST d))
      · simp only [K_T, Prod.fst_sub, Prod.snd_sub]
        by_cases hpos : 0 < z.2 - w.2
        · have hltT : z.2 - w.2 < T := by linarith [hz.2.2, hw.2.1]
          rw [if_pos ⟨hpos, hltT⟩]
        · rw [if_neg (fun h => hpos h.1), hk_np (not_lt.mp hpos), oR0]
      · simp [iNM hw]
    by_cases hpq_le : p ≤ q
    · -- `p ≤ q`: Young with `m = 1` (`‖K_T‖₁ = T`) + finite-measure Hölder on `Q`
      obtain ⟨C_hold, hC_hold⟩ := ennLp_le_ennLp_of_le hQ_fin hp1 hpq_le
      have hK_T_L1 : ∫⁻ u : ST d, K_T u ∂(volume.prod volume) = ofReal T := by
        have h := lintegral_heatKernel_rpow_Ioo hd hT z1 (by
          rw [lt_div_iff₀ hd_pos]; linarith)
        simp only [eR1, Real.one_rpow, Real.rpow_one, sub_self, mul_zero, Real.rpow_zero, mul_one, one_mul, sub_zero, div_one] at h; refine (lC fun u => ?_).trans h; simp only [K_T]
      refine ⟨C_hold * (ofReal T).toNNReal, fun F hF => ?_⟩; have hF_ind : Measurable ((cylinder Ω T : Set (ST d)).indicator F) := hF.indicator hQ_meas
      have hconv_meas : Measurable (fun z => ∫⁻ w, K_T (z - w) * (cylinder Ω T : Set (ST d)).indicator F w ∂(volume.prod volume)) :=
        ((hK_T_meas.comp (mFst.sub mSnd)).mul (hF_ind.comp mSnd)).lintegral_prod_right'
      have hae_eq : Tf d ((cylinder Ω T : Set (ST d)).indicator F) =ᵐ[volume.restrict (cylinder Ω T : Set (ST d))]
          fun z => ∫⁻ w, K_T (z - w) * (cylinder Ω T : Set (ST d)).indicator F w ∂(volume.prod volume) := by
        filter_upwards [aeM hQ_meas] with z hz using hT_eq_KT F z hz
      rw [ennLp_congr_ae hae_eq, ENNReal.coe_mul, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, mul_assoc, ← eLir F hq1 volume hQ_meas]; refine (hC_hold _ hconv_meas).trans (mul_le_mul' le_rfl ?_); refine (ennLp_restrict_le_univ _ _ _ _).trans ?_
      have hyoung := ycE (G := ST d) (μ := volume.prod volume)
        hK_T_meas hF_ind hq1 hq1 le_rfl (by simp)
      rw [eLnt _ ENNReal.one_ne_top, ENNReal.toReal_one, div_one] at hyoung; simp only [eR1] at hyoung; rw [hK_T_L1, ← mVP] at hyoung; exact hyoung
    · -- `q < p ≤ ⊤`: Young with `m⁻¹ = 1 - (q⁻¹ - p⁻¹)`, `1 < m < (d+2)/d`!
      push Not at hpq_le; have hq_top : q ≠ ⊤ := hpq_le.ne_top; have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le z1 hq1).ne' hq_top
      set pinv : ℝ := if p = ⊤ then 0 else p.toReal⁻¹
      have hpinv_eq : p⁻¹.toReal = pinv := by
        by_cases hpt : p = ⊤
        · simp [pinv, hpt]
        · simp [pinv, hpt, ENNReal.toReal_inv]
      have hsub_real : q.toReal⁻¹ < pinv + 2 / ((d : ℝ) + 2) := by
        have hd2_ne : (2 : ℝ≥0∞) / (d + 2 : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.div_ne_top (by simp) (by positivity)
        have hp_inv_ne : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hp1).ne'; have h1 := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨hp_inv_ne, hd2_ne⟩) hsub
        rw [ENNReal.toReal_inv, ENNReal.toReal_add hp_inv_ne hd2_ne, hpinv_eq, ENNReal.toReal_div,
          ENNReal.toReal_ofNat, ENNReal.toReal_add (ENNReal.natCast_ne_top d) (by simp),
          ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h1
        exact h1
      have hpinv_lt : pinv < q.toReal⁻¹ := by
        by_cases hpt : p = ⊤
        · simp [pinv, hpt, hq_pos]
        · simp only [pinv, if_neg hpt]
          exact (inv_lt_inv₀ (ENNReal.toReal_pos (lt_of_lt_of_le z1 hp1).ne' hpt) hq_pos).mpr
            (ENNReal.toReal_strict_mono hpt hpq_le)
      set inv_m : ℝ := 1 - (q.toReal⁻¹ - pinv)
      have hinv_m_gt : (d : ℝ) / ((d : ℝ) + 2) < inv_m := by
        have h1 : 1 - 2 / ((d : ℝ) + 2) = (d : ℝ) / ((d : ℝ) + 2) := by
          field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
        linarith
      have hinv_m_pos : 0 < inv_m := lt_trans (div_pos hd_pos (by positivity)) hinv_m_gt
      have hinv_m_lt1 : inv_m < 1 := by linarith
      set m_r : ℝ := inv_m⁻¹
      have hm_gt1 : 1 < m_r := (one_lt_inv₀ hinv_m_pos).mpr hinv_m_lt1; have hm_pos : 0 < m_r := z1.trans hm_gt1
      have hm_lt : m_r < ((d : ℝ) + 2) / (d : ℝ) := by
        have := (inv_lt_inv₀ hinv_m_pos (div_pos hd_pos (by positivity))).mpr hinv_m_gt
        rwa [inv_div] at this
      set m : ℝ≥0∞ := ofReal m_r
      have hm1 : 1 ≤ m := by rw [← oR1]; exact oRL hm_gt1.le
      have hm_top : m ≠ ⊤ := ENNReal.ofReal_ne_top; have hm_toReal : m.toReal = m_r := tRoR hm_pos.le
      have hrel : p⁻¹ + 1 = q⁻¹ + m⁻¹ := by
        have hne1 : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hp1).ne'; have hne2 : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hq1).ne'; have hne3 : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (lt_of_lt_of_le z1 hm1).ne'; rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2, ← ENNReal.ofReal_toReal hne3, ← oR1, ← oRA tRN zero_le_one, ← oRA tRN tRN]; congr 1; rw [hpinv_eq, ENNReal.toReal_inv, ENNReal.toReal_inv, hm_toReal]; simp only [m_r, inv_inv, inv_m]; ring
      have hKm_eval : ∫⁻ u : ST d, K_T u ^ m_r ∂(volume.prod volume) =
          ofReal (m_r ^ (-(d : ℝ) / 2) * (4 * piR) ^ (-(d : ℝ) / 2 * (m_r - 1)) *
            (T ^ (1 - (d : ℝ) / 2 * (m_r - 1)) / (1 - (d : ℝ) / 2 * (m_r - 1)))) := by
        have h := lintegral_heatKernel_rpow_Ioo hd hT hm_pos hm_lt; refine (lC fun u => ?_).trans h; simp only [K_T]
        split_ifs <;> simp [ENNReal.zero_rpow_of_pos hm_pos]
      have hKm_fin : ennLp K_T m (volume.prod volume) ≠ ⊤ := by
        rw [eLnt _ hm_top, hm_toReal, hKm_eval]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
      refine ⟨(ennLp K_T m (volume.prod volume)).toNNReal, fun F hF => ?_⟩; have hF_ind : Measurable ((cylinder Ω T : Set (ST d)).indicator F) := hF.indicator hQ_meas
      have hae_eq : Tf d ((cylinder Ω T : Set (ST d)).indicator F) =ᵐ[volume.restrict (cylinder Ω T : Set (ST d))]
          fun z => ∫⁻ w, K_T (z - w) * (cylinder Ω T : Set (ST d)).indicator F w ∂(volume.prod volume) := by
        filter_upwards [aeM hQ_meas] with z hz using hT_eq_KT F z hz
      rw [ennLp_congr_ae hae_eq, ENNReal.coe_toNNReal hKm_fin, ← eLir F hq1 volume hQ_meas]; refine (ennLp_restrict_le_univ _ _ _ _).trans ?_
      have hyoung := ycE (G := ST d) (μ := volume.prod volume)
        hK_T_meas hF_ind hp1 hq1 hm1 hrel
      simpa only [mVP] using hyoung
  · -- Critical line: `q⁻¹ = p⁻¹ + 2 / (d + 2) ∧ 1 < q ∧ p < ⊤`
    obtain ⟨C, hC⟩ := T_force_critical_bound hd hq_gt1 hp_lt_top.ne hcrit; refine ⟨C, fun F hF => ?_⟩; have hF_ind : Measurable ((cylinder Ω T : Set (ST d)).indicator F) := hF.indicator hQ_meas
    calc ennLp (Tf d ((cylinder Ω T : Set (ST d)).indicator F)) p
          (volume.restrict (cylinder Ω T : Set (ST d)))
        ≤ ennLp (Tf d ((cylinder Ω T : Set (ST d)).indicator F)) p volume :=
          ennLp_restrict_le_univ _ _ _ _
      _ ≤ (C : ℝ≥0∞) * ennLp ((cylinder Ω T : Set (ST d)).indicator F) q volume := by simpa only [mVP] using hC _ hF_ind
      _ = (C : ℝ≥0∞) * ennLp F q (volume.restrict (cylinder Ω T : Set (ST d))) := by rw [eLir F hq1 volume hQ_meas]
noncomputable def cD {d : ℕ} (i : Fin d) (f : Sp d → ℝ) (x : Sp d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
noncomputable def cD2 {d : ℕ} (i : Fin d) (f : Sp d → ℝ) (x : Sp d) : ℝ :=
  cD i (cD i f) x
noncomputable def lapX {d : ℕ} (φ : ST d → ℝ) (z : ST d) : ℝ :=
  ∑ i : Fin d, cD2 i (fun x => φ (x, z.2)) z.1
lemma update_toLp_eq_add_single {d : ℕ} (x : Sp d) (i : Fin d) (s : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp i s) = x + (s - x.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]
lemma hasDerivAt_update_of_differentiableAt {d : ℕ} {f : Sp d → ℝ} {x : Sp d} (i : Fin d)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ => f (WithLp.toLp 2 (Function.update x.ofLp i s)))
      (cD i f x) (x.ofLp i) := by
  have hline : HasDerivAt (fun s : ℝ => x + (s - x.ofLp i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (x.ofLp i) := by
    have h1 : HasDerivAt (fun s : ℝ => s - x.ofLp i) 1 (x.ofLp i) :=
      (hasDerivAt_id _).sub_const _
    simpa using (h1.smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hpt : x + (x.ofLp i - x.ofLp i) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (x.ofLp i - x.ofLp i) • EuclideanSpace.single i (1 : ℝ)) := by rw [hpt]; exact hf.hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt (x.ofLp i) hline; simpa only [Function.comp_def, ← update_toLp_eq_add_single, cD] using hcomp
lemma inner_gradient_eq_sum_coordDeriv {d : ℕ} (f g : Sp d → ℝ) (x : Sp d) :
    inner ℝ (gradient f x) (gradient g x) = ∑ i : Fin d, cD i f x * cD i g x := by
  have h1 : ∀ u v : Sp d, inner ℝ u v = ∑ i : Fin d, inner ℝ u (EuclideanSpace.single i (1 : ℝ)) *
      inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
    intro u v; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial, conj_trivial, EuclideanSpace.inner_single_right, one_mul, mul_comm]
  rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_; rw [inner_gradient_left, inner_gradient_left, cD, cD]
lemma integral_space_ibp {n : ℕ} (i : Fin (n + 1)) {a b a' b' : Space (n + 1) → ℝ}
    (ha : ∀ x, HasDerivAt (fun s => a (WithLp.toLp 2 (Function.update x.ofLp i s))) (a' x) (x.ofLp i))
    (hb : ∀ x, HasDerivAt (fun s => b (WithLp.toLp 2 (Function.update x.ofLp i s))) (b' x) (x.ofLp i))
    (hb_supp : HasCompactSupport b)
    (hint1 : Integrable (fun x => a' x * b x) volume)
    (hint2 : Integrable (fun x => a x * b' x) volume) :
    ∫ x : Space (n + 1), a' x * b x = - ∫ x : Space (n + 1), a x * b' x := by
  have hint_sum : Integrable (fun x => a' x * b x + a x * b' x) volume := hint1.add hint2
  suffices hzero : ∫ x : Space (n + 1), (a' x * b x + a x * b' x) = 0 by
    rw [iA hint1 hint2] at hzero; linarith
  let e1 := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm; let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i; let e := e1.trans e2
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  let F : Space (n + 1) → ℝ := fun x => a' x * b x + a x * b' x
  have hF_comp : ∫ x : Space (n + 1), F x = ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) := by
    have h1 : (fun x => F x) = fun x => (fun p => F (e.symm p)) (e x) := by ext x; simp
    rw [h1]; exact hmp.integral_comp e.measurableEmbedding (fun p => F (e.symm p))
  have hF_int : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) (volume.prod volume) := by
    have h1 : Integrable ((fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) ∘ e) volume := by
      have heq : ((fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) ∘ e) = F := by ext x; simp
      rw [heq]; exact hint_sum
    have h2 := (hmp.integrable_comp_emb e.measurableEmbedding).mp h1; simpa only [mVP] using h2
  rw [hF_comp, mVP, integral_prod_symm _ hF_int]; obtain ⟨R, hR⟩ := hb_supp.isBounded.subset_closedBall (0 : Space (n + 1))
  have hslice_zero : ∀ᵐ y : Fin n → ℝ ∂volume, ∫ s : ℝ, F (e.symm (s, y)) = 0 := by
    filter_upwards [hF_int.prod_left_ae] with y hy_int
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => a (e.symm (r, y)) * b (e.symm (r, y)))
        (F (e.symm (s, y))) s := by
      intro s
      have heq_upd : ∀ r : ℝ, e.symm (r, y) =
          WithLp.toLp 2 (Function.update (e.symm (s, y)).ofLp i r) := by
        intro r
        change WithLp.toLp 2 (i.insertNth (α := fun _ : Fin (n + 1) => ℝ) r y) =
          WithLp.toLp 2 (Function.update (i.insertNth (α := fun _ : Fin (n + 1) => ℝ) s y) i r)
        congr 1; ext j
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp
      have hcoord : (e.symm (s, y)).ofLp i = s := by change i.insertNth (α := fun _ : Fin (n + 1) => ℝ) s y i = s; simp
      have ha' : HasDerivAt (fun r : ℝ => a (e.symm (r, y))) (a' (e.symm (s, y))) s := by
        have h := ha (e.symm (s, y)); rw [hcoord] at h; simpa only [← heq_upd] using h
      have hb' : HasDerivAt (fun r : ℝ => b (e.symm (r, y))) (b' (e.symm (s, y))) s := by
        have h := hb (e.symm (s, y)); rw [hcoord] at h; simpa only [← heq_upd] using h
      exact ha'.mul hb'
    have hvanish : ∀ s : ℝ, R < |s| → a (e.symm (s, y)) * b (e.symm (s, y)) = 0 := by
      intro s hs
      have hnorm : |s| ≤ ‖e.symm (s, y)‖ := by
        have h1 := PiLp.norm_apply_le (e.symm (s, y)) i
        have hcoord : (e.symm (s, y)).ofLp i = s := by change i.insertNth (α := fun _ : Fin (n + 1) => ℝ) s y i = s; simp
        simpa [hcoord, rNA] using h1
      have hnotmem : e.symm (s, y) ∉ tsupport b := fun hmem => by
        have hle := hR hmem; simp only [Metric.mem_closedBall, dist_zero_right] at hle; linarith
      rw [image_eq_zero_of_notMem_tsupport hnotmem, mul_zero]
    have htend_top : Tendsto (fun r : ℝ => a (e.symm (r, y)) * b (e.symm (r, y))) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (max R 0)] with r hr
      exact (hvanish r (by rw [abs_of_pos (lt_of_le_of_lt (le_max_right R 0) hr)]; exact lt_of_le_of_lt (le_max_left R 0) hr)).symm
    have htend_bot : Tendsto (fun r : ℝ => a (e.symm (r, y)) * b (e.symm (r, y))) Filter.atBot (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot (-(max R 0))] with r hr
      have hr_neg : r < 0 := lt_of_lt_of_le hr (neg_nonpos.mpr (le_max_right R 0))
      exact (hvanish r (by rw [abs_of_neg hr_neg]; linarith [le_max_left R 0])).symm
    have hres := integral_of_hasDerivAt_of_tendsto hderiv hy_int htend_bot htend_top; simpa using hres
  rw [iCA hslice_zero, integral_zero]
lemma tfdp {d : ℕ} {U : Opens (ST d)} (φ : 𝓓(U, ℝ)) :
    (ContDiff ℝ ∞ (dx φ) ∧ HasCompactSupport (dx φ) ∧ tsupport (dx φ) ⊆ ↑U) ∧
    (ContDiff ℝ ∞ (dt φ) ∧ HasCompactSupport (dt φ) ∧ tsupport (dt φ) ⊆ ↑U) ∧
    (ContDiff ℝ ∞ (lapX φ) ∧ HasCompactSupport (lapX φ) ∧ tsupport (lapX φ) ⊆ ↑U) ∧
    (∀ i : Fin d, ContDiff ℝ ∞ (fun z : ST d => cD i (fun x => φ (x, z.2)) z.1) ∧ HasCompactSupport (fun z : ST d => cD i (fun x => φ (x, z.2)) z.1)) ∧
    (∀ i : Fin d, ContDiff ℝ ∞ (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) ∧
      HasCompactSupport (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1)) := by
  have hφ_cd : ContDiff ℝ ∞ (φ : ST d → ℝ) := φ.contDiff; have hφ_supp : HasCompactSupport (φ : ST d → ℝ) := φ.hasCompactSupport; have hφ_sub : tsupport (φ : ST d → ℝ) ⊆ ↑U := φ.tsupport_subset
  have hdf_cd : ContDiff ℝ ∞ (fderiv ℝ (φ : ST d → ℝ)) :=
    hφ_cd.fderiv_right (by simp)
  have hdf_supp : tsupport (fderiv ℝ (φ : ST d → ℝ)) ⊆ tsupport (φ : ST d → ℝ) :=
    tsupport_fderiv_subset ℝ
  have hslice_fderiv : ∀ (ψ : ST d → ℝ) (z : ST d), DifferentiableAt ℝ ψ z →
      fderiv ℝ (fun x : Sp d => ψ (x, z.2)) z.1 =
      (fderiv ℝ ψ z).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ) := by
    intro ψ z hdiff
    have hinl : HasFDerivAt (fun x : Sp d => (x, z.2)) (ContinuousLinearMap.inl ℝ (Sp d) ℝ) z.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact (hdiff.hasFDerivAt.comp z.1 hinl).fderiv
  have hcoord_eq : ∀ (i : Fin d) (z : ST d),
      cD i (fun x => φ (x, z.2)) z.1 =
      fderiv ℝ (φ : ST d → ℝ) z (EuclideanSpace.single i (1 : ℝ), 0) := by
    intro i z
    have hdiff : DifferentiableAt ℝ (φ : ST d → ℝ) z :=
      (hφ_cd.differentiable (by simp)).differentiableAt
    simp only [cD, hslice_fderiv _ z hdiff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hdt_eq : ∀ z : ST d,
      dt φ z = fderiv ℝ (φ : ST d → ℝ) z (0, 1) := by
    intro z
    have hdiff : DifferentiableAt ℝ (φ : ST d → ℝ) z :=
      (hφ_cd.differentiable (by simp)).differentiableAt
    have hcomp : HasDerivAt (fun t : ℝ => φ (z.1, t))
        (fderiv ℝ (φ : ST d → ℝ) z (0, 1)) z.2 :=
      hdiff.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact hcomp.deriv
  have hdx_eq : ∀ z : ST d,
      dx φ z = (toD ℝ (Sp d)).symm
        ((fderiv ℝ (φ : ST d → ℝ) z).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) := by
    intro z
    have hdiff : DifferentiableAt ℝ (φ : ST d → ℝ) z :=
      (hφ_cd.differentiable (by simp)).differentiableAt
    simp only [dx, gradient, hslice_fderiv _ z hdiff]
  have hdx_cd : ContDiff ℝ ∞ (dx φ) := by
    have heq : dx φ = fun z => (toD ℝ (Sp d)).symm
        ((ContinuousLinearMap.compL ℝ (Sp d) (ST d) ℝ (fderiv ℝ (φ : ST d → ℝ) z))
          (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) := by
      ext z; simp [hdx_eq]
    rw [heq]
    exact (toD ℝ (Sp d)).symm.contDiff.comp
      (((ContinuousLinearMap.compL ℝ (Sp d) (ST d) ℝ).flip (ContinuousLinearMap.inl ℝ (Sp d) ℝ)).contDiff.comp hdf_cd)
  have hdx_sub : tsupport (dx φ) ⊆ tsupport (φ : ST d → ℝ) := by
    refine (closure_mono fun z hz => ?_).trans hdf_supp; intro h0; apply hz; rw [hdx_eq z, h0]; simp
  have hdx_supp : HasCompactSupport (dx φ) := hφ_supp.of_isClosed_subset isClosed_closure hdx_sub
  have hdt_cd : ContDiff ℝ ∞ (dt φ) := by
    have heq : dt φ = fun z => (ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))) (fderiv ℝ (φ : ST d → ℝ) z) := by ext z; exact hdt_eq z
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))).contDiff.comp hdf_cd
  have hdt_sub : tsupport (dt φ) ⊆ tsupport (φ : ST d → ℝ) := by
    refine (closure_mono fun z hz => ?_).trans hdf_supp; intro h0; apply hz; rw [hdt_eq z, h0]; simp
  have hdt_supp : HasCompactSupport (dt φ) := hφ_supp.of_isClosed_subset isClosed_closure hdt_sub
  have hc1 : ∀ i : Fin d, ContDiff ℝ ∞ (fun z : ST d => cD i (fun x => φ (x, z.2)) z.1) ∧
      tsupport (fun z : ST d => cD i (fun x => φ (x, z.2)) z.1) ⊆ tsupport (φ : ST d → ℝ) := by
    intro i
    have heq : (fun z : ST d => cD i (fun x => φ (x, z.2)) z.1) =
        fun z => (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
          (fderiv ℝ (φ : ST d → ℝ) z) := by
      ext z; exact hcoord_eq i z
    refine ⟨?_, ?_⟩
    · rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp hdf_cd
    · refine (closure_mono fun z hz => ?_).trans hdf_supp
      intro h0; apply hz; change cD i (fun x => φ (x, z.2)) z.1 = 0; rw [hcoord_eq i z, h0]; simp
  have hc2 : ∀ i : Fin d, ContDiff ℝ ∞ (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) ∧
      tsupport (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) ⊆ tsupport (φ : ST d → ℝ) := by
    intro i; let ψ : ST d → ℝ := fun z => cD i (fun x => φ (x, z.2)) z.1; have hψ_cd : ContDiff ℝ ∞ ψ := (hc1 i).1; have hψ_sub : tsupport ψ ⊆ tsupport (φ : ST d → ℝ) := (hc1 i).2
    have h2_eq : ∀ z : ST d,
        cD2 i (fun x => φ (x, z.2)) z.1 =
        fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ), 0) := by
      intro z
      have hdiff : DifferentiableAt ℝ ψ z := (hψ_cd.differentiable (by simp)).differentiableAt
      simp only [cD2, cD, ψ, hslice_fderiv ψ z hdiff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    refine ⟨?_, ?_⟩
    · have heq : (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) =
          fun z => (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) (fderiv ℝ ψ z) := by
        ext z; exact h2_eq z
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hψ_cd.fderiv_right (m := ∞) (by simp))
    · refine ((closure_mono fun z hz => ?_).trans (tsupport_fderiv_subset ℝ)).trans hψ_sub
      intro h0; apply hz; change cD2 i (fun x => φ (x, z.2)) z.1 = 0; rw [h2_eq z, h0]; simp
  have hlap_cd : ContDiff ℝ ∞ (lapX φ) := by
    change ContDiff ℝ ∞ (fun z : ST d => ∑ i : Fin d, cD2 i (fun x => φ (x, z.2)) z.1); exact ContDiff.sum fun i _ => (hc2 i).1
  have hlap_sub : tsupport (lapX φ) ⊆ tsupport (φ : ST d → ℝ) := by
    have h1 : Function.support (lapX φ) ⊆ ⋃ i : Fin d,
        Function.support (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) := by
      intro z hz; simp only [Function.mem_support, lapX] at hz; obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    calc tsupport (lapX φ)
        ⊆ closure (⋃ i : Fin d, Function.support (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1)) :=
          closure_mono h1
      _ = ⋃ i : Fin d, tsupport (fun z : ST d => cD2 i (fun x => φ (x, z.2)) z.1) :=
          closure_iUnion_of_finite _
      _ ⊆ tsupport (φ : ST d → ℝ) := Set.iUnion_subset fun i => (hc2 i).2
  have hlap_supp : HasCompactSupport (lapX φ) := hφ_supp.of_isClosed_subset isClosed_closure hlap_sub; refine ⟨⟨hdx_cd, hdx_supp, hdx_sub.trans hφ_sub⟩, ⟨hdt_cd, hdt_supp, hdt_sub.trans hφ_sub⟩, ⟨hlap_cd, hlap_supp, hlap_sub.trans hφ_sub⟩, fun i => ⟨(hc1 i).1, hφ_supp.of_isClosed_subset isClosed_closure (hc1 i).2⟩, fun i => ⟨(hc2 i).1, hφ_supp.of_isClosed_subset isClosed_closure (hc2 i).2⟩⟩
lemma norm_sq_mul_exp_le {d : ℕ} {b : ℝ} (hb : 0 < b) (w : Sp d) :
    ‖w‖ ^ 2 * exp (-b * ‖w‖ ^ 2) ≤ (2 / b) * exp (-(b / 2) * ‖w‖ ^ 2) := by
  have hu : b / 2 * ‖w‖ ^ 2 ≤ exp (b / 2 * ‖w‖ ^ 2) := by
    have := Real.add_one_le_exp (b / 2 * ‖w‖ ^ 2); linarith
  have h1 : ‖w‖ ^ 2 ≤ (2 / b) * exp (b / 2 * ‖w‖ ^ 2) := by
    have := mL hu (by positivity : (0 : ℝ) ≤ 2 / b)
    have heq : (2 / b) * (b / 2 * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by field_simp [hb.ne']
    rwa [heq] at this
  calc ‖w‖ ^ 2 * exp (-b * ‖w‖ ^ 2)
      ≤ ((2 / b) * exp (b / 2 * ‖w‖ ^ 2)) * exp (-b * ‖w‖ ^ 2) :=
        mR h1 (Real.exp_pos _).le
    _ = (2 / b) * (exp (b / 2 * ‖w‖ ^ 2) * exp (-b * ‖w‖ ^ 2)) := mul_assoc _ _ _
    _ = (2 / b) * exp (-(b / 2) * ‖w‖ ^ 2) := by rw [← Real.exp_add]; congr 2; ring
lemma integrable_one_add_norm_sq_mul_exp {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Sp d => (1 + ‖w‖ ^ 2) * exp (-b * ‖w‖ ^ 2)) volume := by
  have hint := (integral_exp_neg_mul_norm_sq (d := d) (by positivity : 0 < b / 2)).1
  have hcont : Continuous (fun w : Sp d => (1 + ‖w‖ ^ 2) * exp (-b * ‖w‖ ^ 2)) :=
    (cC.add (continuous_norm.pow 2)).mul
      (Real.continuous_exp.comp (cC.mul (continuous_norm.pow 2)))
  refine (hint.const_mul (1 + 2 / b)).mono' hcont.aestronglyMeasurable (aeA _ fun w => ?_)
  rw [rNN (by positivity)]
  have h1 : exp (-b * ‖w‖ ^ 2) ≤ exp (-(b / 2) * ‖w‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sNN ‖w‖])
  have h2 := norm_sq_mul_exp_le hb w; linarith
lemma hasDerivAt_heatKernel_time {d : ℕ} {t : ℝ} (ht : 0 < t) (w : Sp d) :
    HasDerivAt (fun τ => hk d τ w)
      ((‖w‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)) * hk d t w) t := by
  have hev : (fun τ => hk d τ w) =ᶠ[nhds t]
      fun τ => (4 * piR * τ) ^ (-(d : ℝ) / 2) * exp (-‖w‖ ^ 2 / (4 * τ)) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact hk_pos hτ w
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun τ : ℝ => 4 * piR * τ) (4 * piR) t := by simpa using (hasDerivAt_id t).const_mul (4 * piR)
  have hpow : HasDerivAt (fun τ : ℝ => (4 * piR * τ) ^ (-(d : ℝ) / 2))
      (4 * piR * (-(d : ℝ) / 2) * (4 * piR * t) ^ (-(d : ℝ) / 2 - 1)) t :=
    h1.rpow_const (Or.inl (by positivity : 4 * piR * t ≠ 0))
  have hexp_arg : HasDerivAt (fun τ : ℝ => -‖w‖ ^ 2 / (4 * τ)) (‖w‖ ^ 2 / (4 * t ^ 2)) t := by
    have hinv : HasDerivAt (fun τ : ℝ => τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hmul := (hinv.const_mul (-‖w‖ ^ 2 / 4)).congr_deriv
      (show (-‖w‖ ^ 2 / 4) * (-(t ^ 2)⁻¹) = ‖w‖ ^ 2 / (4 * t ^ 2) by ring)
    have heq : (fun τ : ℝ => -‖w‖ ^ 2 / (4 * τ)) = fun τ => (-‖w‖ ^ 2 / 4) * τ⁻¹ := by ext τ; ring
    rwa [heq]
  have hexp : HasDerivAt (fun τ : ℝ => exp (-‖w‖ ^ 2 / (4 * τ)))
      (exp (-‖w‖ ^ 2 / (4 * t)) * (‖w‖ ^ 2 / (4 * t ^ 2))) t :=
    hexp_arg.exp
  refine (hpow.mul hexp).congr_deriv ?_; rw [hk_pos ht]
  have hpow_sub : (4 * piR * t) ^ (-(d : ℝ) / 2 - 1) * (4 * piR) =
      (4 * piR * t) ^ (-(d : ℝ) / 2) * t⁻¹ := by
    rw [Real.rpow_sub (by positivity : 0 < 4 * piR * t), Real.rpow_one]
    field_simp [ht.ne', Real.pi_pos.ne']
  calc 4 * piR * (-(d : ℝ) / 2) * (4 * piR * t) ^ (-(d : ℝ) / 2 - 1) *
        exp (-‖w‖ ^ 2 / (4 * t)) +
      (4 * piR * t) ^ (-(d : ℝ) / 2) * (exp (-‖w‖ ^ 2 / (4 * t)) * (‖w‖ ^ 2 / (4 * t ^ 2)))
      = (-(d : ℝ) / 2) * ((4 * piR * t) ^ (-(d : ℝ) / 2 - 1) * (4 * piR)) *
          exp (-‖w‖ ^ 2 / (4 * t)) +
        (4 * piR * t) ^ (-(d : ℝ) / 2) * (exp (-‖w‖ ^ 2 / (4 * t)) * (‖w‖ ^ 2 / (4 * t ^ 2))) := by
        ring
    _ = (-(d : ℝ) / 2) * ((4 * piR * t) ^ (-(d : ℝ) / 2) * t⁻¹) * exp (-‖w‖ ^ 2 / (4 * t)) +
        (4 * piR * t) ^ (-(d : ℝ) / 2) * (exp (-‖w‖ ^ 2 / (4 * t)) * (‖w‖ ^ 2 / (4 * t ^ 2))) := by
        rw [hpow_sub]
    _ = (‖w‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)) *
          ((4 * piR * t) ^ (-(d : ℝ) / 2) * exp (-‖w‖ ^ 2 / (4 * t))) := by
        field_simp [ht.ne']; ring
lemma hasDerivAt_heatKernel_coord {d : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin d) (w : Sp d) :
    HasDerivAt (fun s : ℝ => hk d t (WithLp.toLp 2 (Function.update w.ofLp i s)))
      (-(w.ofLp i / (2 * t)) * hk d t w) (w.ofLp i) ∧
    HasDerivAt (fun s : ℝ => -((WithLp.toLp 2 (Function.update w.ofLp i s)).ofLp i / (2 * t)) * hk d t (WithLp.toLp 2 (Function.update w.ofLp i s)))
      (((w.ofLp i) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * hk d t w) (w.ofLp i) := by
  have hnorm_sq : ∀ s : ℝ,
      ‖WithLp.toLp 2 (Function.update w.ofLp i s)‖ ^ 2 =
      ‖w‖ ^ 2 - (w.ofLp i) ^ 2 + s ^ 2 := by
    intro s; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [rNA, sq_abs]
    have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun j => (Function.update w.ofLp i s j) ^ 2) (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun j => (w.ofLp j) ^ 2) (Finset.mem_univ i)
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, (Function.update w.ofLp i s j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (w.ofLp j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self] at hsplit1; linarith
  have h1 : HasDerivAt (fun s : ℝ => hk d t (WithLp.toLp 2 (Function.update w.ofLp i s)))
      (-(w.ofLp i / (2 * t)) * hk d t w) (w.ofLp i) := by
    have heq : (fun s : ℝ => hk d t (WithLp.toLp 2 (Function.update w.ofLp i s))) =
        fun s => (4 * piR * t) ^ (-(d : ℝ) / 2) *
          exp (-(‖w‖ ^ 2 - (w.ofLp i) ^ 2 + s ^ 2) / (4 * t)) := by
      ext s; rw [hk_pos ht, hnorm_sq s]
    rw [heq]
    have harg : HasDerivAt (fun s : ℝ => -(‖w‖ ^ 2 - (w.ofLp i) ^ 2 + s ^ 2) / (4 * t))
        (-(2 * w.ofLp i) / (4 * t)) (w.ofLp i) := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * w.ofLp i) (w.ofLp i) := by simpa using (hasDerivAt_pow 2 (w.ofLp i))
      exact ((hs.const_add _).neg).div_const (4 * t)
    refine ((harg.exp).const_mul ((4 * piR * t) ^ (-(d : ℝ) / 2))).congr_deriv ?_; rw [hk_pos ht]
    have hcancel : ‖w‖ ^ 2 - (w.ofLp i) ^ 2 + (w.ofLp i) ^ 2 = ‖w‖ ^ 2 := by ring
    rw [hcancel]; field_simp [ht.ne']; ring
  refine ⟨h1, ?_⟩
  have heq2 : (fun s : ℝ => -((WithLp.toLp 2 (Function.update w.ofLp i s)).ofLp i / (2 * t)) * hk d t (WithLp.toLp 2 (Function.update w.ofLp i s))) =
      fun s => (-(s / (2 * t))) * hk d t (WithLp.toLp 2 (Function.update w.ofLp i s)) := by
    ext s; simp
  rw [heq2]
  have hlin : HasDerivAt (fun s : ℝ => -(s / (2 * t))) (-(1 / (2 * t))) (w.ofLp i) :=
    ((hasDerivAt_id (w.ofLp i)).div_const (2 * t)).neg
  have hprod := hlin.mul h1
  have hw_self : WithLp.toLp 2 (Function.update w.ofLp i (w.ofLp i)) = w := by ext j; simp
  rw [hw_self] at hprod; refine hprod.congr_deriv ?_; field_simp [ht.ne']; ring
lemma integral_heatKernel_scaling {d : ℕ} {ε : ℝ} (hε : 0 < ε) (ψ : Sp d → ℝ) :
    ∫ w : Sp d, hk d ε w * ψ w =
      ∫ u : Sp d, hk d 1 u * ψ (sqrt ε • u) := by
  have hrt : 0 < sqrt ε := Real.sqrt_pos.mpr hε; have hfinrank : Module.finrank ℝ (Sp d) = d := finrank_euclideanSpace_fin
  have hsmul := Measure.integral_comp_smul (volume : Measure (Sp d))
    (fun w : Sp d => hk d ε w * ψ w) (sqrt ε)
  rw [hfinrank, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hrt d))] at hsmul
  have hker : ∀ u : Sp d,
      hk d ε (sqrt ε • u) = (sqrt ε ^ d)⁻¹ * hk d 1 u := by
    intro u; rw [hk_pos hε, hk_pos z1, nS, rNN hrt.le, mul_pow, Real.sq_sqrt hε.le]
    have harg : -(ε * ‖u‖ ^ 2) / (4 * ε) = -‖u‖ ^ 2 / (4 * 1) := by field_simp [hε.ne']
    rw [harg]
    have hbase : (4 * piR * ε) ^ (-(d : ℝ) / 2) = (sqrt ε ^ d)⁻¹ * (4 * piR * 1) ^ (-(d : ℝ) / 2) := by
      rw [mul_one, rRM (by positivity : (0 : ℝ) ≤ 4 * piR) hε.le, mul_comm]
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← rRMa hε.le, ← Real.rpow_neg hε.le]; congr 1; ring
    rw [hbase]; ring
  have hlhs : ∫ u : Sp d, hk d ε (sqrt ε • u) * ψ (sqrt ε • u) =
      (sqrt ε ^ d)⁻¹ * ∫ u : Sp d, hk d 1 u * ψ (sqrt ε • u) := by
    simp_rw [hker, mul_assoc]; exact iCM _ _
  rw [hlhs] at hsmul; exact mul_left_cancel₀ (inv_ne_zero (pow_pos hrt d).ne') hsmul.symm
lemma tendsto_heatKernel_conv {d : ℕ} {h : ST d → ℝ}
    (h_cont : Continuous h) {M : ℝ} (h_bdd : ∀ z, ‖h z‖ ≤ M) (y : Sp d) (s : ℝ) :
    Tendsto (fun ε : ℝ => ∫ w : Sp d, hk d ε w * h (y + w, s + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (h (y, s))) := by
  have hM0 : 0 ≤ M := le_trans (nN _) (h_bdd (y, s))
  have hev : (fun ε : ℝ => ∫ w : Sp d, hk d ε w * h (y + w, s + ε)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε : ℝ => ∫ u : Sp d, hk d 1 u * h (y + sqrt ε • u, s + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact integral_heatKernel_scaling hε (fun w => h (y + w, s + ε))
  refine Tendsto.congr' hev.symm ?_; obtain ⟨hint1, hval1⟩ := i_hk (d := d) z1
  have hlim_eq : h (y, s) = ∫ u : Sp d, hk d 1 u * h (y, s) := by rw [iMC, hval1, one_mul]
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => hk d 1 u * M)
    (Eventually.of_forall fun ε => ?_)
    (Eventually.of_forall fun ε => aeA _ fun u => ?_)
    (hint1.mul_const M) (aeA _ fun u => ?_)
  · exact ((c_hk d 1).mul (h_cont.comp ((cC.add ((cC : Continuous (fun _ : Sp d => sqrt ε)).smul cId)).prodMk cC))).aestronglyMeasurable
  · rw [nM, rNN (hk_nn d 1 u)]
    exact mL (h_bdd _) (hk_nn d 1 u)
  · have hsqrt : Tendsto sqrt (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans (by simp)
    have hpt : Tendsto (fun ε : ℝ => (y + sqrt ε • u, s + ε))
        (nhdsWithin 0 (Ioi 0)) (nhds (y, s)) := by
      have h1 : Tendsto (fun ε : ℝ => y + sqrt ε • u) (nhdsWithin 0 (Ioi 0)) (nhds y) := by simpa using (hsqrt.smul_const u).const_add y
      have h2 : Tendsto (fun ε : ℝ => s + ε) (nhdsWithin 0 (Ioi 0)) (nhds s) := by
        have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using h0.const_add s
      exact h1.prodMk_nhds h2
    exact (h_cont.tendsto (y, s) |>.comp hpt).const_mul (hk d 1 u)
lemma heat_spatial_ibp_eq {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ}
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) (y : Space (n + 1)) {t s : ℝ} (ht : s < t) :
    ∫ w : Space (n + 1),
        ((‖w‖ ^ 2 / (4 * (t - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (t - s))) * hk (n + 1) (t - s) w) * φ (y + w, t) =
      ∫ w : Space (n + 1), hk (n + 1) (t - s) w * lapX φ (y + w, t) := by
  set τ₀ : ℝ := t - s
  have hτ₀ : 0 < τ₀ := sub_pos.mpr ht; obtain ⟨_, _, _, hc1, hc2⟩ := tfdp φ; obtain ⟨M_φ, hM_φ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hsum_pde : ∀ w : Space (n + 1),
      ((‖w‖ ^ 2 / (4 * τ₀ ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t) =
      ∑ i : Fin (n + 1), (((w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t) := by
    intro w; rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, EuclideanSpace.norm_sq_eq]; simp only [rNA, sq_abs, mul_one_div]
  simp_rw [hsum_pde, lapX, Finset.mul_sum]
  have hcoord_ibp : ∀ i : Fin (n + 1),
      Integrable (fun w : Space (n + 1) => (((w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t)) volume ∧
      Integrable (fun w : Space (n + 1) => hk (n + 1) τ₀ w * cD2 i (fun x => φ (x, t)) (y + w)) volume ∧
      ∫ w : Space (n + 1), (((w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t) =
        ∫ w : Space (n + 1), hk (n + 1) τ₀ w * cD2 i (fun x => φ (x, t)) (y + w) := by
    intro i; obtain ⟨M1, hM1⟩ := (hc1 i).2.exists_bound_of_continuous (hc1 i).1.continuous; obtain ⟨M2, hM2⟩ := (hc2 i).2.exists_bound_of_continuous (hc2 i).1.continuous; have hM_φ0 : 0 ≤ M_φ := le_trans (nN _) (hM_φ (y, t)); have hM1_0 : 0 ≤ M1 := le_trans (nN _) (hM1 (y, t)); have hM2_0 : 0 ≤ M2 := le_trans (nN _) (hM2 (y, t))
    have hbm := integrable_one_add_norm_sq_mul_exp (d := n + 1) (by positivity : 0 < (4 * τ₀)⁻¹)
    have hker_dom : ∀ w : Space (n + 1),
        hk (n + 1) τ₀ w = (4 * piR * τ₀) ^ (-(((n + 1 : ℕ) : ℝ)) / 2) *
          exp (-(4 * τ₀)⁻¹ * ‖w‖ ^ 2) := fun w => by
      rw [hk_pos hτ₀]; congr 2; ring
    have hwi_le : ∀ w : Space (n + 1), |w.ofLp i| ≤ 1 + ‖w‖ ^ 2 := fun w => by
      have h1 : |w.ofLp i| ≤ ‖w‖ := by simpa [rNA] using PiLp.norm_apply_le w i
      nlinarith [sNN (‖w‖ - 1)]
    have hwi2_le : ∀ w : Space (n + 1), (w.ofLp i) ^ 2 ≤ ‖w‖ ^ 2 := fun w => by
      have h1 : |w.ofLp i| ≤ ‖w‖ := by simpa [rNA] using PiLp.norm_apply_le w i
      nlinarith [sq_abs (w.ofLp i), aN (w.ofLp i)]
    have hi_c2_int : Integrable (fun w : Space (n + 1) =>
        (((w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t)) volume := by
      have hcont : Continuous (fun w : Space (n + 1) =>
          (((w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t)) := by
        have hcoord_c : Continuous (fun w : Space (n + 1) => w.ofLp i) := (EuclideanSpace.proj i).continuous
        exact (((hcoord_c.pow 2).div_const _ |>.sub cC).mul (c_hk (n + 1) τ₀)).mul
          (φ.contDiff.continuous.comp ((cC.add cId).prodMk cC))
      refine (hbm.const_mul ((4 * piR * τ₀) ^ (-(((n + 1 : ℕ) : ℝ)) / 2) * (1 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) * M_φ)).mono' hcont.aestronglyMeasurable (aeA _ fun w => ?_); rw [nM, nM, rNA, rNN (hk_nn _ _ _), hker_dom w]
      have habs : |(w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)| ≤
          (1 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) * (1 + ‖w‖ ^ 2) := by
        have h1 : |(w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)| ≤
            (w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀) := by
          calc |(w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) - 1 / (2 * τ₀)|
              ≤ |(w.ofLp i) ^ 2 / (4 * τ₀ ^ 2)| + |1 / (2 * τ₀)| := abs_sub _ _
            _ = (w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀) := by
                rw [aON (by positivity), aON (by positivity)]
        have h2 : (w.ofLp i) ^ 2 / (4 * τ₀ ^ 2) ≤ ‖w‖ ^ 2 / (4 * τ₀ ^ 2) :=
          div_le_div_of_nonneg_right (hwi2_le w) (by positivity)
        have h3 : ‖w‖ ^ 2 / (4 * τ₀ ^ 2) = (1 / (4 * τ₀ ^ 2)) * ‖w‖ ^ 2 := by ring
        have hpos1 : 0 ≤ 1 / (4 * τ₀ ^ 2) := by positivity
        have hpos2 : 0 ≤ 1 / (2 * τ₀) := by positivity
        nlinarith [sNN ‖w‖]
      have h1 := mLM habs (le_refl ((4 * piR * τ₀) ^ (-(((n + 1 : ℕ) : ℝ)) / 2) *
        exp (-(4 * τ₀)⁻¹ * ‖w‖ ^ 2))) (by positivity) (by positivity)
      have h2 := mLM h1 (hM_φ (y + w, t)) (nN _) (by positivity)
      refine h2.trans (le_of_eq ?_); ring
    have hi_c1_int : Integrable (fun w : Space (n + 1) =>
        (-(w.ofLp i / (2 * τ₀)) * hk (n + 1) τ₀ w) * cD i (fun x => φ (x, t)) (y + w)) volume := by
      have hcont : Continuous (fun w : Space (n + 1) =>
          (-(w.ofLp i / (2 * τ₀)) * hk (n + 1) τ₀ w) * cD i (fun x => φ (x, t)) (y + w)) := by
        have hcoord_c : Continuous (fun w : Space (n + 1) => w.ofLp i) := (EuclideanSpace.proj i).continuous
        exact (((hcoord_c.div_const _).neg).mul (c_hk (n + 1) τ₀)).mul
          ((hc1 i).1.continuous.comp ((cC.add cId).prodMk cC))
      refine (hbm.const_mul ((4 * piR * τ₀) ^ (-(((n + 1 : ℕ) : ℝ)) / 2) * (1 / (2 * τ₀)) * M1)).mono'
          hcont.aestronglyMeasurable (aeA _ fun w => ?_)
      rw [nM, nM, rNA, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * τ₀),
        rNN (hk_nn _ _ _), hker_dom w]
      have h1 : |w.ofLp i| / (2 * τ₀) ≤ (1 / (2 * τ₀)) * (1 + ‖w‖ ^ 2) := by
        rw [div_eq_inv_mul, one_div]; exact mL (hwi_le w) (by positivity)
      have h2 := mLM h1 (le_refl ((4 * piR * τ₀) ^ (-(((n + 1 : ℕ) : ℝ)) / 2) *
        exp (-(4 * τ₀)⁻¹ * ‖w‖ ^ 2))) (by positivity) (by positivity)
      have h3 := mLM h2 (hM1 (y + w, t)) (nN _) (by positivity)
      refine h3.trans (le_of_eq ?_); ring
    have hi_c0_int : Integrable (fun w : Space (n + 1) =>
        hk (n + 1) τ₀ w * cD2 i (fun x => φ (x, t)) (y + w)) volume := by
      obtain ⟨hint, _⟩ := i_hk (d := n + 1) hτ₀
      refine (hint.mul_const M2).mono'
        (((c_hk (n + 1) τ₀).mul ((hc2 i).1.continuous.comp ((cC.add cId).prodMk cC))).aestronglyMeasurable)
        (aeA _ fun w => ?_)
      rw [nM, rNN (hk_nn _ _ _)]; exact mL (hM2 (y + w, t)) (hk_nn _ _ _)
    have hsupp_slice : ∀ (ψ : Space (n + 1) × ℝ → ℝ), HasCompactSupport ψ →
        HasCompactSupport (fun w : Space (n + 1) => ψ (y + w, t)) := by
      intro ψ hψ; obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : Space (n + 1) × ℝ); refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space (n + 1)) (R + ‖y‖)) ?_; intro w hw; have hle := hR (subset_tsupport ψ hw); simp only [Metric.mem_closedBall, dist_zero_right] at hle ⊢; have hny : ‖y + w‖ ≤ R := (le_max_left _ _).trans hle
      calc ‖w‖ = ‖(y + w) - y‖ := by simp
        _ ≤ ‖y + w‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ R + ‖y‖ := by linarith
    have hshift_deriv : ∀ (ψ : Space (n + 1) → ℝ) (w : Space (n + 1)),
        DifferentiableAt ℝ ψ (y + w) →
        HasDerivAt (fun r => ψ (y + WithLp.toLp 2 (Function.update w.ofLp i r)))
          (cD i ψ (y + w)) (w.ofLp i) := by
      intro ψ w hdiff
      have hline : HasDerivAt (fun r : ℝ => (y + w) + (r - w.ofLp i) • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) (w.ofLp i) := by
        simpa using (((hasDerivAt_id (w.ofLp i)).sub_const _).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (y + w)
      have hpt : (y + w) + (w.ofLp i - w.ofLp i) • EuclideanSpace.single i (1 : ℝ) = y + w := by simp
      have hd' : HasFDerivAt ψ (fderiv ℝ ψ (y + w)) ((y + w) + (w.ofLp i - w.ofLp i) • EuclideanSpace.single i (1 : ℝ)) := by rw [hpt]; exact hdiff.hasFDerivAt
      have hcomp := hd'.comp_hasDerivAt (w.ofLp i) hline
      have heq : (fun r : ℝ => ψ ((y + w) + (r - w.ofLp i) • EuclideanSpace.single i (1 : ℝ))) =
          fun r => ψ (y + WithLp.toLp 2 (Function.update w.ofLp i r)) := by
        ext r; rw [update_toLp_eq_add_single, add_assoc]
      simpa only [Function.comp_def, heq, cD] using hcomp
    have hd_shift_φ : ∀ w : Space (n + 1),
        HasDerivAt (fun r => φ (y + WithLp.toLp 2 (Function.update w.ofLp i r), t))
          (cD i (fun x => φ (x, t)) (y + w)) (w.ofLp i) := fun w =>
      hshift_deriv (fun x => φ (x, t)) w
        (((φ.contDiff.differentiable (by simp)).differentiableAt).comp (y + w)
          (differentiableAt_id.prodMk (differentiableAt_const t)))
    have hd_shift_c1 : ∀ w : Space (n + 1),
        HasDerivAt (fun r => cD i (fun x => φ (x, t)) (y + WithLp.toLp 2 (Function.update w.ofLp i r)))
          (cD2 i (fun x => φ (x, t)) (y + w)) (w.ofLp i) := fun w => by
      have hd1 : DifferentiableAt ℝ (fun x : Space (n + 1) => cD i (fun x => φ (x, t)) x) (y + w) := by
        change DifferentiableAt ℝ ((fun z : Space (n + 1) × ℝ => cD i (fun x => φ (x, z.2)) z.1) ∘ (fun x : Space (n + 1) => (x, t))) (y + w)
        exact (((hc1 i).1.differentiable (by simp)).differentiableAt (x := (y + w, t))).comp (y + w)
          (differentiableAt_id.prodMk (differentiableAt_const t))
      exact hshift_deriv (fun x => cD i (fun x => φ (x, t)) x) w hd1
    have hibp1 := integral_space_ibp i
      (fun w => (hasDerivAt_heatKernel_coord hτ₀ i w).2)
      hd_shift_φ (hsupp_slice φ φ.hasCompactSupport) hi_c2_int hi_c1_int
    have hibp2 := integral_space_ibp i
      (fun w => (hasDerivAt_heatKernel_coord hτ₀ i w).1)
      hd_shift_c1 (hsupp_slice _ (hc1 i).2) hi_c1_int hi_c0_int
    refine ⟨hi_c2_int, hi_c0_int, by linarith⟩
  rw [integral_finsetSum _ fun i _ => (hcoord_ibp i).1, integral_finsetSum _ fun i _ => (hcoord_ibp i).2.1]; exact Finset.sum_congr rfl fun i _ => (hcoord_ibp i).2.2
lemma heat_H_hasDerivAt {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ}
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) (y : Space (n + 1)) {s t : ℝ} (ht : s < t) :
    HasDerivAt (fun r : ℝ => ∫ w : Space (n + 1), hk (n + 1) (r - s) w * φ (y + w, r))
      (∫ w : Space (n + 1), hk (n + 1) (t - s) w * (lapX φ (y + w, t) + dt φ (y + w, t))) t := by
  obtain ⟨_, ⟨hdt_cd, hdt_supp, _⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ := tfdp φ; obtain ⟨M_φ, hM_φ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous; obtain ⟨M_dt, hM_dt⟩ := hdt_supp.exists_bound_of_continuous hdt_cd.continuous; obtain ⟨M_lap, hM_lap⟩ := hlap_supp.exists_bound_of_continuous hlap_cd.continuous
  set τ₀ : ℝ := t - s
  have hτ₀ : 0 < τ₀ := sub_pos.mpr ht
  set δ : ℝ := τ₀ / 2
  have hδ : 0 < δ := by positivity
  let F : ℝ → Space (n + 1) → ℝ := fun r w => hk (n + 1) (r - s) w * φ (y + w, r)
  let F' : ℝ → Space (n + 1) → ℝ := fun r w =>
    ((‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))) * hk (n + 1) (r - s) w) * φ (y + w, r) +
    hk (n + 1) (r - s) w * dt φ (y + w, r)
  have hM_φ0 : 0 ≤ M_φ := le_trans (nN _) (hM_φ (y, t)); have hM_dt0 : 0 ≤ M_dt := le_trans (nN _) (hM_dt (y, t))
  set c_ker : ℝ := (4 * piR * δ) ^ (-(((n + 1 : ℕ) : ℝ)) / 2)
  set C_b : ℝ := c_ker * ((1 / (4 * δ ^ 2) + ((n + 1 : ℕ) : ℝ) / (2 * δ)) * M_φ + M_dt)
  have hdom : ∀ w : Space (n + 1), ∀ r ∈ Ioo (t - δ) (t + δ),
      ‖F' r w‖ ≤ C_b * ((1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2)) := by
    intro w r hr
    have hr_lo : δ < r - s := by simp only [δ, τ₀] at hr ⊢; linarith [hr.1]
    have hr_hi : r - s < τ₀ + δ := by simp only [δ, τ₀] at hr ⊢; linarith [hr.2]
    have hr_pos : 0 < r - s := lt_trans hδ hr_lo
    have hker_le : hk (n + 1) (r - s) w ≤ c_ker * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2) := by
      rw [hk_pos hr_pos]
      refine mLM ?_ ?_ (Real.exp_pos _).le (by positivity)
      · simp only [c_ker]
        have hneg : -(((n + 1 : ℕ) : ℝ)) / 2 = -((((n + 1 : ℕ) : ℝ)) / 2) := by ring
        rw [hneg, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity))
      · refine Real.exp_le_exp.mpr ?_
        have h1 : (4 * (τ₀ + δ))⁻¹ ≤ (4 * (r - s))⁻¹ := inv_anti₀ (by positivity) (by linarith)
        have h2 : -(‖w‖ ^ 2) / (4 * (r - s)) = -(4 * (r - s))⁻¹ * ‖w‖ ^ 2 := by ring
        rw [h2]; nlinarith [sNN ‖w‖]
    have hcoeff_le : |‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))| ≤
        (1 / (4 * δ ^ 2) + ((n + 1 : ℕ) : ℝ) / (2 * δ)) * (1 + ‖w‖ ^ 2) := by
      have h1 : ‖w‖ ^ 2 / (4 * (r - s) ^ 2) ≤ (1 / (4 * δ ^ 2)) * ‖w‖ ^ 2 := by
        calc ‖w‖ ^ 2 / (4 * (r - s) ^ 2)
            ≤ ‖w‖ ^ 2 / (4 * δ ^ 2) := div_le_div_of_nonneg_left (sNN _) (by positivity) (by nlinarith)
          _ = (1 / (4 * δ ^ 2)) * ‖w‖ ^ 2 := by ring
      have h2 : ((n + 1 : ℕ) : ℝ) / (2 * (r - s)) ≤ ((n + 1 : ℕ) : ℝ) / (2 * δ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      have h3 : |‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))| ≤
          ‖w‖ ^ 2 / (4 * (r - s) ^ 2) + ((n + 1 : ℕ) : ℝ) / (2 * (r - s)) := by
        calc |‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))|
            ≤ |‖w‖ ^ 2 / (4 * (r - s) ^ 2)| + |((n + 1 : ℕ) : ℝ) / (2 * (r - s))| := abs_sub _ _
          _ = ‖w‖ ^ 2 / (4 * (r - s) ^ 2) + ((n + 1 : ℕ) : ℝ) / (2 * (r - s)) := by
              rw [aON (by positivity), aON (by positivity)]
      have hpos1 : 0 ≤ 1 / (4 * δ ^ 2) := by positivity
      have hpos2 : 0 ≤ ((n + 1 : ℕ) : ℝ) / (2 * δ) := by positivity
      nlinarith [sNN ‖w‖]
    have hterm1 : ‖((‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))) * hk (n + 1) (r - s) w) * φ (y + w, r)‖ ≤
        c_ker * ((1 / (4 * δ ^ 2) + ((n + 1 : ℕ) : ℝ) / (2 * δ)) * M_φ) *
          ((1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2)) := by
      rw [nM, nM, rNA, rNN (hk_nn _ _ _)]
      have h4 := mLM hcoeff_le hker_le (hk_nn _ _ _) (by positivity)
      have h5 := mLM h4 (hM_φ (y + w, r)) (nN _) (by positivity)
      refine h5.trans (le_of_eq ?_); ring
    have hterm2 : ‖hk (n + 1) (r - s) w * dt φ (y + w, r)‖ ≤
        c_ker * M_dt * ((1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2)) := by
      rw [nM, rNN (hk_nn _ _ _)]
      have h4 := mLM hker_le (hM_dt (y + w, r)) (nN _) (by positivity)
      have h5 : exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2) ≤
          (1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [sNN ‖w‖])
      have h6 : c_ker * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2) * M_dt =
          c_ker * M_dt * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2) := by ring
      rw [h6] at h4
      exact h4.trans (mL h5 (by positivity))
    calc ‖F' r w‖
        ≤ ‖((‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))) * hk (n + 1) (r - s) w) * φ (y + w, r)‖ +
          ‖hk (n + 1) (r - s) w * dt φ (y + w, r)‖ := norm_add_le _ _
      _ ≤ C_b * ((1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2)) := by simp only [C_b]; linarith
  have hbound_int : Integrable (fun w : Space (n + 1) => C_b * ((1 + ‖w‖ ^ 2) * exp (-(4 * (τ₀ + δ))⁻¹ * ‖w‖ ^ 2))) volume :=
    (integrable_one_add_norm_sq_mul_exp (by positivity)).const_mul C_b
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := fun r =>
    ((c_hk (n + 1) (r - s)).mul (φ.contDiff.continuous.comp ((cC.add cId).prodMk cC))).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    obtain ⟨hint, _⟩ := i_hk (d := n + 1) hτ₀; refine (hint.mul_const M_φ).mono' (hF_meas t) (aeA _ fun w => ?_); rw [nM, rNN (hk_nn _ _ _)]; exact mL (hM_φ _) (hk_nn _ _ _)
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hc : Continuous (F' t) :=
      ((((continuous_norm.pow 2).div_const _).sub cC).mul (c_hk (n + 1) (t - s))).mul
        (φ.contDiff.continuous.comp ((cC.add cId).prodMk cC))
      |>.add ((c_hk (n + 1) (t - s)).mul (hdt_cd.continuous.comp ((cC.add cId).prodMk cC)))
    exact hc.aestronglyMeasurable
  have hpt_deriv : ∀ w : Space (n + 1), ∀ r ∈ Ioo (t - δ) (t + δ),
      HasDerivAt (fun r => F r w) (F' r w) r := by
    intro w r hr
    have hr_pos : 0 < r - s := by simp only [δ, τ₀] at hr; linarith [hr.1]
    have hker_d : HasDerivAt (fun r : ℝ => hk (n + 1) (r - s) w)
        ((‖w‖ ^ 2 / (4 * (r - s) ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * (r - s))) *
          hk (n + 1) (r - s) w) r := by
      have hsub : HasDerivAt (fun r : ℝ => r - s) 1 r := (hasDerivAt_id r).sub_const s; simpa [Function.comp_def, mul_one] using (hasDerivAt_heatKernel_time hr_pos w).comp r hsub
    have hφ_d : HasDerivAt (fun r : ℝ => φ (y + w, r)) (dt φ (y + w, r)) r := by
      have hdiff : DifferentiableAt ℝ (φ : Space (n + 1) × ℝ → ℝ) (y + w, r) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r (y + w)).prodMk (hasDerivAt_id r))
      have hdt_val : dt φ (y + w, r) = fderiv ℝ (φ : Space (n + 1) × ℝ → ℝ) (y + w, r) (0, 1) := hcomp.deriv; simpa only [Function.comp_def, hdt_val] using hcomp
    exact hker_d.mul hφ_d
  have hpair := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (aeA _ hdom) hbound_int (aeA _ hpt_deriv)
  refine hpair.2.congr_deriv ?_
  have hint_dt : Integrable (fun w : Space (n + 1) => hk (n + 1) τ₀ w * dt φ (y + w, t)) volume := by
    obtain ⟨hint, _⟩ := i_hk (d := n + 1) hτ₀
    refine (hint.mul_const M_dt).mono'
      (((c_hk (n + 1) τ₀).mul (hdt_cd.continuous.comp ((cC.add cId).prodMk cC))).aestronglyMeasurable)
      (aeA _ fun w => ?_)
    rw [nM, rNN (hk_nn _ _ _)]; exact mL (hM_dt _) (hk_nn _ _ _)
  have hint_lap : Integrable (fun w : Space (n + 1) => hk (n + 1) τ₀ w * lapX φ (y + w, t)) volume := by
    obtain ⟨hint, _⟩ := i_hk (d := n + 1) hτ₀
    refine (hint.mul_const M_lap).mono'
      (((c_hk (n + 1) τ₀).mul (hlap_cd.continuous.comp ((cC.add cId).prodMk cC))).aestronglyMeasurable)
      (aeA _ fun w => ?_)
    rw [nM, rNN (hk_nn _ _ _)]; exact mL (hM_lap _) (hk_nn _ _ _)
  have hint_time_part : Integrable (fun w : Space (n + 1) => ((‖w‖ ^ 2 / (4 * τ₀ ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t)) volume :=
    (hpair.1.sub hint_dt).congr (aeA _ fun w => by simp [F', τ₀])
  change ∫ w : Space (n + 1), (((‖w‖ ^ 2 / (4 * τ₀ ^ 2) - ((n + 1 : ℕ) : ℝ) / (2 * τ₀)) * hk (n + 1) τ₀ w) * φ (y + w, t) + hk (n + 1) τ₀ w * dt φ (y + w, t)) =
    ∫ w : Space (n + 1), hk (n + 1) τ₀ w * (lapX φ (y + w, t) + dt φ (y + w, t))
  simp_rw [mul_add]; rw [iA hint_time_part hint_dt, iA hint_lap hint_dt, heat_spatial_ibp_eq φ y ht]
lemma heat_fundamental_identity {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)} {T : ℝ}
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) (y : Sp d) (s : ℝ) (hs : s < T) :
    ∫ t in Ioo s T,
      ∫ w : Sp d, hk d (t - s) w * (lapX φ (y + w, t) + dt φ (y + w, t)) =
    - φ (y, s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨_, ⟨hdt_cd, hdt_supp, _⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ := tfdp φ; obtain ⟨M_φ, hM_φ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous; obtain ⟨M_dt, hM_dt⟩ := hdt_supp.exists_bound_of_continuous hdt_cd.continuous; obtain ⟨M_lap, hM_lap⟩ := hlap_supp.exists_bound_of_continuous hlap_cd.continuous; let H : ℝ → ℝ := fun t => ∫ w : Space (n + 1), hk (n + 1) (t - s) w * φ (y + w, t)
  let H' : ℝ → ℝ := fun t =>
    ∫ w : Space (n + 1), hk (n + 1) (t - s) w * (lapX φ (y + w, t) + dt φ (y + w, t))
  have hH'_bdd : ∀ t : ℝ, s < t → ‖H' t‖ ≤ M_lap + M_dt := by
    intro t ht; obtain ⟨hint, hval⟩ := i_hk (d := n + 1) (sub_pos.mpr ht)
    calc ‖H' t‖
        ≤ ∫ w : Space (n + 1), ‖hk (n + 1) (t - s) w * (lapX φ (y + w, t) + dt φ (y + w, t))‖ :=
          nI _
      _ ≤ ∫ w : Space (n + 1), hk (n + 1) (t - s) w * (M_lap + M_dt) := by
          refine iMnN (aeA _ fun _ => nN _) (hint.mul_const _) (aeA _ fun w => ?_); dsimp only; rw [nM, rNN (hk_nn _ _ _)]
          exact mL ((norm_add_le _ _).trans (add_le_add (hM_lap _) (hM_dt _)))
            (hk_nn _ _ _)
      _ = M_lap + M_dt := by rw [iMC, hval, one_mul]
  have hH'_cont : ContinuousOn H' (Ioi s) := by
    intro t ht
    have heq : ∀ r ∈ Ioi s, H' r =
        ∫ u : Space (n + 1), hk (n + 1) 1 u *
          (lapX φ (y + sqrt (r - s) • u, r) + dt φ (y + sqrt (r - s) • u, r)) := fun r hr =>
      integral_heatKernel_scaling (sub_pos.mpr hr) (fun w => lapX φ (y + w, r) + dt φ (y + w, r))
    obtain ⟨hint1, _⟩ := i_hk (d := n + 1) z1
    have hcont_at : ContinuousAt (fun r => ∫ u : Space (n + 1), hk (n + 1) 1 u *
        (lapX φ (y + sqrt (r - s) • u, r) + dt φ (y + sqrt (r - s) • u, r))) t := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u => hk (n + 1) 1 u * (M_lap + M_dt))
        (Eventually.of_forall fun r' => ?_)
        (Eventually.of_forall fun r' => aeA _ fun u => ?_)
        (hint1.mul_const _) (aeA _ fun u => ?_)
      · exact ((c_hk (n + 1) 1).mul ((hlap_cd.continuous.add hdt_cd.continuous).comp ((cC.add ((cC : Continuous (fun _ : Space (n + 1) => sqrt (r' - s))).smul cId)).prodMk cC))).aestronglyMeasurable
      · rw [nM, rNN (hk_nn _ _ _)]
        exact mL ((norm_add_le _ _).trans (add_le_add (hM_lap _) (hM_dt _)))
          (hk_nn _ _ _)
      · have hc : Continuous (fun r' : ℝ => hk (n + 1) 1 u * (lapX φ (y + sqrt (r' - s) • u, r') + dt φ (y + sqrt (r' - s) • u, r'))) :=
          cC.mul ((hlap_cd.continuous.add hdt_cd.continuous).comp ((cC.add ((Real.continuous_sqrt.comp (cId.sub cC)).smul cC)).prodMk cId))
        exact hc.continuousAt
    exact hcont_at.continuousWithinAt.congr heq (heq t ht)
  have hH'_int_Ioo : IntegrableOn H' (Ioo s T) volume := by
    have hmeas : AEStronglyMeasurable H' (volume.restrict (Ioo s T)) :=
      (hH'_cont.mono (fun r hr => hr.1)).aestronglyMeasurable mIoo
    have hfin : volume (Ioo s T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
    refine (iOC (C := M_lap + M_dt) (hs := hfin.ne)).mono' hmeas ?_
    filter_upwards [aeM mIoo] with r hr
    exact hH'_bdd r hr.1
  have hH_T : H T = 0 := by
    have hφ_T : ∀ w : Space (n + 1), φ (y + w, T) = 0 := fun w =>
      image_eq_zero_of_notMem_tsupport fun hmem => lt_irrefl T (φ.tsupport_subset hmem).2
    simp [H, hφ_T]
  have hFTC : ∀ ε : ℝ, 0 < ε → ε < T - s → ∫ t in Ioo (s + ε) T, H' t = - H (s + ε) := by
    intro ε hε hεT
    have hle : s + ε ≤ T := by linarith
    have hint_iv : IntervalIntegrable H' volume (s + ε) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact hH'_int_Ioo.mono_set (Set.Ioo_subset_Ioo (by linarith) le_rfl)
    have hderiv_iv : ∀ r ∈ Set.uIcc (s + ε) T, HasDerivAt H (H' r) r := by
      intro r hr; rw [Set.uIcc_of_le hle] at hr
      exact heat_H_hasDerivAt φ y (by linarith [hr.1])
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_iv hint_iv; rw [hH_T, zero_sub, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsub; exact hsub
  have hlhs_tend : Tendsto (fun ε : ℝ => ∫ t in Ioo (s + ε) T, H' t)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in Ioo s T, H' t)) := by
    have hev : (fun ε : ℝ => ∫ t in Ioo (s + ε) T, H' t) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun ε : ℝ => ∫ t in Ioo s T, (Ioo (s + ε) T).indicator H' t := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [← integral_indicator mIoo, ← integral_indicator mIoo]; congr 1; ext t
      by_cases ht : t ∈ Ioo (s + ε) T
      · have ht' : t ∈ Ioo s T := ⟨by linarith [ht.1], ht.2⟩
        simp [iM ht, iM ht']
      · by_cases ht' : t ∈ Ioo s T <;> simp [iNM ht, ht']
    refine Tendsto.congr' hev.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖H' t‖)
      (Eventually.of_forall fun ε => hH'_int_Ioo.aestronglyMeasurable.indicator mIoo)
      (Eventually.of_forall fun ε => aeA _ fun t => norm_indicator_le_norm_self _ _)
      hH'_int_Ioo.norm ?_
    filter_upwards [aeM mIoo] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε
    exact (iM (show t ∈ Ioo (s + ε) T from ⟨by linarith [hε.2], ht.2⟩) _).symm
  have hrhs_tend : Tendsto (fun ε : ℝ => - H (s + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (- φ (y, s))) := by
    have h1 := (tendsto_heatKernel_conv φ.contDiff.continuous hM_φ y s).neg; refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [H, add_sub_cancel_left]
  have hev_eq : (fun ε : ℝ => ∫ t in Ioo (s + ε) T, H' t) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε : ℝ => - H (s + ε) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs)] with ε hε
    exact hFTC ε hε.1 hε.2
  exact tendsto_nhds_unique (hlhs_tend.congr' hev_eq) hrhs_tend
noncomputable def vI (d : ℕ) (g : Sp d → ℝ) (z : ST d) : ℝ :=
  if 0 < z.2 then ∫ w : Sp d, hk d z.2 w * g (z.1 - w) else 0
noncomputable def vF (d : ℕ) (F : ST d → ℝ) (z : ST d) : ℝ :=
  ∫ w : ST d, hk d (z.2 - w.2) (z.1 - w.1) * F w
noncomputable def vS (d : ℕ) (g : Sp d → ℝ) (F : ST d → ℝ) (z : ST d) : ℝ :=
  vI d g z + vF d F z
lemma vInit_nonneg {d : ℕ} {g : Sp d → ℝ} (hg : ∀ x, 0 ≤ g x) (z : ST d) :
    0 ≤ vI d g z := by
  unfold vI; split_ifs
  · exact integral_nonneg fun _ => mNN (hk_nn _ _ _) (hg _)
  · exact le_rfl
lemma vForce_nonneg {d : ℕ} {F : ST d → ℝ} (hF : ∀ z, 0 ≤ F z) (z : ST d) :
    0 ≤ vF d F z :=
  integral_nonneg fun _ => mNN (hk_nn _ _ _) (hF _)
lemma vSol_nonneg {d : ℕ} {g : Sp d → ℝ} {F : ST d → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hF : ∀ z, 0 ≤ F z) (z : ST d) :
    0 ≤ vS d g F z :=
  aNN (vInit_nonneg hg z) (vForce_nonneg hF z)
lemma ofReal_vInit_eq_T_init {d : ℕ} {g : Sp d → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    (z : ST d) :
    ofReal (vI d g z) = Ti d (fun y => ofReal (g y)) z := by
  unfold vI Ti
  split_ifs with ht
  · obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cont
    obtain ⟨hint, _⟩ := i_hk (d := d) ht
    have hint_g : Integrable (fun w : Sp d => hk d z.2 w * g (z.1 - w)) volume := by
      refine (hint.mul_const Mg).mono'
        (((c_hk d z.2).mul (hg_cont.comp (cC.sub cId))).aestronglyMeasurable)
        (aeA _ fun w => ?_)
      rw [nM, rNN (hk_nn _ _ _)]; exact mL (hMg _) (hk_nn _ _ _)
    rw [oRI hint_g (aeA _ fun w => mNN (hk_nn _ _ _) (hg_nn _))]
    have h1 : ∀ w : Sp d, ofReal (hk d z.2 w * g (z.1 - w)) =
        ofReal (hk d z.2 w) * ofReal (g (z.1 - w)) := fun w =>
      oRM (hk_nn _ _ _)
    simp_rw [h1]
    have hshift := lintegral_sub_left_eq_self
      (fun u => ofReal (hk d z.2 (z.1 - u)) * ofReal (g u)) (μ := volume) z.1
    simpa only [sub_sub_cancel] using hshift
  · simp
lemma ofReal_vForce_eq_T_force {d : ℕ} (hd : 1 ≤ d) {F : ST d → ℝ}
    (hF_cont : Continuous F) (hF_supp : HasCompactSupport F) (hF_nn : ∀ z, 0 ≤ F z)
    (z : ST d) :
    ofReal (vF d F z) = Tf d (fun w => ofReal (F w)) z := by
  have : (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := vpL d; have : (volume.prod volume : Measure (ST d)).IsAddRightInvariant := vpR d; have : (volume.prod volume : Measure (ST d)).IsNegInvariant := vpN d; obtain ⟨MF, hMF⟩ := hF_supp.exists_bound_of_continuous hF_cont; obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall (0 : ST d)
  set Tmax : ℝ := max 1 (|z.2| + R + 1)
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le z1 (le_max_left _ _)
  have hint_F : Integrable (fun w : ST d => hk d (z.2 - w.2) (z.1 - w.1) * F w)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun w : ST d => hk d (z.2 - w.2) (z.1 - w.1) * F w)
        (volume.prod volume) :=
      (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).mul hF_cont.measurable).aestronglyMeasurable
    have hL1 : ∫⁻ w : ST d, ‖hk d (z.2 - w.2) (z.1 - w.1) * F w‖ₑ ∂(volume.prod volume) < ⊤ := by
      have hdom : ∀ w : ST d,
          ‖hk d (z.2 - w.2) (z.1 - w.1) * F w‖ₑ ≤
          ofReal MF * (if 0 < z.2 - w.2 ∧ z.2 - w.2 < Tmax then
            ofReal (hk d (z.2 - w.2) (z.1 - w.1)) else 0) := by
        intro w; rw [← oRN, nM, rNN (hk_nn _ _ _)]
        by_cases hw_supp : w ∈ tsupport F
        · by_cases hpos : 0 < z.2 - w.2
          · have hw2 : |w.2| ≤ R := by
              have hle := hR hw_supp; simp only [Metric.mem_closedBall, dist_zero_right] at hle; exact (le_max_right _ _).trans hle
            have hlt : z.2 - w.2 < Tmax := by
              have h1 : |z.2 - w.2| ≤ |z.2| + |w.2| := abs_sub _ _; have h2 : |z.2| + R + 1 ≤ Tmax := le_max_right _ _; linarith [le_abs_self (z.2 - w.2)]
            rw [if_pos ⟨hpos, hlt⟩, oRM (hk_nn _ _ _), mul_comm]; exact mul_le_mul' (oRL (hMF w)) le_rfl
          · rw [hk_np (not_lt.mp hpos), zero_mul, oR0]; exact bot_le
        · rw [image_eq_zero_of_notMem_tsupport hw_supp, norm_zero, mul_zero, oR0]; exact bot_le
      have hK_meas : Measurable (fun u : ST d => if 0 < u.2 ∧ u.2 < Tmax then ofReal (hk d u.2 u.1) else 0) :=
        (m_hk d).ennreal_ofReal.ite
          ((isOpen_lt cC cSnd).inter (isOpen_lt cSnd cC)).measurableSet mC
      calc ∫⁻ w : ST d, ‖hk d (z.2 - w.2) (z.1 - w.1) * F w‖ₑ ∂(volume.prod volume)
          ≤ ∫⁻ w : ST d, ofReal MF *
              (if 0 < z.2 - w.2 ∧ z.2 - w.2 < Tmax then ofReal (hk d (z.2 - w.2) (z.1 - w.1)) else 0) ∂(volume.prod volume) :=
            lM hdom
        _ = ofReal MF * ∫⁻ w : ST d,
              (if 0 < z.2 - w.2 ∧ z.2 - w.2 < Tmax then ofReal (hk d (z.2 - w.2) (z.1 - w.1)) else 0) ∂(volume.prod volume) :=
            lCM _ (hK_meas.comp (mC.sub measurable_id))
        _ = ofReal MF * ∫⁻ u : ST d,
              (if 0 < u.2 ∧ u.2 < Tmax then ofReal (hk d u.2 u.1) else 0) ∂(volume.prod volume) := by
            congr 1
            exact lintegral_sub_left_eq_self
              (fun u : ST d => if 0 < u.2 ∧ u.2 < Tmax then ofReal (hk d u.2 u.1) else 0)
              (μ := volume.prod volume) z
        _ < ⊤ := by
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
            have hval := lintegral_heatKernel_rpow_Ioo hd hTmax_pos z1 (by rw [lt_div_iff₀ hd_pos]; linarith)
            simp only [eR1] at hval; rw [hval]; exact eMT oRT oRT
    exact ⟨hmeas, hL1⟩
  unfold vF Tf; rw [mVP, oRI hint_F (aeA _ fun w => mNN (hk_nn _ _ _) (hF_nn w))]; refine lC fun w => oRM (hk_nn _ _ _)
noncomputable def hkT (d : ℕ) (T : ℝ) (u : ST d) : ℝ :=
  if 0 < u.2 ∧ u.2 < T then hk d u.2 u.1 else 0
lemma hkt_nn (d : ℕ) (T : ℝ) (u : ST d) : 0 ≤ hkT d T u := by
  unfold hkT; split_ifs
  · exact hk_nn _ _ _
  · exact le_rfl
lemma integrable_heatKernelTrunc {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) :
    Integrable (hkT d T) (volume.prod volume) ∧
    ∫ u : ST d, hkT d T u ∂(volume.prod volume) = T := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas : Measurable (hkT d T) :=
    (m_hk d).ite
      ((isOpen_lt cC cSnd).inter (isOpen_lt cSnd cC)).measurableSet mC
  have hL1 := lintegral_heatKernel_rpow_Ioo hd hT z1 (by rw [lt_div_iff₀ hd_pos]; linarith)
  simp only [eR1, Real.one_rpow, Real.rpow_one, sub_self, mul_zero, Real.rpow_zero, mul_one, one_mul, sub_zero, div_one] at hL1
  have hlin : ∫⁻ u, ofReal (hkT d T u) ∂(volume.prod volume) = ofReal T := by
    refine (lC fun u => ?_).trans hL1
    unfold hkT; split_ifs <;> simp
  have hint : Integrable (hkT d T) (volume.prod volume) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩; change ∫⁻ u, ‖hkT d T u‖ₑ ∂(volume.prod volume) < ⊤
    have heq : ∀ u, ‖hkT d T u‖ₑ = ofReal (hkT d T u) := fun u => by rw [← oRN, rNN (hkt_nn d T u)]
    simp_rw [heq]; rw [hlin]; exact oRT
  refine ⟨hint, ?_⟩; have h2 := oRI hint (aeA _ (hkt_nn d T)); rw [hlin] at h2; exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hkt_nn d T)) hT.le).mp h2
lemma vForce_eq_trunc {d : ℕ} {T : ℝ} {F : ST d → ℝ}
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    {z : ST d} (hzT : z.2 < T) :
    vF d F z = ∫ u : ST d, hkT d T u * F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume) := by
  have : (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := vpL d; have : (volume.prod volume : Measure (ST d)).IsNegInvariant := vpN d; unfold vF; rw [mVP]
  have hshift := integral_sub_left_eq_self
    (fun u : ST d => hk d u.2 u.1 * F (z.1 - u.1, z.2 - u.2)) (volume.prod volume) z
  have heq1 : (fun w : ST d => hk d (z.2 - w.2) (z.1 - w.1) * F w) =
      fun w => hk d (z - w).2 (z - w).1 * F (z.1 - (z - w).1, z.2 - (z - w).2) := by
    ext w; simp
  rw [heq1, hshift]; refine iCA (aeA _ fun u => ?_); dsimp only [hkT]
  by_cases hu : 0 < u.2 ∧ u.2 < T
  · rw [if_pos hu]
  · rw [if_neg hu, zero_mul]
    by_cases hu0 : 0 < u.2
    · have hgeT : T ≤ u.2 := not_lt.mp (fun h => hu ⟨hu0, h⟩)
      have hF0 : F (z.1 - u.1, z.2 - u.2) = 0 := by
        by_contra hne
        have := (hF_time _ hne).1; linarith
      rw [hF0, mul_zero]
    · rw [hk_np (not_lt.mp hu0), zero_mul]
lemma dx_contDiff_and_supp {d : ℕ} {F : ST d → ℝ}
    (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) :
    ContDiff ℝ ∞ (dx F) ∧ HasCompactSupport (dx F) := by
  have hdx_eq : ∀ z : ST d,
      dx F z = (toD ℝ (Sp d)).symm
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) := by
    intro z
    have hdiff := (hF_cd.differentiable (by simp)).differentiableAt (x := z)
    have hinl : HasFDerivAt (fun x : Sp d => (x, z.2)) (ContinuousLinearMap.inl ℝ (Sp d) ℝ) z.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp : HasFDerivAt (fun x : Sp d => F (x, z.2))
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) z.1 :=
      hdiff.hasFDerivAt.comp z.1 hinl
    simp only [dx, gradient, hcomp.fderiv]
  have hcd : ContDiff ℝ ∞ (dx F) := by
    have heq : dx F = fun z => (toD ℝ (Sp d)).symm
        ((ContinuousLinearMap.compL ℝ (Sp d) (ST d) ℝ (fderiv ℝ F z))
          (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) := by
      ext z; simp [hdx_eq]
    rw [heq]
    exact (toD ℝ (Sp d)).symm.contDiff.comp
      (((ContinuousLinearMap.compL ℝ (Sp d) (ST d) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Sp d) ℝ)).contDiff.comp (hF_cd.fderiv_right (by simp)))
  have hsupp : HasCompactSupport (dx F) :=
    hF_supp.of_isClosed_subset isClosed_closure ((closure_mono fun z hz => by intro h0; apply hz; rw [hdx_eq z, h0]; simp).trans (tsupport_fderiv_subset ℝ))
  exact ⟨hcd, hsupp⟩
lemma vInit_hasGradientAt {d : ℕ} {g : Sp d → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {z : ST d} (hz0 : 0 < z.2) :
    HasGradientAt (fun x => vI d g (x, z.2))
      (∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)) z.1 := by
  obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
  have hdg_cd : ContDiff ℝ ∞ (gradient g) :=
    (toD ℝ (Sp d)).symm.contDiff.comp (hg_cd.fderiv_right (by simp))
  have hdg_supp : HasCompactSupport (gradient g) :=
    hg_supp.of_isClosed_subset isClosed_closure ((closure_mono fun x hx => by intro h0; apply hx; simp [gradient, h0]).trans (tsupport_fderiv_subset ℝ))
  obtain ⟨Mdg, hMdg⟩ := hdg_supp.exists_bound_of_continuous hdg_cd.continuous; obtain ⟨hint, _⟩ := i_hk (d := d) hz0; rw [hasGradientAt_iff_hasFDerivAt]
  have heq_f : (fun x : Sp d => vI d g (x, z.2)) =
      fun x => ∫ w : Sp d, hk d z.2 w * g (x - w) := by
    ext x; exact if_pos hz0
  rw [heq_f]
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (x₀ := z.1)
    (F := fun (x : Sp d) (w : Sp d) => hk d z.2 w * g (x - w))
    (F' := fun (x : Sp d) (w : Sp d) => hk d z.2 w • (toD ℝ (Sp d) (gradient g (x - w))))
    (bound := fun w => hk d z.2 w * Mdg)
    Filter.univ_mem
    (Eventually.of_forall fun x => ((c_hk d z.2).mul (hg_cd.continuous.comp (cC.sub cId))).aestronglyMeasurable)
    ((hint.mul_const Mg).mono' (((c_hk d z.2).mul (hg_cd.continuous.comp (cC.sub cId))).aestronglyMeasurable)
      (aeA _ fun w => by
        rw [nM, rNN (hk_nn _ _ _)]
        exact mL (hMg _) (hk_nn _ _ _)))
    (((c_hk d z.2).smul ((toD ℝ (Sp d)).continuous.comp (hdg_cd.continuous.comp (cC.sub cId)))).aestronglyMeasurable)
    (aeA _ fun w x _ => by
      rw [nS, rNN (hk_nn _ _ _), LinearIsometryEquiv.norm_map]
      exact mL (hMdg _) (hk_nn _ _ _))
    (hint.mul_const Mdg)
    (aeA _ fun w x _ => by
      have hg_d : HasFDerivAt (fun x' : Sp d => g (x' - w))
          (toD ℝ (Sp d) (gradient g (x - w))) x := by
        have h1 := ((hg_cd.differentiable (by simp)).differentiableAt (x := x - w)).hasFDerivAt
        have h2 : HasFDerivAt (fun x' : Sp d => x' - w) (ContinuousLinearMap.id ℝ (Sp d)) x :=
          (hasFDerivAt_id x).sub_const w
        have h3 := h1.comp x h2; rw [ContinuousLinearMap.comp_id] at h3; simpa only [Function.comp_def, gradient, LinearIsometryEquiv.apply_symm_apply] using h3
      exact hg_d.const_mul (hk d z.2 w))
  have hint_g : Integrable (fun w : Sp d => hk d z.2 w • gradient g (z.1 - w)) volume :=
    (hint.mul_const Mdg).mono'
      (((c_hk d z.2).smul (hdg_cd.continuous.comp (cC.sub cId))).aestronglyMeasurable)
      (aeA _ fun w => by
        rw [nS, rNN (hk_nn _ _ _)]
        exact mL (hMdg _) (hk_nn _ _ _))
  have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
  have hmap : ∫ w : Sp d, hk d z.2 w • toD ℝ (Sp d) (gradient g (z.1 - w)) =
      toD ℝ (Sp d) (∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)) := by
    change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun w => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
  rwa [hmap] at hfd
lemma vForce_hasGradientAt {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    {z : ST d} (hzT : z.2 < T) :
    HasGradientAt (fun x => vF d F (x, z.2))
      (∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)) z.1 := by
  obtain ⟨MF, hMF⟩ := hF_supp.exists_bound_of_continuous hF_cd.continuous; obtain ⟨hdF_cd, hdF_supp⟩ := dx_contDiff_and_supp hF_cd hF_supp; obtain ⟨MdF, hMdF⟩ := hdF_supp.exists_bound_of_continuous hdF_cd.continuous; obtain ⟨hKT_int, _⟩ := integrable_heatKernelTrunc hd hT; rw [hasGradientAt_iff_hasFDerivAt]
  have heq_f : (fun x : Sp d => vF d F (x, z.2)) =
      fun x => ∫ u : ST d, hkT d T u * F (x - u.1, z.2 - u.2) ∂(volume.prod volume) := by
    ext x; exact vForce_eq_trunc hF_time hzT
  rw [heq_f]
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.prod volume)
    (x₀ := z.1)
    (F := fun (x : Sp d) (u : ST d) => hkT d T u * F (x - u.1, z.2 - u.2))
    (F' := fun (x : Sp d) (u : ST d) => hkT d T u • (toD ℝ (Sp d) (dx F (x - u.1, z.2 - u.2))))
    (bound := fun u => hkT d T u * MdF)
    Filter.univ_mem
    (Eventually.of_forall fun x => hKT_int.aestronglyMeasurable.mul (hF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd))).aestronglyMeasurable)
    ((hKT_int.mul_const MF).mono' (hKT_int.aestronglyMeasurable.mul (hF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd))).aestronglyMeasurable)
      (aeA _ fun u => by
        rw [nM, rNN (hkt_nn d T u)]
        exact mL (hMF _) (hkt_nn d T u)))
    (hKT_int.aestronglyMeasurable.smul ((toD ℝ (Sp d)).continuous.comp (hdF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd)))).aestronglyMeasurable)
    (aeA _ fun u x _ => by
      rw [nS, rNN (hkt_nn d T u), LinearIsometryEquiv.norm_map]
      exact mL (hMdF _) (hkt_nn d T u))
    (hKT_int.mul_const MdF)
    (aeA _ fun u x _ => by
      have hF_d : HasFDerivAt (fun x' : Sp d => F (x' - u.1, z.2 - u.2))
          (toD ℝ (Sp d) (dx F (x - u.1, z.2 - u.2))) x := by
        have h1 := ((hF_cd.differentiable (by simp)).differentiableAt (x := (x - u.1, z.2 - u.2))).hasFDerivAt
        have h2 : HasFDerivAt (fun x' : Sp d => (x' - u.1, z.2 - u.2))
            (ContinuousLinearMap.inl ℝ (Sp d) ℝ) x :=
          ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const u.1).prodMk (hasFDerivAt_const (z.2 - u.2) x)
        have h3 := h1.comp x h2
        have hinl : HasFDerivAt (fun x' : Sp d => (x', z.2 - u.2))
            (ContinuousLinearMap.inl ℝ (Sp d) ℝ) (x - u.1) :=
          (hasFDerivAt_id (𝕜 := ℝ) (x - u.1)).prodMk (hasFDerivAt_const (z.2 - u.2) (x - u.1))
        have hcomp : HasFDerivAt (fun x' : Sp d => F (x', z.2 - u.2))
            ((fderiv ℝ F (x - u.1, z.2 - u.2)).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ)) (x - u.1) :=
          h1.comp (x - u.1) hinl
        have hdx_pt : toD ℝ (Sp d) (dx F (x - u.1, z.2 - u.2)) =
            (fderiv ℝ F (x - u.1, z.2 - u.2)).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ) := by
          simp only [dx, gradient, hcomp.fderiv, LinearIsometryEquiv.apply_symm_apply]
        simpa only [Function.comp_def, ← hdx_pt] using h3
      exact hF_d.const_mul (hkT d T u))
  have hint_g : Integrable (fun u : ST d => hkT d T u • dx F (z.1 - u.1, z.2 - u.2)) (volume.prod volume) :=
    (hKT_int.mul_const MdF).mono'
      (hKT_int.aestronglyMeasurable.smul (hdF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd))).aestronglyMeasurable)
      (aeA _ fun u => by
        rw [nS, rNN (hkt_nn d T u)]
        exact mL (hMdF _) (hkt_nn d T u))
  have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
  have hmap : ∫ u : ST d, hkT d T u • toD ℝ (Sp d) (dx F (z.1 - u.1, z.2 - u.2)) ∂(volume.prod volume) =
      toD ℝ (Sp d) (∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)) := by
    change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun u => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
  rwa [hmap] at hfd
lemma vSol_hasGradientAt {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    {z : ST d} (hz0 : 0 < z.2) (hzT : z.2 < T) :
    HasGradientAt (fun x => vS d g F (x, z.2))
      ((∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)) +
        (∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume))) z.1 := by
  have h1 := vInit_hasGradientAt hg_cd hg_supp hz0; have h2 := vForce_hasGradientAt hd hT hF_cd hF_supp hF_time hzT; rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢; rw [map_add]; exact h1.add h2
lemma vSbc {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T) :
    (∃ Mv : ℝ, ∀ z : ST d, 0 < z.2 → z.2 < T → ‖vS d g F z‖ ≤ Mv) ∧
    (∃ Mgv : ℝ, ∀ z : ST d, 0 < z.2 → z.2 < T → ‖dx (vS d g F) z‖ ≤ Mgv) ∧
    ContinuousOn (vS d g F) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) ∧
    ContinuousOn (dx (vS d g F)) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) := by
  obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous; obtain ⟨MF, hMF⟩ := hF_supp.exists_bound_of_continuous hF_cd.continuous
  have hdg_cd : ContDiff ℝ ∞ (gradient g) :=
    (toD ℝ (Sp d)).symm.contDiff.comp (hg_cd.fderiv_right (by simp))
  have hdg_supp : HasCompactSupport (gradient g) :=
    hg_supp.of_isClosed_subset isClosed_closure ((closure_mono fun x hx => by intro h0; apply hx; simp [gradient, h0]).trans (tsupport_fderiv_subset ℝ))
  obtain ⟨Mdg, hMdg⟩ := hdg_supp.exists_bound_of_continuous hdg_cd.continuous; obtain ⟨hdF_cd, hdF_supp⟩ := dx_contDiff_and_supp hF_cd hF_supp; obtain ⟨MdF, hMdF⟩ := hdF_supp.exists_bound_of_continuous hdF_cd.continuous; obtain ⟨hKT_int, hKT_val⟩ := integrable_heatKernelTrunc hd hT
  have hv_bdd : ∀ z : ST d, 0 < z.2 → z.2 < T → ‖vS d g F z‖ ≤ Mg + T * MF := by
    intro z hz0 hzT; obtain ⟨hint, hval⟩ := i_hk (d := d) hz0
    have h1 : ‖vI d g z‖ ≤ Mg := by
      rw [vI, if_pos hz0]
      calc ‖∫ w : Sp d, hk d z.2 w * g (z.1 - w)‖
          ≤ ∫ w : Sp d, ‖hk d z.2 w * g (z.1 - w)‖ := nI _
        _ ≤ ∫ w : Sp d, hk d z.2 w * Mg :=
            iMnN (aeA _ fun _ => nN _) (hint.mul_const _)
              (aeA _ fun w => by
                dsimp only; rw [nM, rNN (hk_nn _ _ _)]
                exact mL (hMg _) (hk_nn _ _ _))
        _ = Mg := by rw [iMC, hval, one_mul]
    have h2 : ‖vF d F z‖ ≤ T * MF := by
      rw [vForce_eq_trunc hF_time hzT]
      calc ‖∫ u : ST d, hkT d T u * F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)‖
          ≤ ∫ u : ST d, ‖hkT d T u * F (z.1 - u.1, z.2 - u.2)‖ ∂(volume.prod volume) :=
            nI _
        _ ≤ ∫ u : ST d, hkT d T u * MF ∂(volume.prod volume) :=
            iMnN (aeA _ fun _ => nN _) (hKT_int.mul_const _)
              (aeA _ fun u => by
                dsimp only; rw [nM, rNN (hkt_nn d T u)]
                exact mL (hMF _) (hkt_nn d T u))
        _ = T * MF := by rw [iMC, hKT_val]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hgv_bdd : ∀ z : ST d, 0 < z.2 → z.2 < T → ‖dx (vS d g F) z‖ ≤ Mdg + T * MdF := by
    intro z hz0 hzT
    have hdx_val : dx (vS d g F) z =
        (∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)) +
        (∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)) :=
      (vSol_hasGradientAt hd hT hg_cd hg_supp hF_cd hF_supp hF_time hz0 hzT).gradient
    rw [hdx_val]; obtain ⟨hint, hval⟩ := i_hk (d := d) hz0
    have h1 : ‖∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)‖ ≤ Mdg := by
      calc ‖∫ w : Sp d, hk d z.2 w • gradient g (z.1 - w)‖
          ≤ ∫ w : Sp d, ‖hk d z.2 w • gradient g (z.1 - w)‖ := nI _
        _ ≤ ∫ w : Sp d, hk d z.2 w * Mdg :=
            iMnN (aeA _ fun _ => nN _) (hint.mul_const _)
              (aeA _ fun w => by
                dsimp only; rw [nS, rNN (hk_nn _ _ _)]
                exact mL (hMdg _) (hk_nn _ _ _))
        _ = Mdg := by rw [iMC, hval, one_mul]
    have h2 : ‖∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)‖ ≤ T * MdF := by
      calc ‖∫ u : ST d, hkT d T u • dx F (z.1 - u.1, z.2 - u.2) ∂(volume.prod volume)‖
          ≤ ∫ u : ST d, ‖hkT d T u • dx F (z.1 - u.1, z.2 - u.2)‖ ∂(volume.prod volume) :=
            nI _
        _ ≤ ∫ u : ST d, hkT d T u * MdF ∂(volume.prod volume) :=
            iMnN (aeA _ fun _ => nN _) (hKT_int.mul_const _)
              (aeA _ fun u => by
                dsimp only; rw [nS, rNN (hkt_nn d T u)]
                exact mL (hMdF _) (hkt_nn d T u))
        _ = T * MdF := by rw [iMC, hKT_val]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hv_cont : ContinuousOn (vS d g F) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) := by
    intro z hz; obtain ⟨hint1, _⟩ := i_hk (d := d) z1
    have hv1_c : ContinuousWithinAt (vI d g) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) z := by
      have heq : ∀ z' ∈ (univ : Set (Sp d)) ×ˢ Ioo 0 T,
          vI d g z' = ∫ u : Sp d, hk d 1 u * g (z'.1 - sqrt z'.2 • u) := fun z' hz' => by
        rw [vI, if_pos hz'.2.1]; exact integral_heatKernel_scaling hz'.2.1 (fun w => g (z'.1 - w))
      have ht : ContinuousAt (fun z' : ST d => ∫ u : Sp d, hk d 1 u * g (z'.1 - sqrt z'.2 • u)) z := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => hk d 1 u * Mg)
          (Eventually.of_forall fun z' => ((c_hk d 1).mul (hg_cd.continuous.comp (cC.sub ((cC : Continuous (fun _ : Sp d => sqrt z'.2)).smul cId)))).aestronglyMeasurable)
          (Eventually.of_forall fun z' => aeA _ fun u => by
            rw [nM, rNN (hk_nn _ _ _)]
            exact mL (hMg _) (hk_nn _ _ _))
          (hint1.mul_const Mg) (aeA _ fun u => ?_)
        have hc : Continuous (fun z' : ST d => hk d 1 u * g (z'.1 - sqrt z'.2 • u)) :=
          cC.mul (hg_cd.continuous.comp (cFst.sub ((Real.continuous_sqrt.comp cSnd).smul cC)))
        exact hc.continuousAt
      exact ht.continuousWithinAt.congr heq (heq z hz)
    have hv2_c : ContinuousWithinAt (vF d F) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) z := by
      have ht : ContinuousAt (fun z' : ST d =>
          ∫ u : ST d, hkT d T u * F (z'.1 - u.1, z'.2 - u.2) ∂(volume.prod volume)) z := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => hkT d T u * MF)
          (Eventually.of_forall fun z' => hKT_int.aestronglyMeasurable.mul (hF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd))).aestronglyMeasurable)
          (Eventually.of_forall fun z' => aeA _ fun u => by
            rw [nM, rNN (hkt_nn d T u)]
            exact mL (hMF _) (hkt_nn d T u))
          (hKT_int.mul_const MF) (aeA _ fun u => ?_)
        have hc : Continuous (fun z' : ST d => hkT d T u * F (z'.1 - u.1, z'.2 - u.2)) :=
          cC.mul (hF_cd.continuous.comp ((cFst.sub cC).prodMk (cSnd.sub cC)))
        exact hc.continuousAt
      exact ht.continuousWithinAt.congr (fun z' hz' => vForce_eq_trunc hF_time hz'.2.2)
        (vForce_eq_trunc hF_time hz.2.2)
    exact hv1_c.add hv2_c
  have hgv_cont : ContinuousOn (dx (vS d g F)) ((univ : Set (Sp d)) ×ˢ Ioo 0 T) := by
    intro z hz; obtain ⟨hint1, _⟩ := i_hk (d := d) z1
    have heq_all : ∀ z' ∈ (univ : Set (Sp d)) ×ˢ Ioo 0 T,
        dx (vS d g F) z' =
        (∫ w : Sp d, hk d z'.2 w • gradient g (z'.1 - w)) +
        (∫ u : ST d, hkT d T u • dx F (z'.1 - u.1, z'.2 - u.2) ∂(volume.prod volume)) := fun z' hz' =>
      (vSol_hasGradientAt hd hT hg_cd hg_supp hF_cd hF_supp hF_time hz'.2.1 hz'.2.2).gradient
    have h1_c : ContinuousWithinAt (fun z' : ST d => ∫ w : Sp d, hk d z'.2 w • gradient g (z'.1 - w))
        ((univ : Set (Sp d)) ×ˢ Ioo 0 T) z := by
      have hscale : ∀ z' ∈ (univ : Set (Sp d)) ×ˢ Ioo 0 T,
          (∫ w : Sp d, hk d z'.2 w • gradient g (z'.1 - w)) =
          ∫ u : Sp d, hk d 1 u • gradient g (z'.1 - sqrt z'.2 • u) := by
        intro z' hz'; have hrt : 0 < sqrt z'.2 := Real.sqrt_pos.mpr hz'.2.1
        have hsmul := Measure.integral_comp_smul (volume : Measure (Sp d))
          (fun w : Sp d => hk d z'.2 w • gradient g (z'.1 - w)) (sqrt z'.2)
        rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hrt d))] at hsmul
        have hker : ∀ u : Sp d,
            hk d z'.2 (sqrt z'.2 • u) • gradient g (z'.1 - sqrt z'.2 • u) =
            (sqrt z'.2 ^ d)⁻¹ • (hk d 1 u • gradient g (z'.1 - sqrt z'.2 • u)) := by
          intro u; rw [smul_smul, hk_pos hz'.2.1, hk_pos z1, nS, rNN hrt.le, mul_pow, Real.sq_sqrt hz'.2.1.le]; congr 1
          have harg : -(z'.2 * ‖u‖ ^ 2) / (4 * z'.2) = -‖u‖ ^ 2 / (4 * 1) := by field_simp [hz'.2.1.ne']
          rw [harg, mul_one, rRM (by positivity : (0 : ℝ) ≤ 4 * piR) hz'.2.1.le]
          have heq : z'.2 ^ (-(d : ℝ) / 2) = (sqrt z'.2 ^ d)⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← rRMa hz'.2.1.le, ← Real.rpow_neg hz'.2.1.le]; congr 1; ring
          rw [heq]; ring
        simp_rw [hker] at hsmul; rw [integral_smul] at hsmul; exact smul_right_injective (Sp d) (inv_ne_zero (pow_pos hrt d).ne') hsmul.symm
      have ht : ContinuousAt (fun z' : ST d =>
          ∫ u : Sp d, hk d 1 u • gradient g (z'.1 - sqrt z'.2 • u)) z := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => hk d 1 u * Mdg)
          (Eventually.of_forall fun z' => ((c_hk d 1).smul (hdg_cd.continuous.comp (cC.sub ((cC : Continuous (fun _ : Sp d => sqrt z'.2)).smul cId)))).aestronglyMeasurable)
          (Eventually.of_forall fun z' => aeA _ fun u => by
            rw [nS, rNN (hk_nn _ _ _)]
            exact mL (hMdg _) (hk_nn _ _ _))
          (hint1.mul_const Mdg) (aeA _ fun u => ?_)
        have hc : Continuous (fun z' : ST d => hk d 1 u • gradient g (z'.1 - sqrt z'.2 • u)) :=
          (cC : Continuous (fun _ : ST d => hk d 1 u)).smul
            (hdg_cd.continuous.comp (cFst.sub ((Real.continuous_sqrt.comp cSnd).smul cC)))
        exact hc.continuousAt
      exact ht.continuousWithinAt.congr hscale (hscale z hz)
    have h2_c : ContinuousWithinAt (fun z' : ST d => ∫ u : ST d, hkT d T u • dx F (z'.1 - u.1, z'.2 - u.2) ∂(volume.prod volume))
        ((univ : Set (Sp d)) ×ˢ Ioo 0 T) z := by
      have ht : ContinuousAt (fun z' : ST d =>
          ∫ u : ST d, hkT d T u • dx F (z'.1 - u.1, z'.2 - u.2) ∂(volume.prod volume)) z := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => hkT d T u * MdF)
          (Eventually.of_forall fun z' => hKT_int.aestronglyMeasurable.smul (hdF_cd.continuous.comp ((cC.sub cFst).prodMk (cC.sub cSnd))).aestronglyMeasurable)
          (Eventually.of_forall fun z' => aeA _ fun u => by
            rw [nS, rNN (hkt_nn d T u)]
            exact mL (hMdF _) (hkt_nn d T u))
          (hKT_int.mul_const MdF) (aeA _ fun u => ?_)
        have hc : Continuous (fun z' : ST d => hkT d T u • dx F (z'.1 - u.1, z'.2 - u.2)) :=
          (cC : Continuous (fun _ : ST d => hkT d T u)).smul
            (hdF_cd.continuous.comp ((cFst.sub cC).prodMk (cSnd.sub cC)))
        exact hc.continuousAt
      exact ht.continuousWithinAt
    exact (h1_c.add h2_c).congr heq_all (heq_all z hz)
  exact ⟨⟨Mg + T * MF, hv_bdd⟩, ⟨Mdg + T * MdF, hgv_bdd⟩, hv_cont, hgv_cont⟩
lemma vInit_weak_eval {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ} (hT : 0 < T)
    {g : Space (n + 1) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    ∫ t in Ioo 0 T, ∫ x : Space (n + 1), vI (n + 1) g (x, t) * (lapX φ (x, t) + dt φ (x, t)) =
      - ∫ x in (Ω : Set (Space (n + 1))), g x * φ (x, 0) := by
  obtain ⟨_, ⟨hdt_cd, hdt_supp, _⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ := tfdp φ; obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous; let Ψ : Space (n + 1) × ℝ → ℝ := fun z => lapX φ z + dt φ z; have hΨ_cont : Continuous Ψ := hlap_cd.continuous.add hdt_cd.continuous; have hΨ_supp : HasCompactSupport Ψ := hlap_supp.add hdt_supp; obtain ⟨MΨ, hMΨ⟩ := hΨ_supp.exists_bound_of_continuous hΨ_cont; have hMΨ0 : 0 ≤ MΨ := le_trans (nN _) (hMΨ (0, 0)); have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_supp
  have hslice_t : ∀ t ∈ Ioo 0 T,
      (∫ x : Space (n + 1), vI (n + 1) g (x, t) * Ψ (x, t)) =
      ∫ y : Space (n + 1), g y * (∫ w : Space (n + 1), hk (n + 1) t w * Ψ (y + w, t)) := by
    intro t ht
    have h2d : Integrable (fun p : Space (n + 1) × Space (n + 1) =>
        hk (n + 1) t p.2 * g (p.1 - p.2) * Ψ (p.1, t)) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : Space (n + 1) × Space (n + 1) => hk (n + 1) t p.2 * g (p.1 - p.2) * Ψ (p.1, t)) (volume.prod volume) :=
        (((c_hk (n + 1) t).comp cSnd |>.mul (hg_cd.continuous.comp (cFst.sub cSnd))).mul (hΨ_cont.comp (cFst.prodMk cC))).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_norm, lP _ hmeas.norm.aemeasurable.ennreal_ofReal]; obtain ⟨hint, hval⟩ := i_hk (d := n + 1) ht.1
      have hΨt_int : Integrable (fun x : Space (n + 1) => ‖Ψ (x, t)‖) volume := by
        obtain ⟨R, hR⟩ := hΨ_supp.isBounded.subset_closedBall (0 : Space (n + 1) × ℝ)
        have hsupp_t : HasCompactSupport (fun x : Space (n + 1) => Ψ (x, t)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx => by
            have hle := hR (subset_tsupport Ψ hx); simp only [Metric.mem_closedBall, dist_zero_right] at hle ⊢; exact (le_max_left _ _).trans hle
        exact ((hΨ_cont.comp (cId.prodMk cC)).integrable_of_hasCompactSupport hsupp_t).norm
      calc ∫⁻ x : Space (n + 1), ∫⁻ w : Space (n + 1),
            ofReal ‖hk (n + 1) t w * g (x - w) * Ψ (x, t)‖
          ≤ ∫⁻ x : Space (n + 1), ofReal (Mg * ‖Ψ (x, t)‖) := by
            refine lM fun x => ?_
            calc ∫⁻ w : Space (n + 1), ofReal ‖hk (n + 1) t w * g (x - w) * Ψ (x, t)‖
                ≤ ∫⁻ w : Space (n + 1), ofReal (hk (n + 1) t w * (Mg * ‖Ψ (x, t)‖)) :=
                  lM fun w => oRL (by
                    rw [nM, nM, rNN (hk_nn _ _ _), mul_assoc]
                    exact mL (mR (hMg _) (nN _))
                      (hk_nn _ _ _))
              _ = ofReal (Mg * ‖Ψ (x, t)‖) := by rw [← oRI (hint.mul_const _) (aeA _ fun w => mNN (hk_nn _ _ _) (mNN (le_trans (nN _) (hMg 0)) (nN _))), iMC, hval, one_mul]
        _ < ⊤ := by
            have hfin := (hΨt_int.const_mul Mg).hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hfin
            have heq : ∀ x, ‖Mg * ‖Ψ (x, t)‖‖ = Mg * ‖Ψ (x, t)‖ := fun x =>
              rNN (mNN (le_trans (nN _) (hMg 0)) (nN _))
            simpa only [heq] using hfin
    have hlhs_eq : (∫ x : Space (n + 1), vI (n + 1) g (x, t) * Ψ (x, t)) =
        ∫ x : Space (n + 1), ∫ w : Space (n + 1), hk (n + 1) t w * g (x - w) * Ψ (x, t) := by
      refine iCA (aeA _ fun x => ?_); dsimp only [vI]; rw [if_pos ht.1, ← iMC]
    rw [hlhs_eq, iIS h2d]
    have hshift_x : ∀ w : Space (n + 1),
        (∫ x : Space (n + 1), hk (n + 1) t w * g (x - w) * Ψ (x, t)) =
        ∫ y : Space (n + 1), g y * (hk (n + 1) t w * Ψ (y + w, t)) := fun w => by
      rw [← integral_add_right_eq_self (fun y : Space (n + 1) => hk (n + 1) t w * g (y - w) * Ψ (y, t)) w]; refine iCA (aeA _ fun y => ?_); dsimp only; rw [add_sub_cancel_right]; ring
    simp_rw [hshift_x]
    have h2d_sw : Integrable (fun p : Space (n + 1) × Space (n + 1) =>
        g p.2 * (hk (n + 1) t p.1 * Ψ (p.2 + p.1, t))) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : Space (n + 1) × Space (n + 1) => g p.2 * (hk (n + 1) t p.1 * Ψ (p.2 + p.1, t))) (volume.prod volume) :=
        ((hg_cd.continuous.comp cSnd).mul (((c_hk (n + 1) t).comp cFst).mul (hΨ_cont.comp ((cSnd.add cFst).prodMk cC)))).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_norm, lPS _ hmeas.norm.aemeasurable.ennreal_ofReal]; obtain ⟨hint, hval⟩ := i_hk (d := n + 1) ht.1
      calc ∫⁻ y : Space (n + 1), ∫⁻ w : Space (n + 1),
            ofReal ‖g y * (hk (n + 1) t w * Ψ (y + w, t))‖
          ≤ ∫⁻ y : Space (n + 1), ofReal (‖g y‖ * MΨ) := by
            refine lM fun y => ?_
            calc ∫⁻ w : Space (n + 1), ofReal ‖g y * (hk (n + 1) t w * Ψ (y + w, t))‖
                ≤ ∫⁻ w : Space (n + 1), ofReal (hk (n + 1) t w * (‖g y‖ * MΨ)) :=
                  lM fun w => oRL (by
                    rw [nM, nM, rNN (hk_nn _ _ _)]
                    calc ‖g y‖ * (hk (n + 1) t w * ‖Ψ (y + w, t)‖)
                        = hk (n + 1) t w * (‖g y‖ * ‖Ψ (y + w, t)‖) := by ring
                      _ ≤ hk (n + 1) t w * (‖g y‖ * MΨ) :=
                          mL (mL (hMΨ _) (nN _))
                            (hk_nn _ _ _))
              _ = ofReal (‖g y‖ * MΨ) := by rw [← oRI (hint.mul_const _) (aeA _ fun w => mNN (hk_nn _ _ _) (mNN (nN _) hMΨ0)), iMC, hval, one_mul]
        _ < ⊤ := by
            have hfin := (hg_int.norm.mul_const MΨ).hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hfin
            have heq : ∀ y, ‖‖g y‖ * MΨ‖ = ‖g y‖ * MΨ := fun y =>
              rNN (mNN (nN _) hMΨ0)
            simpa only [heq] using hfin
    rw [iIS h2d_sw]; exact iCA (aeA _ fun y => iCM _ _)
  rw [iSC mIoo hslice_t]
  have hty_int : Integrable (fun p : ℝ × Space (n + 1) => g p.2 * (∫ w : Space (n + 1), hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × Space (n + 1) => g p.2 * (∫ w : Space (n + 1), hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)))
        ((volume.restrict (Ioo 0 T)).prod volume) := by
      have h1 : AEStronglyMeasurable (fun q : (ℝ × Space (n + 1)) × Space (n + 1) => hk (n + 1) q.1.1 q.2 * Ψ (q.1.2 + q.2, q.1.1))
          (((volume.restrict (Ioo 0 T)).prod volume).prod volume) :=
        (((m_hk (n + 1)).comp (mSnd.prodMk (mFst.comp mFst))).mul (hΨ_cont.measurable.comp (((mSnd.comp mFst).add mSnd).prodMk (mFst.comp mFst)))).aestronglyMeasurable
      exact (hg_cd.continuous.measurable.comp mSnd).aestronglyMeasurable.mul h1.integral_prod_right'
    have hfin_Ioo : volume (Ioo 0 T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
    have hdom_int : Integrable (fun p : ℝ × Space (n + 1) => MΨ * ‖g p.2‖)
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      (iOC (C := MΨ) (hs := hfin_Ioo.ne)).mul_prod hg_int.norm
    refine hdom_int.mono' hmeas ?_
    filter_upwards [qFst.ae (aeM mIoo)] with p hp
    obtain ⟨hint, hval⟩ := i_hk (d := n + 1) hp.1; rw [nM]
    have hinner : ‖∫ w : Space (n + 1), hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)‖ ≤ MΨ := by
      calc ‖∫ w : Space (n + 1), hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)‖
          ≤ ∫ w : Space (n + 1), ‖hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)‖ := nI _
        _ ≤ ∫ w : Space (n + 1), hk (n + 1) p.1 w * MΨ :=
            iMnN (aeA _ fun _ => nN _) (hint.mul_const _)
              (aeA _ fun w => by
                dsimp only; rw [nM, rNN (hk_nn _ _ _)]
                exact mL (hMΨ _) (hk_nn _ _ _))
        _ = MΨ := by rw [iMC, hval, one_mul]
    calc ‖g p.2‖ * ‖∫ w : Space (n + 1), hk (n + 1) p.1 w * Ψ (p.2 + w, p.1)‖
        ≤ ‖g p.2‖ * MΨ := mL hinner (nN _)
      _ = MΨ * ‖g p.2‖ := mul_comm _ _
  rw [iIS hty_int]
  have hpull : (∫ y : Space (n + 1), ∫ t in Ioo 0 T, g y * (∫ w : Space (n + 1), hk (n + 1) t w * Ψ (y + w, t))) =
      ∫ y : Space (n + 1), g y * (- φ (y, 0)) := by
    refine iCA (aeA _ fun y => ?_); dsimp only; rw [iCM]; congr 1; simpa only [sub_zero] using heat_fundamental_identity (Nat.succ_pos n) φ y 0 hT
  rw [hpull]; simp_rw [mul_neg]; rw [integral_neg]; congr 1; rw [← integral_indicator Ω.isOpen.measurableSet]; refine iCA (aeA _ fun y => ?_)
  by_cases hy : y ∈ (Ω : Set (Space (n + 1)))
  · rw [iM hy]
  · rw [iNM hy]
    dsimp only; have h0 : φ (y, 0) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (φ.tsupport_subset hm).1; rw [h0, mul_zero]
lemma vForce_weak_eval {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ} (hT : 0 < T)
    {F : Space (n + 1) × ℝ → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : Space (n + 1) × ℝ, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ))
    (hint_force : Integrable (fun z => vF (n + 1) F z * (lapX φ z + dt φ z)) (volume.prod (volume.restrict (Ioo 0 T)))) :
    ∫ t in Ioo 0 T, ∫ x : Space (n + 1), vF (n + 1) F (x, t) * (lapX φ (x, t) + dt φ (x, t)) =
      - ∫ z in (cylinder Ω T : Set (Space (n + 1) × ℝ)), F z * φ z := by
  obtain ⟨_, ⟨hdt_cd, hdt_supp, _⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ := tfdp φ; let Ψ : Space (n + 1) × ℝ → ℝ := fun z => lapX φ z + dt φ z; have hΨ_cont : Continuous Ψ := hlap_cd.continuous.add hdt_cd.continuous; have hΨ_supp : HasCompactSupport Ψ := hlap_supp.add hdt_supp; obtain ⟨MΨ, hMΨ⟩ := hΨ_supp.exists_bound_of_continuous hΨ_cont; have hMΨ0 : 0 ≤ MΨ := le_trans (nN _) (hMΨ (0, 0))
  have hF_int : Integrable F (volume.prod volume) := by rw [← mVP]; exact hF_cd.continuous.integrable_of_hasCompactSupport hF_supp
  have h4d : Integrable (fun p : (Space (n + 1) × ℝ) × (Space (n + 1) × ℝ) => hk (n + 1) (p.1.2 - p.2.2) (p.1.1 - p.2.1) * F p.2 * Ψ p.1)
      ((volume.prod (volume.restrict (Ioo 0 T))).prod (volume.prod volume)) := by
    have hmeas : AEStronglyMeasurable (fun p : (Space (n + 1) × ℝ) × (Space (n + 1) × ℝ) => hk (n + 1) (p.1.2 - p.2.2) (p.1.1 - p.2.1) * F p.2 * Ψ p.1)
        ((volume.prod (volume.restrict (Ioo 0 T))).prod (volume.prod volume)) :=
      ((((m_hk (n + 1)).comp (((mFst.comp mFst).sub (mFst.comp mSnd)).prodMk ((mSnd.comp mFst).sub (mSnd.comp mSnd)))).mul (hF_cd.continuous.measurable.comp mSnd)).mul (hΨ_cont.measurable.comp mFst)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_norm, lPS _ hmeas.norm.aemeasurable.ennreal_ofReal]
    have hinner_le : ∀ w : Space (n + 1) × ℝ,
        (∫⁻ z : Space (n + 1) × ℝ, ofReal ‖hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z‖ ∂(volume.prod (volume.restrict (Ioo 0 T)))) ≤
        ofReal (T * MΨ * ‖F w‖) := by
      intro w
      have hmw : Measurable (fun z : Space (n + 1) × ℝ => ofReal ‖hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z‖) :=
        ((((m_hk (n + 1)).comp ((mFst.sub mC).prodMk (mSnd.sub mC))).mul mC).mul hΨ_cont.measurable).norm.ennreal_ofReal
      rw [lPS _ hmw.aemeasurable]
      have hslice : ∀ t : ℝ,
          (∫⁻ x : Space (n + 1), ofReal ‖hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)‖) ≤
          ofReal (MΨ * ‖F w‖) := by
        intro t
        by_cases htw : 0 < t - w.2
        · obtain ⟨hint, hval⟩ := i_hk (d := n + 1) htw
          calc ∫⁻ x : Space (n + 1), ofReal ‖hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)‖
              ≤ ∫⁻ x : Space (n + 1), ofReal (hk (n + 1) (t - w.2) (x - w.1) * (MΨ * ‖F w‖)) :=
                lM fun x => oRL (by
                  rw [nM, nM, rNN (hk_nn _ _ _)]
                  calc hk (n + 1) (t - w.2) (x - w.1) * ‖F w‖ * ‖Ψ (x, t)‖
                      = hk (n + 1) (t - w.2) (x - w.1) * (‖Ψ (x, t)‖ * ‖F w‖) := by ring
                    _ ≤ hk (n + 1) (t - w.2) (x - w.1) * (MΨ * ‖F w‖) :=
                        mL (mR (hMΨ _) (nN _))
                          (hk_nn _ _ _))
            _ = ∫⁻ u : Space (n + 1), ofReal (hk (n + 1) (t - w.2) u * (MΨ * ‖F w‖)) :=
                lintegral_sub_right_eq_self (μ := volume)
                  (fun u => ofReal (hk (n + 1) (t - w.2) u * (MΨ * ‖F w‖))) w.1
            _ = ofReal (MΨ * ‖F w‖) := by rw [← oRI (hint.mul_const _) (aeA _ fun u => mNN (hk_nn _ _ _) (mNN hMΨ0 (nN _))), iMC, hval, one_mul]
        · simp [hk_np (not_lt.mp htw)]
      calc ∫⁻ t in Ioo 0 T, ∫⁻ x : Space (n + 1),
            ofReal ‖hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)‖
          ≤ ∫⁻ _t in Ioo 0 T, ofReal (MΨ * ‖F w‖) := lM hslice
        _ = ofReal (T * MΨ * ‖F w‖) := by
            rw [lintegral_const, mRA, Real.volume_Ioo, sub_zero, ← oRM (mNN hMΨ0 (nN _))]; congr 1; ring
    calc ∫⁻ w : Space (n + 1) × ℝ, ∫⁻ z : Space (n + 1) × ℝ,
          ofReal ‖hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z‖
          ∂(volume.prod (volume.restrict (Ioo 0 T))) ∂(volume.prod volume)
        ≤ ∫⁻ w : Space (n + 1) × ℝ, ofReal (T * MΨ * ‖F w‖) ∂(volume.prod volume) :=
          lM hinner_le
      _ < ⊤ := by
          have hfin := (hF_int.norm.const_mul (T * MΨ)).hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hfin
          have heq : ∀ w, ‖T * MΨ * ‖F w‖‖ = T * MΨ * ‖F w‖ := fun w =>
            rNN (mNN (mNN hT.le hMΨ0) (nN _))
          simpa only [heq] using hfin
  have hstep1 : (∫ t in Ioo 0 T, ∫ x : Space (n + 1), vF (n + 1) F (x, t) * Ψ (x, t)) =
      ∫ z : Space (n + 1) × ℝ, ∫ w : Space (n + 1) × ℝ,
        hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z ∂(volume.prod volume)
        ∂(volume.prod (volume.restrict (Ioo 0 T))) := by
    rw [← integral_prod_symm _ hint_force]; refine iCA (aeA _ fun z => ?_); dsimp only [vF]; rw [mVP, ← iMC]
  rw [hstep1, iIS h4d]
  have hinner_w : ∀ w : Space (n + 1) × ℝ,
      (∫ z : Space (n + 1) × ℝ, hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z ∂(volume.prod (volume.restrict (Ioo 0 T)))) =
      - (F w * φ w) := by
    intro w
    by_cases hFw : F w = 0
    · simp [hFw]
    have hw_time : 0 < w.2 ∧ w.2 < T := hF_time w hFw
    have hslice_int : Integrable (fun z : Space (n + 1) × ℝ => hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z)
        (volume.prod (volume.restrict (Ioo 0 T))) := by
      have hmeas : AEStronglyMeasurable (fun z : Space (n + 1) × ℝ => hk (n + 1) (z.2 - w.2) (z.1 - w.1) * F w * Ψ z)
          (volume.prod (volume.restrict (Ioo 0 T))) :=
        ((((m_hk (n + 1)).comp ((mFst.sub mC).prodMk (mSnd.sub mC))).mul mC).mul hΨ_cont.measurable).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_norm, lPS _ hmeas.norm.aemeasurable.ennreal_ofReal]
      calc ∫⁻ t in Ioo 0 T, ∫⁻ x : Space (n + 1),
            ofReal ‖hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)‖
          ≤ ∫⁻ _t in Ioo 0 T, ofReal (MΨ * ‖F w‖) := by
            refine lM fun t => ?_
            by_cases htw : 0 < t - w.2
            · obtain ⟨hint, hval⟩ := i_hk (d := n + 1) htw
              calc ∫⁻ x : Space (n + 1), ofReal ‖hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)‖
                  ≤ ∫⁻ x : Space (n + 1), ofReal (hk (n + 1) (t - w.2) (x - w.1) * (MΨ * ‖F w‖)) :=
                    lM fun x => oRL (by
                      rw [nM, nM, rNN (hk_nn _ _ _)]
                      calc hk (n + 1) (t - w.2) (x - w.1) * ‖F w‖ * ‖Ψ (x, t)‖
                          = hk (n + 1) (t - w.2) (x - w.1) * (‖Ψ (x, t)‖ * ‖F w‖) := by ring
                        _ ≤ hk (n + 1) (t - w.2) (x - w.1) * (MΨ * ‖F w‖) :=
                            mL (mR (hMΨ _) (nN _))
                              (hk_nn _ _ _))
                _ = ∫⁻ u : Space (n + 1), ofReal (hk (n + 1) (t - w.2) u * (MΨ * ‖F w‖)) :=
                    lintegral_sub_right_eq_self (μ := volume)
                      (fun u => ofReal (hk (n + 1) (t - w.2) u * (MΨ * ‖F w‖))) w.1
                _ = ofReal (MΨ * ‖F w‖) := by rw [← oRI (hint.mul_const _) (aeA _ fun u => mNN (hk_nn _ _ _) (mNN hMΨ0 (nN _))), iMC, hval, one_mul]
            · simp [hk_np (not_lt.mp htw)]
        _ < ⊤ := by
            rw [lintegral_const, mRA, Real.volume_Ioo]; exact eMT oRT oRT
    rw [integral_prod_symm _ hslice_int]
    have hinner_t : ∀ t ∈ Ioo 0 T,
        (∫ x : Space (n + 1), hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t)) =
        F w * ((Ioo w.2 T).indicator (fun t =>
          ∫ u : Space (n + 1), hk (n + 1) (t - w.2) u * Ψ (w.1 + u, t)) t) := by
      intro t ht
      by_cases htw : w.2 < t
      · rw [iM (show t ∈ Ioo w.2 T from ⟨htw, ht.2⟩), ← iCM]
        have hsh := integral_add_left_eq_self (μ := volume) (fun u : Space (n + 1) => hk (n + 1) (t - w.2) (u - w.1) * F w * Ψ (u, t)) w.1; rw [← hsh]; refine iCA (aeA _ fun u => ?_); simp only [add_sub_cancel_left]; ring
      · rw [iNM (fun h => htw h.1), mul_zero]
        have h0 : ∀ x, hk (n + 1) (t - w.2) (x - w.1) * F w * Ψ (x, t) = 0 := fun x => by rw [hk_np (sub_nonpos.mpr (not_lt.mp htw))]; simp
        simp [h0]
    rw [iSC mIoo hinner_t, iCM, ← integral_indicator mIoo]
    have hind_eq : (Ioo 0 T).indicator ((Ioo w.2 T).indicator (fun t => ∫ u : Space (n + 1), hk (n + 1) (t - w.2) u * Ψ (w.1 + u, t))) =
        (Ioo w.2 T).indicator (fun t => ∫ u : Space (n + 1), hk (n + 1) (t - w.2) u * Ψ (w.1 + u, t)) := by
      ext t
      by_cases ht : t ∈ Ioo w.2 T
      · have ht0 : t ∈ Ioo 0 T := ⟨lt_trans hw_time.1 ht.1, ht.2⟩
        simp [iM ht, iM ht0]
      · by_cases ht0 : t ∈ Ioo 0 T <;> simp [iNM ht, ht0]
    rw [hind_eq, integral_indicator mIoo, heat_fundamental_identity (Nat.succ_pos n) φ w.1 w.2 hw_time.2]; ring
  simp_rw [hinner_w, integral_neg]; congr 1; rw [← mVP, ← integral_indicator (cylinder Ω T).isOpen.measurableSet]; refine iCA (aeA _ fun w => ?_)
  by_cases hw : w ∈ (cylinder Ω T : Set (Space (n + 1) × ℝ))
  · rw [iM hw]
  · rw [iNM hw]
    by_cases hFw : F w = 0
    · simp [hFw]
    · have hw_time : 0 < w.2 ∧ w.2 < T := hF_time w hFw
      have hx : w.1 ∉ (Ω : Set (Space (n + 1))) := fun hx => hw ⟨hx, hw_time⟩; have hφ0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm).1; dsimp only; rw [hφ0, mul_zero]
lemma vSol_slice_coord_ibp {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ} (hT : 0 < T)
    {g : Space (n + 1) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : Space (n + 1) × ℝ → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : Space (n + 1) × ℝ, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin (n + 1))
    {Mv Mgv : ℝ}
    (hMv : ∀ z : Space (n + 1) × ℝ, 0 < z.2 → z.2 < T → ‖vS (n + 1) g F z‖ ≤ Mv)
    (hMgv : ∀ z : Space (n + 1) × ℝ, 0 < z.2 → z.2 < T → ‖dx (vS (n + 1) g F) z‖ ≤ Mgv)
    (hv_cont : ContinuousOn (vS (n + 1) g F) ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T))
    (hgv_cont : ContinuousOn (dx (vS (n + 1) g F)) ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T)) :
    Integrable (fun x : Space (n + 1) => cD i (fun x => vS (n + 1) g F (x, t)) x * cD i (fun x => φ (x, t)) x) volume ∧
    Integrable (fun x : Space (n + 1) => vS (n + 1) g F (x, t) * cD2 i (fun x => φ (x, t)) x) volume ∧
    ∫ x : Space (n + 1), cD i (fun x => vS (n + 1) g F (x, t)) x *
      cD i (fun x => φ (x, t)) x =
    - ∫ x : Space (n + 1), vS (n + 1) g F (x, t) * cD2 i (fun x => φ (x, t)) x := by
  obtain ⟨_, _, _, hc1, hc2⟩ := tfdp φ
  have hsupp_slice : ∀ (ψ : Space (n + 1) × ℝ → ℝ), HasCompactSupport ψ →
      HasCompactSupport (fun x : Space (n + 1) => ψ (x, t)) := by
    intro ψ hψ; obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : Space (n + 1) × ℝ); refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space (n + 1)) R) ?_; intro x hx; have hle := hR (subset_tsupport ψ hx); simp only [Metric.mem_closedBall, dist_zero_right] at hle ⊢; exact (le_max_left _ _).trans hle
  have hsc1 : HasCompactSupport (fun x : Space (n + 1) => cD i (fun x => φ (x, t)) x) :=
    hsupp_slice (fun z => cD i (fun x => φ (x, z.2)) z.1) (hc1 i).2
  have hsc2 : HasCompactSupport (fun x : Space (n + 1) => cD2 i (fun x => φ (x, t)) x) :=
    hsupp_slice (fun z => cD2 i (fun x => φ (x, z.2)) z.1) (hc2 i).2
  have hcv : Continuous (fun x : Space (n + 1) => vS (n + 1) g F (x, t)) :=
    hv_cont.comp_continuous (cId.prodMk cC) (fun x => ⟨trivial, ht⟩)
  have hcgv : Continuous (fun x : Space (n + 1) => dx (vS (n + 1) g F) (x, t)) :=
    hgv_cont.comp_continuous (cId.prodMk cC) (fun x => ⟨trivial, ht⟩)
  have hcdv_eq : ∀ x : Space (n + 1), cD i (fun x => vS (n + 1) g F (x, t)) x =
      inner ℝ (dx (vS (n + 1) g F) (x, t)) (EuclideanSpace.single i (1 : ℝ)) := fun x => by
    rw [dx, inner_gradient_left, cD]
  have hcdv_cont : Continuous (fun x : Space (n + 1) => cD i (fun x => vS (n + 1) g F (x, t)) x) := by simp_rw [hcdv_eq]; exact hcgv.inner cC
  have hc1_c : Continuous (fun x : Space (n + 1) => cD i (fun x => φ (x, t)) x) :=
    (hc1 i).1.continuous.comp (cId.prodMk cC)
  have hc2_c : Continuous (fun x : Space (n + 1) => cD2 i (fun x => φ (x, t)) x) :=
    (hc2 i).1.continuous.comp (cId.prodMk cC)
  have hi1 : Integrable (fun x : Space (n + 1) => cD i (fun x => vS (n + 1) g F (x, t)) x *
      cD i (fun x => φ (x, t)) x) volume := by
    refine ((hc1_c.integrable_of_hasCompactSupport hsc1).norm.const_mul Mgv).mono'
      (hcdv_cont.mul hc1_c).aestronglyMeasurable (aeA _ fun x => ?_)
    rw [nM, hcdv_eq x]
    have h1 : ‖inner ℝ (dx (vS (n + 1) g F) (x, t)) (EuclideanSpace.single i (1 : ℝ))‖ ≤ Mgv := by
      have ha := abs_real_inner_le_norm (dx (vS (n + 1) g F) (x, t)) (EuclideanSpace.single i (1 : ℝ))
      have hsn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [← rNA, hsn, mul_one] at ha; exact ha.trans (hMgv (x, t) ht.1 ht.2)
    exact mR h1 (nN _)
  have hi2 : Integrable (fun x : Space (n + 1) => vS (n + 1) g F (x, t) *
      cD2 i (fun x => φ (x, t)) x) volume := by
    refine ((hc2_c.integrable_of_hasCompactSupport hsc2).norm.const_mul Mv).mono'
      (hcv.mul hc2_c).aestronglyMeasurable (aeA _ fun x => ?_)
    rw [nM]; exact mR (hMv (x, t) ht.1 ht.2) (nN _)
  have hdiff_v : ∀ x : Space (n + 1), DifferentiableAt ℝ (fun x => vS (n + 1) g F (x, t)) x := fun x =>
    (vSol_hasGradientAt (d := n + 1) (z := (x, t)) (Nat.succ_pos n) hT hg_cd hg_supp hF_cd hF_supp hF_time ht.1 ht.2).differentiableAt
  have hdiff_c1 : ∀ x : Space (n + 1), DifferentiableAt ℝ (fun x => cD i (fun x => φ (x, t)) x) x := fun x => by
    change DifferentiableAt ℝ ((fun z : Space (n + 1) × ℝ => cD i (fun x => φ (x, z.2)) z.1) ∘ (fun x : Space (n + 1) => (x, t))) x
    exact (((hc1 i).1.differentiable (by simp)).differentiableAt (x := (x, t))).comp x
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hibp := integral_space_ibp i
    (fun x => hasDerivAt_update_of_differentiableAt i (hdiff_v x))
    (fun x => hasDerivAt_update_of_differentiableAt i (hdiff_c1 x))
    hsc1 hi1 hi2
  exact ⟨hi1, hi2, hibp⟩
lemma vSol_slice_ibp {n : ℕ} {Ω : Opens (Space (n + 1))} {T : ℝ} (hT : 0 < T)
    {g : Space (n + 1) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : Space (n + 1) × ℝ → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : Space (n + 1) × ℝ, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x : Space (n + 1), inner ℝ (dx (vS (n + 1) g F) (x, t)) (dx φ (x, t)) - vS (n + 1) g F (x, t) * dt φ (x, t)) =
      - ∫ x : Space (n + 1), vS (n + 1) g F (x, t) * (lapX φ (x, t) + dt φ (x, t)) := by
  obtain ⟨⟨Mv, hMv⟩, ⟨Mgv, hMgv⟩, hv_cont, hgv_cont⟩ :=
    vSbc (Nat.succ_pos n) hT hg_cd hg_supp hF_cd hF_supp hF_time
  obtain ⟨⟨hdx_cd, hdx_supp, _⟩, ⟨hdt_cd, hdt_supp, _⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ :=
    tfdp φ
  have hsupp_slice : ∀ {E : Type} [Zero E] (ψ : Space (n + 1) × ℝ → E), HasCompactSupport ψ →
      HasCompactSupport (fun x : Space (n + 1) => ψ (x, t)) := by
    intro E _ ψ hψ; obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : Space (n + 1) × ℝ); refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space (n + 1)) R) ?_; intro x hx; have hle := hR (subset_tsupport ψ hx); simp only [Metric.mem_closedBall, dist_zero_right] at hle ⊢; exact (le_max_left _ _).trans hle
  have hcv : Continuous (fun x : Space (n + 1) => vS (n + 1) g F (x, t)) :=
    hv_cont.comp_continuous (cId.prodMk cC) (fun x => ⟨trivial, ht⟩)
  have hcgv : Continuous (fun x : Space (n + 1) => dx (vS (n + 1) g F) (x, t)) :=
    hgv_cont.comp_continuous (cId.prodMk cC) (fun x => ⟨trivial, ht⟩)
  have hint_t1 : Integrable (fun x : Space (n + 1) => inner ℝ (dx (vS (n + 1) g F) (x, t)) (dx φ (x, t))) volume := by
    have hcdx : Continuous (fun x : Space (n + 1) => dx φ (x, t)) :=
      hdx_cd.continuous.comp (cId.prodMk cC)
    refine ((hcdx.integrable_of_hasCompactSupport (hsupp_slice _ hdx_supp)).norm.const_mul Mgv).mono'
      (hcgv.inner hcdx).aestronglyMeasurable (aeA _ fun x => ?_)
    have h1 := abs_real_inner_le_norm (dx (vS (n + 1) g F) (x, t)) (dx φ (x, t)); rw [← rNA] at h1; exact h1.trans (mR (hMgv (x, t) ht.1 ht.2) (nN _))
  have hint_t2 : Integrable (fun x : Space (n + 1) => vS (n + 1) g F (x, t) * dt φ (x, t)) volume := by
    have hcdt : Continuous (fun x : Space (n + 1) => dt φ (x, t)) :=
      hdt_cd.continuous.comp (cId.prodMk cC)
    refine ((hcdt.integrable_of_hasCompactSupport (hsupp_slice _ hdt_supp)).norm.const_mul Mv).mono'
      (hcv.mul hcdt).aestronglyMeasurable (aeA _ fun x => by rw [nM]; exact mR (hMv (x, t) ht.1 ht.2) (nN _))
  have hint_tlap : Integrable (fun x : Space (n + 1) => vS (n + 1) g F (x, t) * lapX φ (x, t)) volume := by
    have hclap : Continuous (fun x : Space (n + 1) => lapX φ (x, t)) :=
      hlap_cd.continuous.comp (cId.prodMk cC)
    refine ((hclap.integrable_of_hasCompactSupport (hsupp_slice _ hlap_supp)).norm.const_mul Mv).mono'
      (hcv.mul hclap).aestronglyMeasurable (aeA _ fun x => by rw [nM]; exact mR (hMv (x, t) ht.1 ht.2) (nN _))
  have hgrad_ibp : ∫ x : Space (n + 1), inner ℝ (dx (vS (n + 1) g F) (x, t)) (dx φ (x, t)) =
      - ∫ x : Space (n + 1), vS (n + 1) g F (x, t) * lapX φ (x, t) := by
    have hinner_eq : ∀ x : Space (n + 1),
        inner ℝ (dx (vS (n + 1) g F) (x, t)) (dx φ (x, t)) =
        ∑ i : Fin (n + 1), cD i (fun x => vS (n + 1) g F (x, t)) x *
          cD i (fun x => φ (x, t)) x := fun x =>
      inner_gradient_eq_sum_coordDeriv (fun x => vS (n + 1) g F (x, t)) (fun x => φ (x, t)) x
    simp_rw [hinner_eq, lapX, Finset.mul_sum]; have hterm := fun i => vSol_slice_coord_ibp hT hg_cd hg_supp hF_cd hF_supp hF_time φ ht i hMv hMgv hv_cont hgv_cont; have hsum1 := integral_finsetSum (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => (hterm i).1); have hsum2 := integral_finsetSum (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => (hterm i).2.1); rw [hsum1, hsum2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => (hterm i).2.2
  rw [iS hint_t1 hint_t2, hgrad_ibp]; simp only [mul_add]; rw [iA hint_tlap hint_t2]; ring
lemma vSol_weak_heat_eq {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)} {T : ℝ} (hT : 0 < T)
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    (φ : 𝓓(beforeFinalTime Ω T, ℝ)) :
    (∫ z in (cylinder Ω T : Set (ST d)), inner ℝ (dx (vS d g F) z) (dx φ z) - vS d g F z * dt φ z) =
    (∫ z in (cylinder Ω T : Set (ST d)), F z * φ z) +
      ∫ x in (Ω : Set (Sp d)), g x * φ (x, 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨⟨Mv, hMv⟩, ⟨Mgv, hMgv⟩, hv_cont, hgv_cont⟩ :=
    vSbc (Nat.succ_pos n) hT hg_cd hg_supp hF_cd hF_supp hF_time
  obtain ⟨⟨hdx_cd, hdx_supp, hdx_sub⟩, ⟨hdt_cd, hdt_supp, hdt_sub⟩, ⟨hlap_cd, hlap_supp, _⟩, _, _⟩ := tfdp φ; obtain ⟨Mg, hMg⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
  have hQ_to_strip : ∀ (h : Space (n + 1) × ℝ → ℝ),
      (∀ z : Space (n + 1) × ℝ, z.1 ∉ (Ω : Set (Space (n + 1))) → h z = 0) →
      IntegrableOn h ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) volume →
      ∫ z in (cylinder Ω T : Set (Space (n + 1) × ℝ)), h z =
      ∫ t in Ioo 0 T, ∫ x : Space (n + 1), h (x, t) := by
    intro h hvan hint; change ∫ z in (Ω : Set (Space (n + 1))) ×ˢ Ioo 0 T, h z = _
    have h1 : ∫ z in (Ω : Set (Space (n + 1))) ×ˢ Ioo 0 T, h z =
        ∫ z in (univ : Set (Space (n + 1))) ×ˢ Ioo 0 T, h z := by
      rw [← integral_indicator (Ω.isOpen.measurableSet.prod mIoo), ← integral_indicator (MeasurableSet.univ.prod mIoo)]; congr 1; ext z
      by_cases hz : z ∈ (Ω : Set (Space (n + 1))) ×ˢ Ioo 0 T
      · simp [iM hz, iM (show z ∈ univ ×ˢ Ioo 0 T from ⟨trivial, hz.2⟩)]
      · rw [iNM hz]
        by_cases hz2 : z ∈ (univ : Set (Space (n + 1))) ×ˢ Ioo 0 T
        · have hx : z.1 ∉ (Ω : Set (Space (n + 1))) := fun hmem => hz ⟨hmem, hz2.2⟩
          rw [iM hz2, hvan z hx]
        · rw [iNM hz2]
    have hmeas_eq : (volume : Measure (Space (n + 1) × ℝ)).restrict ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) =
        volume.prod (volume.restrict (Ioo 0 T)) := by
      rw [mVP, ← mPR, Measure.restrict_univ]
    rw [h1, hmeas_eq]
    have hint' : Integrable h (volume.prod (volume.restrict (Ioo 0 T))) := by rwa [← hmeas_eq]
    exact integral_prod_symm h hint'
  have hint_strip_mul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Space (n + 1) × ℝ → E) (B : Space (n + 1) × ℝ → E)
      (M : ℝ), (∀ z, 0 < z.2 → z.2 < T → ‖A z‖ ≤ M) →
      ContinuousOn A ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) →
      Continuous B → HasCompactSupport B →
      IntegrableOn (fun z => ‖A z‖ * ‖B z‖) ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) volume := by
    intro E _ _ A B M hMA hAc hBc hBs
    have hB_int : Integrable (fun z : Space (n + 1) × ℝ => ‖B z‖) volume :=
      (hBc.integrable_of_hasCompactSupport hBs).norm
    refine (hB_int.const_mul (max M 0)).integrableOn.mono'
      ((hAc.norm.aestronglyMeasurable (MeasurableSet.univ.prod mIoo)).mul hBc.norm.aestronglyMeasurable.restrict) ?_
    filter_upwards [aeM (MeasurableSet.univ.prod mIoo)] with z hz
    rw [rNN (mNN (nN _) (nN _))]; exact mR ((hMA z hz.2.1 hz.2.2).trans (le_max_left M 0)) (nN _)
  have hint_lhs : IntegrableOn (fun z => inner ℝ (dx (vS (n + 1) g F) z) (dx φ z) - vS (n + 1) g F z * dt φ z)
      ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun z => inner ℝ (dx (vS (n + 1) g F) z) (dx φ z))
        ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) volume := by
      refine (hint_strip_mul (dx (vS (n + 1) g F)) (dx φ) Mgv hMgv hgv_cont hdx_cd.continuous hdx_supp).mono'
        ((hgv_cont.inner hdx_cd.continuous.continuousOn).aestronglyMeasurable (MeasurableSet.univ.prod mIoo))
        (aeA _ fun z => by simpa [rNA] using abs_real_inner_le_norm (dx (vS (n + 1) g F) z) (dx φ z))
    have h2 : IntegrableOn (fun z => vS (n + 1) g F z * dt φ z)
        ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) volume := by
      refine (hint_strip_mul (vS (n + 1) g F) (dt φ) Mv hMv hv_cont hdt_cd.continuous hdt_supp).mono'
        ((hv_cont.mul hdt_cd.continuous.continuousOn).aestronglyMeasurable (MeasurableSet.univ.prod mIoo))
        (aeA _ fun z => by rw [nM])
    exact h1.sub h2
  have hvan_lhs : ∀ z : Space (n + 1) × ℝ, z.1 ∉ (Ω : Set (Space (n + 1))) →
      inner ℝ (dx (vS (n + 1) g F) z) (dx φ z) - vS (n + 1) g F z * dt φ z = 0 := by
    intro z hz; have h1 : dx φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hdx_sub hm).1; have h2 : dt φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hdt_sub hm).1; simp [h1, h2]
  rw [hQ_to_strip _ hvan_lhs hint_lhs]; let Ψ : Space (n + 1) × ℝ → ℝ := fun z => lapX φ z + dt φ z; have hΨ_cont : Continuous Ψ := hlap_cd.continuous.add hdt_cd.continuous; have hΨ_supp : HasCompactSupport Ψ := hlap_supp.add hdt_supp; rw [iSC mIoo (fun t ht => vSol_slice_ibp hT hg_cd hg_supp hF_cd hF_supp hF_time φ ht), integral_neg]
  have hmeas_eq : (volume : Measure (Space (n + 1) × ℝ)).restrict ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) =
      volume.prod (volume.restrict (Ioo 0 T)) := by
    rw [mVP, ← mPR, Measure.restrict_univ]
  have hint_init : Integrable (fun z => vI (n + 1) g z * Ψ z) (volume.prod (volume.restrict (Ioo 0 T))) := by
    rw [← hmeas_eq]
    have hv1_bdd : ∀ z : Space (n + 1) × ℝ, 0 < z.2 → z.2 < T → ‖vI (n + 1) g z‖ ≤ Mg := by
      intro z hz0 _; obtain ⟨hint, hval⟩ := i_hk (d := n + 1) hz0; rw [vI, if_pos hz0]
      calc ‖∫ w : Space (n + 1), hk (n + 1) z.2 w * g (z.1 - w)‖
          ≤ ∫ w : Space (n + 1), ‖hk (n + 1) z.2 w * g (z.1 - w)‖ := nI _
        _ ≤ ∫ w : Space (n + 1), hk (n + 1) z.2 w * Mg :=
            iMnN (aeA _ fun _ => nN _) (hint.mul_const _)
              (aeA _ fun w => by
                dsimp only; rw [nM, rNN (hk_nn _ _ _)]
                exact mL (hMg _) (hk_nn _ _ _))
        _ = Mg := by rw [iMC, hval, one_mul]
    have hv1_cont : ContinuousOn (vI (n + 1) g) ((univ : Set (Space (n + 1))) ×ˢ Ioo 0 T) := by
      intro z hz; obtain ⟨hint1, _⟩ := i_hk (d := n + 1) z1
      have heq : ∀ z' ∈ (univ : Set (Space (n + 1))) ×ˢ Ioo 0 T,
          vI (n + 1) g z' = ∫ u : Space (n + 1), hk (n + 1) 1 u * g (z'.1 - sqrt z'.2 • u) :=
        fun z' hz' => by rw [vI, if_pos hz'.2.1]; exact integral_heatKernel_scaling hz'.2.1 (fun w => g (z'.1 - w))
      have ht : ContinuousAt (fun z' : Space (n + 1) × ℝ =>
          ∫ u : Space (n + 1), hk (n + 1) 1 u * g (z'.1 - sqrt z'.2 • u)) z := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => hk (n + 1) 1 u * Mg)
          (Eventually.of_forall fun z' => ((c_hk (n + 1) 1).mul (hg_cd.continuous.comp (cC.sub ((cC : Continuous (fun _ : Space (n + 1) => sqrt z'.2)).smul cId)))).aestronglyMeasurable)
          (Eventually.of_forall fun z' => aeA _ fun u => by
            rw [nM, rNN (hk_nn _ _ _)]
            exact mL (hMg _) (hk_nn _ _ _))
          (hint1.mul_const Mg) (aeA _ fun u => ?_)
        have hc : Continuous (fun z' : Space (n + 1) × ℝ => hk (n + 1) 1 u * g (z'.1 - sqrt z'.2 • u)) :=
          cC.mul (hg_cd.continuous.comp (cFst.sub ((Real.continuous_sqrt.comp cSnd).smul cC)))
        exact hc.continuousAt
      exact ht.continuousWithinAt.congr heq (heq z hz)
    exact (hint_strip_mul (vI (n + 1) g) Ψ Mg hv1_bdd hv1_cont hΨ_cont hΨ_supp).mono'
      ((hv1_cont.mul hΨ_cont.continuousOn).aestronglyMeasurable
        (MeasurableSet.univ.prod mIoo)) (aeA _ fun z => by rw [nM])
  have hint_sol : Integrable (fun z => vS (n + 1) g F z * Ψ z) (volume.prod (volume.restrict (Ioo 0 T))) := by
    rw [← hmeas_eq]
    exact (hint_strip_mul (vS (n + 1) g F) Ψ Mv hMv hv_cont hΨ_cont hΨ_supp).mono'
      ((hv_cont.mul hΨ_cont.continuousOn).aestronglyMeasurable
        (MeasurableSet.univ.prod mIoo)) (aeA _ fun z => by rw [nM])
  have hint_force : Integrable (fun z => vF (n + 1) F z * Ψ z) (volume.prod (volume.restrict (Ioo 0 T))) := by
    have heq : (fun z => vF (n + 1) F z * Ψ z) = fun z => vS (n + 1) g F z * Ψ z - vI (n + 1) g z * Ψ z := by ext z; simp only [vS]; ring
    rw [heq]; exact hint_sol.sub hint_init
  have hsplit_int : (∫ t in Ioo 0 T, ∫ x : Space (n + 1), vS (n + 1) g F (x, t) * Ψ (x, t)) =
      (∫ t in Ioo 0 T, ∫ x : Space (n + 1), vI (n + 1) g (x, t) * Ψ (x, t)) +
      (∫ t in Ioo 0 T, ∫ x : Space (n + 1), vF (n + 1) F (x, t) * Ψ (x, t)) := by
    rw [← integral_prod_symm _ hint_sol, ← integral_prod_symm _ hint_init, ← integral_prod_symm _ hint_force, ← iA hint_init hint_force]; refine iCA (aeA _ fun z => ?_); simp only [vS]; ring
  rw [hsplit_int, vInit_weak_eval hT hg_cd hg_supp φ, vForce_weak_eval hT hF_cd hF_supp hF_time φ hint_force]; ring
lemma contDiff_mollify_space {d : ℕ} {ψ : Sp d → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sp d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      ∫ x : Sp d, |ψ x - g x| < ε := by
  obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : Sp d)
  by_cases hψ0 : ψ = 0
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ => le_rfl, ?_⟩
    simpa [hψ0] using hε
  set R1 : ℝ := max R 0 + 1
  have hball_fin : volume (Metric.closedBall (0 : Sp d) R1) < ⊤ :=
    (isCompact_closedBall (0 : Sp d) R1).measure_lt_top
  set V : ℝ := (volume (Metric.closedBall (0 : Sp d) R1)).toReal + 1
  have hV_pos : 0 < V := by positivity
  have huc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / (2 * V)) (by positivity)
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) z1
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let b : ContDiffBump (0 : Sp d) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρ : Sp d → ℝ := b.normed volume; let g : Sp d → ℝ := convolution ρ ψ (ContinuousLinearMap.mul ℝ ℝ) volume; have hρ_cd : ContDiff ℝ ∞ ρ := b.contDiff_normed; have hρ_supp : HasCompactSupport ρ := b.hasCompactSupport_normed; have hρ_nn : ∀ y, 0 ≤ ρ y := b.nonneg_normed; have hρ_int1 : ∫ y : Sp d, ρ y = 1 := b.integral_normed; have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp; have hρ_tsupp : Function.support ρ = Metric.ball (0 : Sp d) δ := b.support_normed_eq
  have hg_cd : ContDiff ℝ ∞ g :=
    hρ_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ_cd hψ_cont.locallyIntegrable
  have hg_def : ∀ x, g x = ∫ y : Sp d, ρ y * ψ (x - y) := fun x => by simp [g, convolution_def]
  have hg_nn : ∀ x, 0 ≤ g x := fun x => by rw [hg_def]; exact integral_nonneg fun y => mNN (hρ_nn y) (hψ_nn _)
  have htsupp_sub : Function.support g ⊆ Metric.closedBall (0 : Sp d) R1 := by
    intro x hx; rw [Function.mem_support, hg_def] at hx
    by_contra hnot
    apply hx; refine integral_eq_zero_of_ae (aeA _ fun y => ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hy_ball : y ∈ Metric.ball (0 : Sp d) δ := by
        rw [← hρ_tsupp]; exact hy
      have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      have hx_gt : R1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      have hxy_not : x - y ∉ tsupport ψ := fun hm => by
        have hle : ‖x - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc ‖x‖ = ‖(x - y) + y‖ := by simp
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        have : R ≤ max R 0 := le_max_left R 0; linarith
      dsimp only; rw [image_eq_zero_of_notMem_tsupport hxy_not, mul_zero]; rfl
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Sp d) R1) htsupp_sub
  have hψ_sub : Function.support ψ ⊆ Metric.closedBall (0 : Sp d) R1 := fun x hx => by
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport ψ hx)
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  have hpt : ∀ x : Sp d, |ψ x - g x| ≤ (Metric.closedBall (0 : Sp d) R1).indicator (fun _ => ε / (2 * V)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Sp d) R1
    · rw [iM hx, hg_def]
      obtain ⟨Mψ, hMψ⟩ := hψ_supp.exists_bound_of_continuous hψ_cont; have hint1 : Integrable (fun y : Sp d => ρ y * ψ x) volume := hρ_int.mul_const _
      have hint2 : Integrable (fun y : Sp d => ρ y * ψ (x - y)) volume :=
        (hρ_int.mul_const Mψ).mono'
          (hρ_cd.continuous.mul (hψ_cont.comp (cC.sub cId))).aestronglyMeasurable
          (aeA _ fun y => by
            rw [nM, rNN (hρ_nn y)]
            exact mL (hMψ _) (hρ_nn y))
      have hdiff : ψ x - ∫ y : Sp d, ρ y * ψ (x - y) = ∫ y : Sp d, ρ y * (ψ x - ψ (x - y)) := by
        have h1 : ψ x = ∫ y : Sp d, ρ y * ψ x := by rw [iMC, hρ_int1, one_mul]
        conv_lhs => rw [h1]
        rw [← iS hint1 hint2]
        refine iCA (aeA _ fun y => by ring)
      rw [hdiff, ← rNA]
      calc ‖∫ y : Sp d, ρ y * (ψ x - ψ (x - y))‖
          ≤ ∫ y : Sp d, ‖ρ y * (ψ x - ψ (x - y))‖ := nI _
        _ ≤ ∫ y : Sp d, ρ y * (ε / (2 * V)) :=
            iMnN (aeA _ fun _ => nN _) (hρ_int.mul_const _)
              (aeA _ fun y => by
                dsimp only
                by_cases hy : ρ y = 0
                · simp [hy]
                · have hy_ball : y ∈ Metric.ball (0 : Sp d) δ := by rw [← hρ_tsupp]; exact hy
                  have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
                  have hdist : dist x (x - y) < δ₀ := by rw [dist_eq_norm, sub_sub_cancel]; exact lt_trans hy_norm hδ_lt
                  have hle := (hδ₀ hdist).le; rw [Real.dist_eq, ← rNA] at hle; rw [nM, rNN (hρ_nn y)]
                  exact mL hle (hρ_nn y))
        _ = ε / (2 * V) := by rw [iMC, hρ_int1, one_mul]
    · rw [iNM hx]
      have h1 : ψ x = 0 := by by_contra h; exact hx (hψ_sub h)
      have h2 : g x = 0 := by by_contra h; exact hx (htsupp_sub h)
      simp [h1, h2]
  have hint_diff : Integrable (fun x : Sp d => |ψ x - g x|) volume :=
    ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).sub (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)).abs
  have hint_ind : Integrable ((Metric.closedBall (0 : Sp d) R1).indicator (fun _ => ε / (2 * V))) volume :=
    (iOC (C := ε / (2 * V)) (hs := hball_fin.ne)).integrable_indicator measurableSet_closedBall
  refine ⟨g, hg_cd, hg_supp, hg_nn, ?_⟩
  calc ∫ x : Sp d, |ψ x - g x|
      ≤ ∫ x : Sp d, (Metric.closedBall (0 : Sp d) R1).indicator (fun _ => ε / (2 * V)) x :=
        iMn hint_diff hint_ind hpt
    _ = (volume (Metric.closedBall (0 : Sp d) R1)).toReal * (ε / (2 * V)) := by rw [integral_indicator measurableSet_closedBall, iSCt, smul_eq_mul, Measure.real]
    _ < V * (ε / (2 * V)) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        dsimp only [V]; linarith
    _ = ε / 2 := by field_simp [hV_pos.ne']
    _ < ε := by linarith
lemma contDiff_mollify_spacetime {d : ℕ} {ψ : ST d → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_nn : ∀ z, 0 ≤ ψ z)
    {a b : ℝ} (hψ_time : ∀ z : ST d, ψ z ≠ 0 → a < z.2 ∧ z.2 < b)
    {δmax ε : ℝ} (hδmax : 0 < δmax) (hε : 0 < ε) :
    ∃ F : ST d → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ z, 0 ≤ F z) ∧
      (∀ z : ST d, F z ≠ 0 → a - δmax < z.2 ∧ z.2 < b + δmax) ∧
      ∫ z : ST d, |ψ z - F z| < ε := by
  by_cases hψ0 : ψ = 0
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ => le_rfl, fun _ h => (h rfl).elim, ?_⟩
    simpa [hψ0] using hε
  obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : ST d)
  set R1 : ℝ := max R 0 + 1
  have hball_fin : volume (Metric.closedBall (0 : ST d) R1) < ⊤ :=
    (isCompact_closedBall (0 : ST d) R1).measure_lt_top
  set V : ℝ := (volume (Metric.closedBall (0 : ST d) R1)).toReal + 1
  have hV_pos : 0 < V := by positivity
  have huc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / (2 * V)) (by positivity)
  set δ : ℝ := min (min (δ₀ / 2) 1) (δmax / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) z1) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_lt_max : δ < δmax := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have : (volume : Measure (ST d)).IsAddLeftInvariant := by rw [mVP]; exact vpL d
  have : (volume : Measure (ST d)).IsNegInvariant := by rw [mVP]; exact vpN d
  let b_bump : ContDiffBump (0 : ST d) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρ : ST d → ℝ := b_bump.normed volume; let F : ST d → ℝ := convolution ρ ψ (ContinuousLinearMap.mul ℝ ℝ) volume; have hρ_cd : ContDiff ℝ ∞ ρ := b_bump.contDiff_normed; have hρ_supp : HasCompactSupport ρ := b_bump.hasCompactSupport_normed; have hρ_nn : ∀ y, 0 ≤ ρ y := b_bump.nonneg_normed; have hρ_int1 : ∫ y : ST d, ρ y = 1 := b_bump.integral_normed; have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp; have hρ_tsupp : Function.support ρ = Metric.ball (0 : ST d) δ := b_bump.support_normed_eq
  have hF_cd : ContDiff ℝ ∞ F :=
    hρ_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ_cd hψ_cont.locallyIntegrable
  have hF_def : ∀ z, F z = ∫ y : ST d, ρ y * ψ (z - y) := fun z => by simp [F, convolution_def]
  have hF_nn : ∀ z, 0 ≤ F z := fun z => by rw [hF_def]; exact integral_nonneg fun y => mNN (hρ_nn y) (hψ_nn _)
  have hF_time : ∀ z : ST d, F z ≠ 0 → a - δmax < z.2 ∧ z.2 < b + δmax := by
    intro z hz; rw [hF_def] at hz
    by_contra hnot
    apply hz; refine integral_eq_zero_of_ae (aeA _ fun y => ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hy_ball : y ∈ Metric.ball (0 : ST d) δ := by rw [← hρ_tsupp]; exact hy
      have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      have hy2 : |y.2| < δ := lt_of_le_of_lt (le_max_right _ _) hy_norm
      by_cases hψy : ψ (z - y) = 0
      · simp [hψy]
      · exfalso; apply hnot
        have hzy := hψ_time (z - y) hψy; simp only [Prod.snd_sub] at hzy; have hly := abs_lt.mp hy2
        exact ⟨by linarith, by linarith⟩
  have htsupp_sub : Function.support F ⊆ Metric.closedBall (0 : ST d) R1 := by
    intro z hz; rw [Function.mem_support, hF_def] at hz
    by_contra hnot
    apply hz; refine integral_eq_zero_of_ae (aeA _ fun y => ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hy_ball : y ∈ Metric.ball (0 : ST d) δ := by rw [← hρ_tsupp]; exact hy
      have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      have hz_gt : R1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      have hzy_not : z - y ∉ tsupport ψ := fun hm => by
        have hle : ‖z - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
          calc ‖z‖ = ‖(z - y) + y‖ := by simp
            _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        linarith [le_max_left R 0]
      dsimp only; rw [image_eq_zero_of_notMem_tsupport hzy_not, mul_zero]; rfl
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ST d) R1) htsupp_sub
  have hψ_sub : Function.support ψ ⊆ Metric.closedBall (0 : ST d) R1 := fun z hz => by
    have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport ψ hz)
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  have hpt : ∀ z : ST d, |ψ z - F z| ≤ (Metric.closedBall (0 : ST d) R1).indicator (fun _ => ε / (2 * V)) z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : ST d) R1
    · rw [iM hz, hF_def]
      obtain ⟨Mψ, hMψ⟩ := hψ_supp.exists_bound_of_continuous hψ_cont; have hint1 : Integrable (fun y : ST d => ρ y * ψ z) volume := hρ_int.mul_const _
      have hint2 : Integrable (fun y : ST d => ρ y * ψ (z - y)) volume :=
        (hρ_int.mul_const Mψ).mono'
          (hρ_cd.continuous.mul (hψ_cont.comp (cC.sub cId))).aestronglyMeasurable
          (aeA _ fun y => by
            rw [nM, rNN (hρ_nn y)]
            exact mL (hMψ _) (hρ_nn y))
      have hdiff : ψ z - ∫ y : ST d, ρ y * ψ (z - y) = ∫ y : ST d, ρ y * (ψ z - ψ (z - y)) := by
        have h1 : ψ z = ∫ y : ST d, ρ y * ψ z := by rw [iMC, hρ_int1, one_mul]
        conv_lhs => rw [h1]
        rw [← iS hint1 hint2]
        refine iCA (aeA _ fun y => by ring)
      rw [hdiff, ← rNA]
      calc ‖∫ y : ST d, ρ y * (ψ z - ψ (z - y))‖
          ≤ ∫ y : ST d, ‖ρ y * (ψ z - ψ (z - y))‖ := nI _
        _ ≤ ∫ y : ST d, ρ y * (ε / (2 * V)) :=
            iMnN (aeA _ fun _ => nN _) (hρ_int.mul_const _)
              (aeA _ fun y => by
                dsimp only
                by_cases hy : ρ y = 0
                · simp [hy]
                · have hy_ball : y ∈ Metric.ball (0 : ST d) δ := by rw [← hρ_tsupp]; exact hy
                  have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
                  have hdist : dist z (z - y) < δ₀ := by rw [dist_eq_norm, sub_sub_cancel]; exact lt_trans hy_norm hδ_lt
                  have hle := (hδ₀ hdist).le; rw [Real.dist_eq, ← rNA] at hle; rw [nM, rNN (hρ_nn y)]
                  exact mL hle (hρ_nn y))
        _ = ε / (2 * V) := by rw [iMC, hρ_int1, one_mul]
    · rw [iNM hz]
      have h1 : ψ z = 0 := by by_contra h; exact hz (hψ_sub h)
      have h2 : F z = 0 := by by_contra h; exact hz (htsupp_sub h)
      simp [h1, h2]
  have hint_diff : Integrable (fun z : ST d => |ψ z - F z|) volume :=
    ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).sub (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp)).abs
  have hint_ind : Integrable ((Metric.closedBall (0 : ST d) R1).indicator (fun _ => ε / (2 * V))) volume :=
    (iOC (C := ε / (2 * V)) (hs := hball_fin.ne)).integrable_indicator measurableSet_closedBall
  refine ⟨F, hF_cd, hF_supp, hF_nn, hF_time, ?_⟩
  calc ∫ z : ST d, |ψ z - F z|
      ≤ ∫ z : ST d, (Metric.closedBall (0 : ST d) R1).indicator (fun _ => ε / (2 * V)) z :=
        iMn hint_diff hint_ind hpt
    _ = (volume (Metric.closedBall (0 : ST d) R1)).toReal * (ε / (2 * V)) := by rw [integral_indicator measurableSet_closedBall, iSCt, smul_eq_mul, Measure.real]
    _ < V * (ε / (2 * V)) := mul_lt_mul_of_pos_right (by dsimp only [V]; linarith) (by positivity)
    _ = ε / 2 := by field_simp [hV_pos.ne']
    _ < ε := by linarith
lemma exists_smooth_approx_init {d : ℕ} {Ω : Opens (Sp d)} {u₀ : Sp d → ℝ}
    (hu₀ : IntegrableOn u₀ (Ω : Set (Sp d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sp d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      ∫ x : Sp d, |(Ω : Set (Sp d)).indicator (fun x => |u₀ x|) x - g x| < ε := by
  let h : Sp d → ℝ := (Ω : Set (Sp d)).indicator (fun x => |u₀ x|); have hh_int : Integrable h volume := IntegrableOn.integrable_indicator hu₀.abs Ω.isOpen.measurableSet; have hh_nn : ∀ x, 0 ≤ h x := fun x => indicator_nonneg (fun _ _ => aN _) x
  obtain ⟨ψ, hψ_supp, hψ_err, hψ_cont, _⟩ := hh_int.exists_hasCompactSupport_integral_sub_le (ε := ε / 2) (by positivity)
  let ψp : Sp d → ℝ := fun x => max (ψ x) 0; have hψp_cont : Continuous ψp := hψ_cont.max cC
  have hψp_supp : HasCompactSupport ψp :=
    hψ_supp.of_isClosed_subset isClosed_closure (closure_mono fun x hx => by intro h0; apply hx; simp [ψp, h0])
  have hψp_nn : ∀ x, 0 ≤ ψp x := fun x => le_max_right _ _
  have hψp_err : ∫ x : Sp d, |h x - ψp x| ≤ ε / 2 := by
    have hpt : ∀ x, |h x - ψp x| ≤ ‖h x - ψ x‖ := fun x => by
      rw [rNA]; dsimp only [ψp]; have hx := hh_nn x
      rcases le_total (ψ x) 0 with hle | hge
      · rw [max_eq_right hle, sub_zero, aON hx, aON (by linarith)]; linarith
      · rw [max_eq_left hge]
    refine (iMn (hh_int.sub (hψp_cont.integrable_of_hasCompactSupport hψp_supp)).abs (hh_int.sub (hψ_cont.integrable_of_hasCompactSupport hψ_supp)).norm hpt).trans hψ_err
  obtain ⟨g, hg_cd, hg_supp, hg_nn, hg_err⟩ := contDiff_mollify_space hψp_cont hψp_supp hψp_nn (ε := ε / 2) (by positivity)
  have hint1 : Integrable (fun x => |h x - ψp x|) volume :=
    (hh_int.sub (hψp_cont.integrable_of_hasCompactSupport hψp_supp)).abs
  have hint2 : Integrable (fun x => |ψp x - g x|) volume :=
    ((hψp_cont.integrable_of_hasCompactSupport hψp_supp).sub (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)).abs
  refine ⟨g, hg_cd, hg_supp, hg_nn, ?_⟩
  calc ∫ x : Sp d, |h x - g x|
      ≤ ∫ x : Sp d, (|h x - ψp x| + |ψp x - g x|) :=
        iMn (hh_int.sub (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)).abs
          (hint1.add hint2) (fun x => by
            calc |h x - g x| = |(h x - ψp x) + (ψp x - g x)| := by ring_nf
              _ ≤ |h x - ψp x| + |ψp x - g x| := aAL _ _)
    _ = (∫ x : Sp d, |h x - ψp x|) + ∫ x : Sp d, |ψp x - g x| := iA hint1 hint2
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hψp_err hg_err
    _ = ε := by ring
lemma exists_smooth_approx_force {d : ℕ} {Ω : Opens (Sp d)} {T : ℝ} (hT : 0 < T)
    {f : ST d → ℝ} (hf : IntegrableOn f (cylinder Ω T : Set (ST d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ST d → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ z, 0 ≤ F z) ∧
      (∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T) ∧
      ∫ z : ST d, |(cylinder Ω T : Set (ST d)).indicator (fun z => |f z|) z - F z| < ε := by
  let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let h : ST d → ℝ := Qset.indicator (fun z => |f z|); have hh_int : Integrable h volume := IntegrableOn.integrable_indicator hf.abs (cylinder Ω T).isOpen.measurableSet; have hh_nn : ∀ z, 0 ≤ h z := fun z => indicator_nonneg (fun _ _ => aN _) z; let ηseq : ℕ → ℝ := fun k => T / (8 * ((k : ℝ) + 1))
  let hseq : ℕ → ST d → ℝ := fun k =>
    ((Ω : Set (Sp d)) ×ˢ Ioo (2 * ηseq k) (T - 2 * ηseq k)).indicator (fun z => |f z|)
  have hdiff_tendsto : Tendsto (fun k : ℕ => ∫ z : ST d, |h z - hseq k z|) atTop (nhds 0) := by
    have hdom : Tendsto (fun k : ℕ => ∫ z : ST d, |h z - hseq k z|) atTop
        (nhds (∫ _ : ST d, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => h z) (fun k => ?_) hh_int (fun k => aeA _ fun z => ?_) (aeA _ fun z => ?_)
      · have hk_int : Integrable (hseq k) volume :=
          IntegrableOn.integrable_indicator
            (IntegrableOn.mono_set hf.abs (fun z hz => ⟨hz.1, ⟨lt_trans (by positivity) hz.2.1,
              lt_trans hz.2.2 (by dsimp [ηseq]; linarith [show (0 : ℝ) < T / (8 * ((k : ℝ) + 1)) by positivity])⟩⟩))
            (Ω.isOpen.measurableSet.prod mIoo)
        exact continuous_abs.comp_aestronglyMeasurable (hh_int.aestronglyMeasurable.sub hk_int.aestronglyMeasurable)
      · rw [rNN (aN _)]
        by_cases hz : z ∈ (Ω : Set (Sp d)) ×ˢ Ioo (2 * ηseq k) (T - 2 * ηseq k)
        · have hzQ : z ∈ Qset := ⟨hz.1, ⟨lt_trans (by positivity) hz.2.1, lt_trans hz.2.2 (by dsimp [ηseq]; linarith [show (0 : ℝ) < T / (8 * ((k : ℝ) + 1)) by positivity])⟩⟩
          simp [h, hseq, iM hz, iM hzQ]
        · rw [show hseq k z = 0 from iNM hz _, sub_zero, aON (hh_nn z)]
      · by_cases hzQ : z ∈ Qset
        · refine tendsto_const_nhds.congr' ?_
          have hη0 : Tendsto (fun k : ℕ => 2 * ηseq k) atTop (nhds 0) := by
            have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
              tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
            have h2 : Tendsto (fun k : ℕ => (T / 4) * ((k : ℝ) + 1)⁻¹) atTop (nhds ((T / 4) * 0)) :=
              tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
            simpa only [mul_zero] using h2.congr fun k => by
              dsimp only [ηseq]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          have hev1 : ∀ᶠ k : ℕ in atTop, 2 * ηseq k < z.2 := hη0.eventually (Iio_mem_nhds hzQ.2.1); have hev2 : ∀ᶠ k : ℕ in atTop, 2 * ηseq k < T - z.2 := hη0.eventually (Iio_mem_nhds (sub_pos.mpr hzQ.2.2))
          filter_upwards [hev1, hev2] with k hk1 hk2
          have hz_in : z ∈ (Ω : Set (Sp d)) ×ˢ Ioo (2 * ηseq k) (T - 2 * ηseq k) :=
            ⟨hzQ.1, hk1, by linarith⟩
          simp [h, hseq, iM hzQ, iM hz_in]
        · refine tendsto_const_nhds.congr fun k => ?_
          have hz_not : z ∉ (Ω : Set (Sp d)) ×ˢ Ioo (2 * ηseq k) (T - 2 * ηseq k) := fun hm =>
            hzQ ⟨hm.1, ⟨lt_trans (by positivity) hm.2.1, lt_trans hm.2.2 (by dsimp [ηseq]; linarith [show (0 : ℝ) < T / (8 * ((k : ℝ) + 1)) by positivity])⟩⟩
          simp [h, hseq, iNM hzQ, iNM hz_not]
    simpa only [integral_zero] using hdom
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hdiff_tendsto (ε / 3) (by positivity)
  have hk_err : ∫ z : ST d, |h z - hseq k z| < ε / 3 := by
    have h1 := hk k le_rfl; rw [Real.dist_eq, sub_zero, aON (integral_nonneg fun _ => aN _)] at h1; exact h1
  set η : ℝ := ηseq k
  have hη_pos : 0 < η := by positivity
  have h4η : 4 * η < T := by
    have hge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 4 * η = T / (2 * ((k : ℝ) + 1)) := by
      dsimp only [η, ηseq]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith
  have hhη_int : Integrable (hseq k) volume :=
    IntegrableOn.integrable_indicator
      (IntegrableOn.mono_set hf.abs (fun z hz => ⟨hz.1, ⟨lt_trans (by positivity) hz.2.1, lt_trans hz.2.2 (by linarith)⟩⟩))
      (Ω.isOpen.measurableSet.prod mIoo)
  have hhη_nn : ∀ z, 0 ≤ hseq k z := fun z => indicator_nonneg (fun _ _ => aN _) z
  obtain ⟨ψ, hψ_supp, hψ_err, hψ_cont, _⟩ := hhη_int.exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - η) / η) * Real.smoothTransition ((T - η - t) / η)
  have hχ_cont : Continuous χ :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp ((cId.sub cC).div_const η)).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp ((cC.sub cId).div_const η))
  have hχ_nn : ∀ t, 0 ≤ χ t := fun t => mNN (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ_le1 : ∀ t, χ t ≤ 1 := fun t => by
    calc χ t ≤ 1 * 1 := mLM (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hχ_one : ∀ t ∈ Ioo (2 * η) (T - 2 * η), χ t = 1 := fun t ht => by
    have h1 : 1 ≤ (t - η) / η := by rw [le_div_iff₀ hη_pos]; linarith [ht.1]
    have h2 : 1 ≤ (T - η - t) / η := by rw [le_div_iff₀ hη_pos]; linarith [ht.2]
    simp [χ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  have hχ_supp_time : ∀ t, χ t ≠ 0 → η < t ∧ t < T - η := by
    intro t ht
    constructor
    · by_contra hle; push Not at hle
      have : (t - η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le
      exact ht (by simp [χ, Real.smoothTransition.zero_of_nonpos this])
    · by_contra hle; push Not at hle
      have : (T - η - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le
      exact ht (by simp [χ, Real.smoothTransition.zero_of_nonpos this])
  let ψc : ST d → ℝ := fun z => χ z.2 * max (ψ z) 0; have hψc_cont : Continuous ψc := (hχ_cont.comp cSnd).mul (hψ_cont.max cC)
  have hψc_supp : HasCompactSupport ψc :=
    hψ_supp.of_isClosed_subset isClosed_closure (closure_mono fun z hz => by intro h0; apply hz; simp [ψc, h0])
  have hψc_nn : ∀ z, 0 ≤ ψc z := fun z => mNN (hχ_nn z.2) (le_max_right _ _)
  have hψc_time : ∀ z : ST d, ψc z ≠ 0 → η < z.2 ∧ z.2 < T - η := fun z hz =>
    hχ_supp_time z.2 (left_ne_zero_of_mul hz)
  have hψc_err : ∫ z : ST d, |hseq k z - ψc z| ≤ ε / 3 := by
    have hpt : ∀ z, |hseq k z - ψc z| ≤ ‖hseq k z - ψ z‖ := fun z => by
      rw [rNA]; dsimp only [ψc]
      by_cases hz : z ∈ (Ω : Set (Sp d)) ×ˢ Ioo (2 * η) (T - 2 * η)
      · rw [hχ_one z.2 hz.2, one_mul]
        have h0 := hhη_nn z
        rcases le_total (ψ z) 0 with hle | hge
        · rw [max_eq_right hle, sub_zero, aON h0, aON (by linarith)]; linarith
        · rw [max_eq_left hge]
      · have h0 : hseq k z = 0 := iNM hz _
        rw [h0, zero_sub, zero_sub, abs_neg, abs_neg, aON (mNN (hχ_nn z.2) (le_max_right _ _))]
        calc χ z.2 * max (ψ z) 0 ≤ 1 * max (ψ z) 0 := mR (hχ_le1 z.2) (le_max_right _ _)
          _ = max (ψ z) 0 := one_mul _
          _ ≤ |ψ z| := max_le (le_abs_self _) (aN _)
    refine (iMn (hhη_int.sub (hψc_cont.integrable_of_hasCompactSupport hψc_supp)).abs (hhη_int.sub (hψ_cont.integrable_of_hasCompactSupport hψ_supp)).norm hpt).trans hψ_err
  obtain ⟨F, hF_cd, hF_supp, hF_nn, hF_time', hF_err⟩ :=
    contDiff_mollify_spacetime hψc_cont hψc_supp hψc_nn hψc_time (δmax := η / 2) (ε := ε / 3) (by positivity) (by positivity)
  have hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T := fun z hz => by
    have h1 := hF_time' z hz
    exact ⟨by linarith, by linarith⟩
  have hint1 : Integrable (fun z => |h z - hseq k z|) volume := (hh_int.sub hhη_int).abs
  have hint2 : Integrable (fun z => |hseq k z - ψc z|) volume :=
    (hhη_int.sub (hψc_cont.integrable_of_hasCompactSupport hψc_supp)).abs
  have hint3 : Integrable (fun z => |ψc z - F z|) volume :=
    ((hψc_cont.integrable_of_hasCompactSupport hψc_supp).sub (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp)).abs
  have hint12 : Integrable (fun z => |h z - hseq k z| + |hseq k z - ψc z|) volume := hint1.add hint2; refine ⟨F, hF_cd, hF_supp, hF_nn, hF_time, ?_⟩
  calc ∫ z : ST d, |h z - F z|
      ≤ ∫ z : ST d, ((|h z - hseq k z| + |hseq k z - ψc z|) + |ψc z - F z|) :=
        iMn (hh_int.sub (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp)).abs
          (hint12.add hint3) (fun z => by
            calc |h z - F z| = |(h z - hseq k z) + (hseq k z - ψc z) + (ψc z - F z)| := by ring_nf
              _ ≤ |(h z - hseq k z) + (hseq k z - ψc z)| + |ψc z - F z| := aAL _ _
              _ ≤ |h z - hseq k z| + |hseq k z - ψc z| + |ψc z - F z| := by linarith [aAL (h z - hseq k z) (hseq k z - ψc z)])
    _ = ((∫ z : ST d, |h z - hseq k z|) + ∫ z : ST d, |hseq k z - ψc z|) +
          ∫ z : ST d, |ψc z - F z| := by
        rw [iA hint12 hint3, iA hint1 hint2]
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring
lemma cdDi {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun x => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f x) := by funext x; simp
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by simp))
noncomputable def m1 (h : ℝ) (hh : 0 < h) : ℝ → ℝ :=
  (ContDiffBump.mk (c := -h / 2) (h / 4) (h / 2) (by positivity) (by linarith)).normed volume
lemma m1p {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ ∞ (m1 h hh) ∧ HasCompactSupport (m1 h hh) ∧
    (∀ s, 0 ≤ m1 h hh s) ∧ (∫ s : ℝ, m1 h hh s = 1) ∧
    (∀ s, m1 h hh s ≠ 0 → -h < s ∧ s < 0) := by
  let b : ContDiffBump (-h / 2 : ℝ) := ⟨h / 4, h / 2, by positivity, by linarith⟩
  refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed, b.integral_normed, ?_⟩; intro s hs; have hmem : s ∈ Function.support (b.normed volume) := hs; rw [b.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hmem; have hlt := abs_lt.mp hmem; dsimp only [b] at hlt
  exact ⟨by linarith, by linarith⟩
lemma contDiff_time_shift_integral {d : ℕ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) :
    ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (χ : ST d → E), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ContDiff ℝ k (fun z : ST d => ∫ s : ℝ, ρ s • χ (z.1, z.2 + s)) := by
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_supp; intro k
  induction k with
  | zero =>
    intro E _ _ _ χ hχ_cd hχ_supp; rw [Nat.cast_zero, contDiff_zero]; obtain ⟨M, hM⟩ := hχ_supp.exists_bound_of_continuous hχ_cd.continuous
    refine continuous_of_dominated
      (fun z => (hρ_cont.smul (hχ_cd.continuous.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable)
      (fun z => aeA _ fun s => by rw [nS]; exact mL (hM _) (nN _))
      (hρ_int.norm.mul_const M) (aeA _ fun s => ?_)
    exact (cC : Continuous (fun _ : ST d => ρ s)).smul
      (hχ_cd.continuous.comp (cFst.prodMk (cSnd.add cC)))
  | succ k ih =>
    intro E _ _ _ χ hχ_cd hχ_supp
    have hdf_cd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ_cd.fderiv_right (by simp)
    have hdf_supp : HasCompactSupport (fderiv ℝ χ) :=
      hχ_supp.of_isClosed_subset isClosed_closure (tsupport_fderiv_subset ℝ)
    obtain ⟨M, hM⟩ := hχ_supp.exists_bound_of_continuous hχ_cd.continuous; obtain ⟨Md, hMd⟩ := hdf_supp.exists_bound_of_continuous hdf_cd.continuous
    have hfd_at : ∀ z₀ : ST d,
        HasFDerivAt (fun z : ST d => ∫ s : ℝ, ρ s • χ (z.1, z.2 + s))
          (∫ s : ℝ, ρ s • fderiv ℝ χ (z₀.1, z₀.2 + s)) z₀ := fun z₀ => by
      have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := volume) (x₀ := z₀)
        (F := fun (z : ST d) (s : ℝ) => ρ s • χ (z.1, z.2 + s))
        (F' := fun (z : ST d) (s : ℝ) => ρ s • fderiv ℝ χ (z.1, z.2 + s))
        (bound := fun s => ‖ρ s‖ * Md)
        Filter.univ_mem
        (Eventually.of_forall fun z => (hρ_cont.smul (hχ_cd.continuous.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable)
        ((hρ_int.norm.mul_const M).mono' (hρ_cont.smul (hχ_cd.continuous.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable
          (aeA _ fun s => by rw [nS]; exact mL (hM _) (nN _)))
        (hρ_cont.smul (hdf_cd.continuous.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable
        (aeA _ fun s z _ => by rw [nS]; exact mL (hMd _) (nN _))
        (hρ_int.norm.mul_const Md)
        (aeA _ fun s z _ => by
          have h1 := ((hχ_cd.differentiable (by simp)).differentiableAt (x := (z.1, z.2 + s))).hasFDerivAt
          have h2 : HasFDerivAt (fun z' : ST d => (z'.1, z'.2 + s)) (ContinuousLinearMap.id ℝ (ST d)) z :=
            ((hasFDerivAt_id (𝕜 := ℝ) z).add_const ((0 : Sp d), s)).congr_of_eventuallyEq
              (Eventually.of_forall fun z' => by ext <;> simp)
          have h3 := h1.comp z h2; rw [ContinuousLinearMap.comp_id] at h3
          exact h3.const_smul (ρ s))
      exact hfd
    have hdiff : Differentiable ℝ (fun z : ST d => ∫ s : ℝ, ρ s • χ (z.1, z.2 + s)) :=
      fun z => (hfd_at z).differentiableAt
    have hfderiv_eq : fderiv ℝ (fun z : ST d => ∫ s : ℝ, ρ s • χ (z.1, z.2 + s)) =
        fun z => ∫ s : ℝ, ρ s • fderiv ℝ χ (z.1, z.2 + s) := by
      funext z; exact (hfd_at z).fderiv
    rw [show (↑(k + 1) : WithTop ℕ∞) = (↑k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, fun h => by simp at h, ?_⟩
    rw [hfderiv_eq]; exact ih (fderiv ℝ χ) hdf_cd hdf_supp
lemma contDiff_infty_time_shift_integral {d : ℕ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : ST d → E} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) :
    ContDiff ℝ ∞ (fun z : ST d => ∫ s : ℝ, ρ s • χ (z.1, z.2 + s)) :=
  contDiff_infty.mpr fun k => contDiff_time_shift_integral hρ_cont hρ_supp k χ hχ_cd hχ_supp
noncomputable def mT {d : ℕ} (T h : ℝ) (hh : 0 < h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ST d → E) (z : ST d) : E :=
  ∫ τ in Ioo 0 T, m1 h hh (τ - z.2) • w (z.1, τ)
lemma mollT_zero_of_nonpos {d : ℕ} {T h : ℝ} (hh : 0 < h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ST d → E) {z : ST d} (hz : z.2 ≤ 0) :
    mT T h hh w z = 0 := by
  unfold mT; refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
  have hpos : ¬ (τ - z.2 < 0) := by linarith [hτ.1]
  have h0 : m1 h hh (τ - z.2) = 0 := by by_contra hne; exact hpos ((m1p hh).2.2.2.2 _ hne).2
  simp [h0]
lemma mollT_hasDerivAt_time {d : ℕ} {T h : ℝ} (hh : 0 < h)
    {w : ST d → ℝ} {x : Sp d} (hw : IntegrableOn (fun τ => w (x, τ)) (Ioo 0 T)) (t : ℝ) :
    HasDerivAt (fun s => mT T h hh w (x, s))
      (- ∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - t) * w (x, τ)) t := by
  obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p hh; have hdρ_cd : ContDiff ℝ ∞ (deriv (m1 h hh)) := cdDi hρ_cd
  have hdρ_supp : HasCompactSupport (deriv (m1 h hh)) :=
    hρ_supp.of_isClosed_subset isClosed_closure (tsupport_deriv_subset)
  obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mdρ, hMdρ⟩ := hdρ_supp.exists_bound_of_continuous hdρ_cd.continuous; have hMdρ0 : 0 ≤ Mdρ := le_trans (nN _) (hMdρ 0)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 T)) (x₀ := t) (s := univ)
    (F := fun (s τ : ℝ) => m1 h hh (τ - s) * w (x, τ))
    (F' := fun (s τ : ℝ) => -(deriv (m1 h hh) (τ - s) * w (x, τ)))
    (bound := fun τ => Mdρ * ‖w (x, τ)‖)
    Filter.univ_mem
    (Eventually.of_forall fun s => (hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    ((hw.norm.const_mul Mρ).mono' ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (aeA _ fun τ => by rw [nM]; exact mR (hMρ _) (nN _)))
    (((hdρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hw.aestronglyMeasurable).neg)
    (aeA _ fun τ s _ => by rw [norm_neg, nM]; exact mR (hMdρ _) (nN _))
    (hw.norm.const_mul Mdρ)
    (aeA _ fun τ s _ => by
      have h1 : HasDerivAt (fun r => τ - r) (-1) s := (hasDerivAt_id s).const_sub τ
      have h2 := ((hρ_cd.differentiable (by simp)).differentiableAt (x := τ - s)).hasDerivAt.comp s h1
      simpa only [Function.comp_def, mul_neg, mul_one, neg_mul] using h2.mul_const (w (x, τ)))
  simpa only [mT, smul_eq_mul, integral_neg] using hder.2
noncomputable def dualMollTest {d : ℕ} {Ω : Opens (Sp d)} {T h : ℝ} (hh : 0 < h)
    (χ : 𝓓(beforeFinalTime Ω (T - h), ℝ)) : 𝓓(beforeFinalTime Ω T, ℝ) := by
  let ρm : ℝ → ℝ := fun s => m1 h hh (-s); have hρ_props := m1p hh; have hρm_cont : Continuous ρm := hρ_props.1.continuous.comp continuous_neg
  have hρm_supp : HasCompactSupport ρm := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := h)) fun s hs => ?_; have h1 := hρ_props.2.2.2.2 (-s) hs
    exact ⟨by linarith, by linarith⟩
  have hfun_eq : (fun z : ST d => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t)) =
      fun z : ST d => ∫ s : ℝ, ρm s • χ (z.1, z.2 + s) := by
    ext z; have h1 := integral_sub_left_eq_self (fun t : ℝ => m1 h hh (z.2 - t) * χ (z.1, t)) (μ := volume) z.2; have h2 := integral_neg_eq_self (fun u : ℝ => m1 h hh u * χ (z.1, z.2 - u)) (μ := volume); dsimp only [ρm, smul_eq_mul]; rw [← h1]
    have heq : (fun t : ℝ => m1 h hh (z.2 - (z.2 - t)) * χ (z.1, z.2 - t)) =
        fun t : ℝ => m1 h hh t * χ (z.1, z.2 - t) := by ext t; simp
    rw [heq, ← h2]; refine iCA (aeA _ fun s => ?_); simp only [sub_neg_eq_add]
  have hcd : ContDiff ℝ ∞ (fun z : ST d => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t)) := by
    rw [hfun_eq]; exact contDiff_infty_time_shift_integral hρm_cont hρm_supp χ.contDiff χ.hasCompactSupport
  let K : Set (ST d) := tsupport (χ : ST d → ℝ); have hK_comp : IsCompact K := χ.hasCompactSupport; let Kx : Set (Sp d) := Prod.fst '' K; let Kt : Set ℝ := Prod.snd '' K; have hKx_comp : IsCompact Kx := hK_comp.image cFst; have hKt_comp : IsCompact Kt := hK_comp.image cSnd
  have hKt_sub : Kt ⊆ Iio (T - h) := by rintro t ⟨z, hz, rfl⟩; exact (χ.tsupport_subset hz).2
  have hKx_sub : Kx ⊆ (Ω : Set (Sp d)) := by rintro x ⟨z, hz, rfl⟩; exact (χ.tsupport_subset hz).1
  let Kshift : Set ℝ := (fun p : ℝ × ℝ => p.1 + p.2) '' (Kt ×ˢ Icc (-h) 0)
  have hKshift_comp : IsCompact Kshift :=
    (hKt_comp.prod isCompact_Icc).image (cFst.add cSnd)
  have hsupp_sub : Function.support (fun z : ST d => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t)) ⊆
      Kx ×ˢ Kshift := by
    intro z hz; rw [Function.mem_support] at hz
    by_contra hnot
    apply hz; refine integral_eq_zero_of_ae (aeA _ fun t => ?_)
    by_cases h1 : m1 h hh (z.2 - t) = 0
    · simp [h1]
    · by_cases h2 : χ (z.1, t) = 0
      · simp [h2]
      · exfalso; apply hnot
        have hm : (z.1, t) ∈ K := subset_tsupport _ h2; have hmt : t ∈ Kt := ⟨(z.1, t), hm, rfl⟩; have hmx : z.1 ∈ Kx := ⟨(z.1, t), hm, rfl⟩; have hmb := hρ_props.2.2.2.2 (z.2 - t) h1
        refine ⟨hmx, ⟨(t, z.2 - t), ⟨hmt, ⟨hmb.1.le, hmb.2.le⟩⟩, by ring⟩⟩
  have hcsupp : HasCompactSupport (fun z : ST d => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t)) :=
    HasCompactSupport.of_support_subset_isCompact (hKx_comp.prod hKshift_comp) hsupp_sub
  have htsub : tsupport (fun z : ST d => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t)) ⊆
      (beforeFinalTime Ω T : Set (ST d)) := by
    refine ((closure_mono hsupp_sub).trans (hKx_comp.prod hKshift_comp).isClosed.closure_eq.le).trans ?_; rintro ⟨x, τ⟩ ⟨hx, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩⟩; have ht_lt : t < T - h := hKt_sub ht
    exact ⟨hKx_sub hx, by change t + s < T; linarith [hs.2]⟩
  exact ⟨fun z => ∫ t : ℝ, m1 h hh (z.2 - t) * χ (z.1, t), hcd, hcsupp, htsub⟩
lemma dualMollTest_derivs {d : ℕ} {Ω : Opens (Sp d)} {T h : ℝ} (hh : 0 < h)
    (χ : 𝓓(beforeFinalTime Ω (T - h), ℝ)) (z : ST d) :
    dx (dualMollTest hh χ) z = ∫ t : ℝ, m1 h hh (z.2 - t) • dx χ (z.1, t) ∧
    dt (dualMollTest hh χ) z = ∫ t : ℝ, deriv (m1 h hh) (z.2 - t) * χ (z.1, t) := by
  obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p hh; have hdρ_cd : ContDiff ℝ ∞ (deriv (m1 h hh)) := cdDi hρ_cd
  have hdρ_supp : HasCompactSupport (deriv (m1 h hh)) :=
    hρ_supp.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  obtain ⟨⟨hdx_cd, hdx_supp, _⟩, _, _, _, _⟩ := tfdp χ; obtain ⟨Mχ, hMχ⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous; obtain ⟨Mdx, hMdx⟩ := hdx_supp.exists_bound_of_continuous hdx_cd.continuous; obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mdρ, hMdρ⟩ := hdρ_supp.exists_bound_of_continuous hdρ_cd.continuous
  have hχ_slice_supp : HasCompactSupport (fun t : ℝ => χ (z.1, t)) := by
    obtain ⟨R, hR⟩ := χ.hasCompactSupport.isBounded.subset_closedBall (0 : ST d); refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun t ht => ?_; have hle := hR (subset_tsupport (χ : ST d → ℝ) ht); simp only [Metric.mem_closedBall, dist_zero_right] at hle ⊢; exact (le_max_right _ _).trans hle
  have hρ_shift_int : Integrable (fun t : ℝ => m1 h hh (z.2 - t)) volume :=
    (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_sub_left z.2
  have hdρ_shift_int : Integrable (fun t : ℝ => deriv (m1 h hh) (z.2 - t)) volume :=
    (hdρ_cd.continuous.integrable_of_hasCompactSupport hdρ_supp).comp_sub_left z.2
  constructor
  · -- `dx (dualMollTest hh χ) z`
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (x₀ := z.1)
      (F := fun (x : Sp d) (t : ℝ) => m1 h hh (z.2 - t) * χ (x, t))
      (F' := fun (x : Sp d) (t : ℝ) => m1 h hh (z.2 - t) • toD ℝ (Sp d) (dx χ (x, t)))
      (bound := fun t => ‖m1 h hh (z.2 - t)‖ * Mdx)
      Filter.univ_mem
      (Eventually.of_forall fun x => ((hρ_cd.continuous.comp (cC.sub cId)).mul (χ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable)
      ((hρ_shift_int.norm.mul_const Mχ).mono' ((hρ_cd.continuous.comp (cC.sub cId)).mul (χ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
        (aeA _ fun t => by rw [nM]; exact mL (hMχ _) (nN _)))
      ((hρ_cd.continuous.comp (cC.sub cId)).smul ((toD ℝ (Sp d)).continuous.comp (hdx_cd.continuous.comp (cC.prodMk cId)))).aestronglyMeasurable
      (aeA _ fun t x _ => by
        rw [nS, LinearIsometryEquiv.norm_map]
        exact mL (hMdx _) (nN _))
      (hρ_shift_int.norm.mul_const Mdx)
      (aeA _ fun t x _ => by
        have h1 := ((χ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
        have h2 : HasFDerivAt (fun x' : Sp d => (x', t)) (ContinuousLinearMap.inl ℝ (Sp d) ℝ) x :=
          (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
        have h3 := h1.comp x h2
        have hdx_pt : toD ℝ (Sp d) (dx χ (x, t)) =
            (fderiv ℝ (χ : ST d → ℝ) (x, t)).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ) := by
          simp only [dx, gradient, LinearIsometryEquiv.apply_symm_apply]; exact h3.fderiv
        simpa only [Function.comp_def, ← hdx_pt] using h3.const_mul (m1 h hh (z.2 - t)))
    have hint_g : Integrable (fun t : ℝ => m1 h hh (z.2 - t) • dx χ (z.1, t)) volume :=
      (hρ_shift_int.norm.mul_const Mdx).mono'
        ((hρ_cd.continuous.comp (cC.sub cId)).smul (hdx_cd.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
        (aeA _ fun t => by rw [nS]; exact mL (hMdx _) (nN _))
    have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
    have hmap : ∫ t : ℝ, m1 h hh (z.2 - t) • toD ℝ (Sp d) (dx χ (z.1, t)) =
        toD ℝ (Sp d) (∫ t : ℝ, m1 h hh (z.2 - t) • dx χ (z.1, t)) := by
      change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun t => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
    rw [hmap] at hfd
    have hgrad : HasGradientAt (fun x => dualMollTest hh χ (x, z.2))
        (∫ t : ℝ, m1 h hh (z.2 - t) • dx χ (z.1, t)) z.1 := by
      rw [hasGradientAt_iff_hasFDerivAt]; exact hfd
    exact hgrad.gradient
  · -- `dt (dualMollTest hh χ) z`
    have hχ_int : Integrable (fun t : ℝ => χ (z.1, t)) volume :=
      (χ.contDiff.continuous.comp (cC.prodMk cId)).integrable_of_hasCompactSupport hχ_slice_supp
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (x₀ := z.2) (s := univ)
      (F := fun (τ t : ℝ) => m1 h hh (τ - t) * χ (z.1, t))
      (F' := fun (τ t : ℝ) => deriv (m1 h hh) (τ - t) * χ (z.1, t))
      (bound := fun t => Mdρ * ‖χ (z.1, t)‖)
      Filter.univ_mem
      (Eventually.of_forall fun τ => ((hρ_cd.continuous.comp (cC.sub cId)).mul (χ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable)
      ((hχ_int.norm.const_mul Mρ).mono' ((hρ_cd.continuous.comp (cC.sub cId)).mul (χ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
        (aeA _ fun t => by rw [nM]; exact mR (hMρ _) (nN _)))
      ((hdρ_cd.continuous.comp (cC.sub cId)).mul (χ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
      (aeA _ fun t τ _ => by rw [nM]; exact mR (hMdρ _) (nN _))
      (hχ_int.norm.const_mul Mdρ)
      (aeA _ fun t τ _ => by
        have h1 : HasDerivAt (fun r => r - t) 1 τ := (hasDerivAt_id τ).sub_const t
        have h2 := ((hρ_cd.differentiable (by simp)).differentiableAt (x := τ - t)).hasDerivAt.comp τ h1
        simpa only [Function.comp_def, mul_one] using h2.mul_const (χ (z.1, t)))
    exact hder.2.deriv
lemma mollified_weak_diff_eq {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T h : ℝ} (hT : 0 < T) (hh : 0 < h) (_hhT : 6 * h < T)
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} {G : ST d → Sp d}
    (hu₀ : MemLp u₀ 2 (volume.restrict (Ω : Set (Sp d))))
    (hf : IntegrableOn f (cylinder Ω T : Set (ST d)))
    (hG_mem : MemLp u 2 (volume.restrict (cylinder Ω T : Set (ST d))) ∧ MemLp G 2 (volume.restrict (cylinder Ω T : Set (ST d))))
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ), (∫ z in (cylinder Ω T : Set (ST d)), inner ℝ (G z) (dx φ z) - u z * dt φ z) = (∫ z in (cylinder Ω T : Set (ST d)), f z * φ z) + ∫ x in (Ω : Set (Sp d)), u₀ x * φ (x, 0))
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    (χ : 𝓓(beforeFinalTime Ω (T - h), ℝ)) :
    (∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h), (inner ℝ (mT T h hh (fun z => G z - dx (vS d g F) z) z) (dx χ z) + dt (mT T h hh (fun z => u z - vS d g F z)) z * χ z)) =
    ∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h),
      (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z := by
  let v := vS d g F; let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let Qh : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Qset) := ⟨by rw [mRA]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Sp d))) := ⟨by rw [mRA]; exact hΩ_fin⟩
  obtain ⟨⟨Mv, hMv⟩, ⟨Mgv, hMgv⟩, hv_cont, hgv_cont⟩ :=
    vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
  have hv_int : IntegrableOn v Qset := by
    refine (iOC (C := max Mv 0) (hs := hQ_fin.ne)).mono'
      ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet) ?_
    filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz
    exact (hMv z hz.2.1 hz.2.2).trans (le_max_left _ _)
  have hgv_int : IntegrableOn (dx v) Qset := by
    refine (iOC (C := max Mgv 0) (hs := hQ_fin.ne)).mono'
      ((hgv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet) ?_
    filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz
    exact (hMgv z hz.2.1 hz.2.2).trans (le_max_left _ _)
  have hu_int : IntegrableOn u Qset := hG_mem.1.integrable (by norm_num)
  have hG_int : IntegrableOn G Qset := hG_mem.2.integrable (by norm_num)
  have hu₀_int : IntegrableOn u₀ (Ω : Set (Sp d)) := hu₀.integrable (by norm_num)
  have hg_int : IntegrableOn g (Ω : Set (Sp d)) := (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp).integrableOn; have hF_int : IntegrableOn F Qset := (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp).integrableOn; have hdu_int : IntegrableOn (fun z => u z - v z) Qset := hu_int.sub hv_int; have hdG_int : IntegrableOn (fun z => G z - dx v z) Qset := hG_int.sub hgv_int; have hdf_int : IntegrableOn (fun z => f z - F z) Qset := hf.sub hF_int; have hdu₀_int : IntegrableOn (fun x => u₀ x - g x) (Ω : Set (Sp d)) := hu₀_int.sub hg_int; obtain ⟨hρ_cd, hρ_supp, _, _, hρ_zero⟩ := m1p hh; have hdρ_cd : ContDiff ℝ ∞ (deriv (m1 h hh)) := cdDi hρ_cd
  have hdρ_supp : HasCompactSupport (deriv (m1 h hh)) :=
    hρ_supp.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mdρ, hMdρ⟩ := hdρ_supp.exists_bound_of_continuous hdρ_cd.continuous; obtain ⟨⟨hdx_cd, hdx_supp, hdx_sub⟩, _, _, _, _⟩ := tfdp χ; obtain ⟨Mχ, hMχ⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous; obtain ⟨Mdx, hMdx⟩ := hdx_supp.exists_bound_of_continuous hdx_cd.continuous
  have hmQ : (volume : Measure (ST d)).restrict Qset =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
  have hmQh : (volume : Measure (ST d)).restrict Qh =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) = _; rw [mVP, ← mPR]
  have hfin_I : volume (Ioo 0 (T - h)) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hqmp_proj : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
      (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))).prod (volume.restrict (Ioo 0 T)))
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    have hmeas_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) :=
      (mFst.comp mFst).prodMk mSnd
    refine ⟨hmeas_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hmeas_p hs, Measure.prod_apply (hmeas_p hs)]; rw [Measure.prod_apply hs] at h0
    have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) =
        Prod.mk p.1 ⁻¹' s := fun _ => rfl
    simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
  have hmoll_int : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (A : ST d → E) (B : ST d → E) (κ : ℝ → ℝ),
      IntegrableOn A Qset → Continuous B → HasCompactSupport B → Continuous κ → HasCompactSupport κ →
      IntegrableOn (fun z => inner ℝ (∫ τ in Ioo 0 T, κ (τ - z.2) • A (z.1, τ)) (B z)) Qh := by
    intro E _ _ _ A B κ hA_i hB_c hB_s hκ_c hκ_s; obtain ⟨MB, hMB⟩ := hB_s.exists_bound_of_continuous hB_c; obtain ⟨Mκ, hMκ⟩ := hκ_s.exists_bound_of_continuous hκ_c; have hMκ0 : 0 ≤ Mκ := le_trans (nN _) (hMκ 0)
    have hA_p : Integrable A ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]
    have hmeas : AEStronglyMeasurable (fun p : ST d => inner ℝ (∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)) (B p))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
      have h1 := (hκ_c.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul
        (hA_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)
      exact h1.integral_prod_right'.inner hB_c.aestronglyMeasurable
    have hdom := (hA_p.norm.integral_prod_left.const_mul (Mκ * MB)).mul_prod
      (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
    refine hdom.mono' hmeas ?_
    filter_upwards [qFst.ae hA_p.prod_right_ae] with p hp
    rw [mul_one]; have h1 := abs_real_inner_le_norm (∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)) (B p); rw [← rNA] at h1
    have h2 : ‖∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)‖ ≤ Mκ * ∫ τ in Ioo 0 T, ‖A (p.1, τ)‖ := by
      calc ‖∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)‖
          ≤ ∫ τ in Ioo 0 T, ‖κ (τ - p.2) • A (p.1, τ)‖ := nI _
        _ ≤ ∫ τ in Ioo 0 T, Mκ * ‖A (p.1, τ)‖ :=
            iMnN (aeA _ fun _ => nN _) (hp.norm.const_mul Mκ)
              (aeA _ fun τ => by dsimp only; rw [nS]; exact mR (hMκ _) (nN _))
        _ = Mκ * ∫ τ in Ioo 0 T, ‖A (p.1, τ)‖ := iCM _ _
    calc ‖inner ℝ (∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)) (B p)‖
        ≤ (Mκ * ∫ τ in Ioo 0 T, ‖A (p.1, τ)‖) * MB :=
          h1.trans (mLM h2 (hMB p) (nN _) (mNN hMκ0 (integral_nonneg fun _ => nN _)))
      _ = Mκ * MB * ∫ τ in Ioo 0 T, ‖A (p.1, τ)‖ := by ring
  have hswap : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (A : ST d → E) (B : ST d → E) (κ : ℝ → ℝ),
      IntegrableOn A Qset → Continuous B → HasCompactSupport B →
      (∀ z, B z ≠ 0 → z.2 < T - h) →
      Continuous κ → HasCompactSupport κ → (∀ s, 0 ≤ s → κ s = 0) →
      (∫ z in Qset, inner ℝ (A z) (∫ t : ℝ, κ (z.2 - t) • B (z.1, t))) =
      ∫ z in Qh, inner ℝ (∫ τ in Ioo 0 T, κ (τ - z.2) • A (z.1, τ)) (B z) := by
    intro E _ _ _ A B κ hA_int hB_cont hB_supp hB_time hκ_cont hκ_supp hκ_zero; obtain ⟨MB, hMB⟩ := hB_supp.exists_bound_of_continuous hB_cont; obtain ⟨Mκ, hMκ⟩ := hκ_supp.exists_bound_of_continuous hκ_cont; have hMκ0 : 0 ≤ Mκ := le_trans (nN _) (hMκ 0); have hκ_int : Integrable κ volume := hκ_cont.integrable_of_hasCompactSupport hκ_supp
    have hA_prod : Integrable A ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
    have h3d : Integrable (fun p : (ST d) × ℝ => κ (p.1.2 - p.2) * inner ℝ (A p.1) (B (p.1.1, p.2)))
        ((volume.restrict Qset).prod (volume.restrict (Ioo 0 (T - h)))) := by
      have hmeas : AEStronglyMeasurable (fun p : (ST d) × ℝ => κ (p.1.2 - p.2) * inner ℝ (A p.1) (B (p.1.1, p.2)))
          ((volume.restrict Qset).prod (volume.restrict (Ioo 0 (T - h)))) :=
        ((hκ_cont.measurable.comp ((mSnd.comp mFst).sub mSnd)).aestronglyMeasurable).mul
          ((hA_int.aestronglyMeasurable.comp_fst).inner (hB_cont.comp ((cFst.comp cFst).prodMk cSnd)).aestronglyMeasurable)
      have hdom : Integrable (fun p : (ST d) × ℝ => (Mκ * MB * ‖A p.1‖) * (1 : ℝ))
          ((volume.restrict Qset).prod (volume.restrict (Ioo 0 (T - h)))) :=
        (hA_int.norm.const_mul (Mκ * MB)).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
      refine hdom.mono' hmeas (aeA _ fun p => ?_); rw [mul_one, nM]; have h1 := abs_real_inner_le_norm (A p.1) (B (p.1.1, p.2)); rw [← rNA] at h1
      calc ‖κ (p.1.2 - p.2)‖ * ‖inner ℝ (A p.1) (B (p.1.1, p.2))‖
          ≤ Mκ * (‖A p.1‖ * MB) := mLM (hMκ _) (h1.trans (mL (hMB _) (nN _)))
            (nN _) hMκ0
        _ = Mκ * MB * ‖A p.1‖ := by ring
    have hlhs : (∫ z in Qset, inner ℝ (A z) (∫ t : ℝ, κ (z.2 - t) • B (z.1, t))) =
        ∫ z in Qset, ∫ t in Ioo 0 (T - h), κ (z.2 - t) * inner ℝ (A z) (B (z.1, t)) := by
      refine iSC (cylinder Ω T).isOpen.measurableSet fun z hz => ?_
      have hint_t : Integrable (fun t : ℝ => κ (z.2 - t) • B (z.1, t)) volume :=
        ((hκ_int.comp_sub_left z.2).norm.mul_const MB).mono'
          ((hκ_cont.comp (cC.sub cId)).smul (hB_cont.comp (cC.prodMk cId))).aestronglyMeasurable
          (aeA _ fun t => by rw [nS]; exact mL (hMB _) (nN _))
      have h1 : inner ℝ (A z) (∫ t : ℝ, κ (z.2 - t) • B (z.1, t)) =
          ∫ t : ℝ, κ (z.2 - t) * inner ℝ (A z) (B (z.1, t)) := by
        rw [← integral_inner hint_t (A z)]; refine iCA (aeA _ fun t => ?_); dsimp only; rw [inner_smul_right]
      rw [h1, ← integral_indicator mIoo]; refine iCA (aeA _ fun t => ?_)
      by_cases ht : t ∈ Ioo 0 (T - h)
      · rw [iM ht]
      · rw [iNM ht]
        by_cases ht0 : t ≤ 0
        · dsimp only; rw [hκ_zero (z.2 - t) (by linarith [hz.2.1]), zero_mul]
        · push Not at ht0
          have htT : ¬ (t < T - h) := fun hlt => ht ⟨ht0, hlt⟩
          have hB0 : B (z.1, t) = 0 := by by_contra hne; exact htT (hB_time _ hne)
          simp [hB0]
    rw [hlhs, iIS h3d]
    have hrhs_eq : (∫ t in Ioo 0 (T - h), ∫ z in Qset, κ (z.2 - t) * inner ℝ (A z) (B (z.1, t))) =
        ∫ t in Ioo 0 (T - h), ∫ x in (Ω : Set (Sp d)),
          inner ℝ (∫ τ in Ioo 0 T, κ (τ - t) • A (x, τ)) (B (x, t)) := by
      have hslice_ae := h3d.swap.prod_right_ae; refine iCA ?_
      filter_upwards [hslice_ae] with t ht_int
      have ht_int' : Integrable (fun z : ST d => κ (z.2 - t) * inner ℝ (A z) (B (z.1, t)))
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        rw [← hmQ]; exact ht_int
      rw [hmQ, iP _ ht_int']; refine iCA ?_
      filter_upwards [hA_prod.prod_right_ae] with x hx_int
      have hint_τ : Integrable (fun τ : ℝ => κ (τ - t) • A (x, τ)) (volume.restrict (Ioo 0 T)) :=
        (hx_int.norm.const_mul Mκ).mono'
          ((hκ_cont.comp (cId.sub cC)).aestronglyMeasurable.smul hx_int.aestronglyMeasurable)
          (aeA _ fun τ => by rw [nS]; exact mR (hMκ _) (nN _))
      rw [real_inner_comm, ← integral_inner hint_τ (B (x, t))]; refine iCA (aeA _ fun τ => ?_); dsimp only; rw [inner_smul_right, real_inner_comm]
    have h2d : Integrable (fun p : ST d => inner ℝ (∫ τ in Ioo 0 T, κ (τ - p.2) • A (p.1, τ)) (B p))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
      rw [← hmQh]; exact hmoll_int A B κ hA_int hB_cont hB_supp hκ_cont hκ_supp
    rw [hrhs_eq, hmQh]; exact (integral_prod_symm _ h2d).symm
  let φ := dualMollTest hh χ
  have hdiff_eq :
      (∫ z in Qset, inner ℝ (G z - dx v z) (dx φ z) - (u z - v z) * dt φ z) =
      (∫ z in Qset, (f z - F z) * φ z) + ∫ x in (Ω : Set (Sp d)), (u₀ x - g x) * φ (x, 0) := by
    have hu_eq := hweak φ; have hv_eq := vSol_weak_heat_eq hd hT hg_cd hg_supp hF_cd hF_supp hF_time φ; obtain ⟨⟨hφdx_cd, hφdx_supp, _⟩, ⟨hφdt_cd, hφdt_supp, _⟩, _, _, _⟩ := tfdp φ; obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous; obtain ⟨Mφdx, hMφdx⟩ := hφdx_supp.exists_bound_of_continuous hφdx_cd.continuous; obtain ⟨Mφdt, hMφdt⟩ := hφdt_supp.exists_bound_of_continuous hφdt_cd.continuous
    have hi_lhs : ∀ (A : ST d → Sp d) (B : ST d → ℝ),
        IntegrableOn A Qset → IntegrableOn B Qset →
        IntegrableOn (fun z => inner ℝ (A z) (dx φ z) - B z * dt φ z) Qset := fun A B hA hB =>
      ((hA.norm.mul_const Mφdx).mono' (hA.aestronglyMeasurable.inner hφdx_cd.continuous.aestronglyMeasurable.restrict)
        (aeA _ fun z => by
          have := abs_real_inner_le_norm (A z) (dx φ z); rw [← rNA] at this
          exact this.trans (mL (hMφdx z) (nN _)))).sub
      ((hB.norm.mul_const Mφdt).mono' (hB.aestronglyMeasurable.mul hφdt_cd.continuous.aestronglyMeasurable.restrict)
        (aeA _ fun z => by rw [nM]; exact mL (hMφdt z) (nN _)))
    have hi_f : ∀ (A : ST d → ℝ), IntegrableOn A Qset → IntegrableOn (fun z => A z * φ z) Qset := fun A hA =>
      (hA.norm.mul_const Mφ).mono' (hA.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable.restrict)
        (aeA _ fun z => by rw [nM]; exact mL (hMφ z) (nN _))
    have hi_0 : ∀ (A : Sp d → ℝ), IntegrableOn A (Ω : Set (Sp d)) →
        IntegrableOn (fun x => A x * φ (x, 0)) (Ω : Set (Sp d)) := fun A hA =>
      (hA.norm.mul_const Mφ).mono'
        (hA.aestronglyMeasurable.mul (φ.contDiff.continuous.comp (cId.prodMk cC)).aestronglyMeasurable.restrict)
        (aeA _ fun x => by rw [nM]; exact mL (hMφ _) (nN _))
    have h1 : (∫ z in Qset, inner ℝ (G z - dx v z) (dx φ z) - (u z - v z) * dt φ z) =
        (∫ z in Qset, inner ℝ (G z) (dx φ z) - u z * dt φ z) -
        (∫ z in Qset, inner ℝ (dx v z) (dx φ z) - v z * dt φ z) := by
      rw [← iS (hi_lhs G u hG_int hu_int) (hi_lhs (dx v) v hgv_int hv_int)]; refine iCA (aeA _ fun z => ?_); dsimp only; rw [inner_sub_left]; ring
    have h2 : (∫ z in Qset, (f z - F z) * φ z) =
        (∫ z in Qset, f z * φ z) - ∫ z in Qset, F z * φ z := by
      rw [← iS (hi_f f hf) (hi_f F hF_int)]
      refine iCA (aeA _ fun z => by ring)
    have h3 : (∫ x in (Ω : Set (Sp d)), (u₀ x - g x) * φ (x, 0)) =
        (∫ x in (Ω : Set (Sp d)), u₀ x * φ (x, 0)) - ∫ x in (Ω : Set (Sp d)), g x * φ (x, 0) := by
      rw [← iS (hi_0 u₀ hu₀_int) (hi_0 g hg_int)]
      refine iCA (aeA _ fun x => by ring)
    linarith
  have hχ_time : ∀ z : ST d, χ z ≠ 0 → z.2 < T - h := fun z hz => (χ.tsupport_subset (subset_tsupport _ hz)).2; have hdx_time : ∀ z : ST d, dx χ z ≠ 0 → z.2 < T - h := fun z hz => (hdx_sub (subset_tsupport _ hz)).2
  have hρ_nonneg_zero : ∀ s : ℝ, 0 ≤ s → m1 h hh s = 0 := fun s hs => by by_contra hne; linarith [(hρ_zero s hne).2]
  have hdρ_nonneg_zero : ∀ s : ℝ, 0 ≤ s → deriv (m1 h hh) s = 0 := fun s hs => by
    by_contra hne
    have hm : s ∈ tsupport (m1 h hh) := tsupport_deriv_subset (subset_tsupport _ hne)
    have hsub : tsupport (m1 h hh) ⊆ Icc (-h) 0 :=
      (closure_mono (show Function.support (m1 h hh) ⊆ Icc (-h) 0 from fun r hr => ⟨(hρ_zero r hr).1.le, (hρ_zero r hr).2.le⟩)).trans isClosed_Icc.closure_eq.le
    have hs0 : s = 0 := le_antisymm (hsub hm).2 hs
    have hd_within : HasDerivWithinAt (m1 h hh) (deriv (m1 h hh) 0) (Set.Ici 0) 0 :=
      ((hρ_cd.differentiable (by simp)).differentiableAt (x := 0)).hasDerivAt.hasDerivWithinAt
    have hcongr : HasDerivWithinAt (m1 h hh) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) (0 : ℝ)).congr (fun r hr => hρ_nonneg_zero r hr)
        (hρ_nonneg_zero 0 le_rfl)
    rw [hs0] at hne
    exact hne (by rw [← hd_within.derivWithin (uniqueDiffWithinAt_Ici 0), hcongr.derivWithin (uniqueDiffWithinAt_Ici 0)])
  have hterm1 : (∫ z in Qset, inner ℝ (G z - dx v z) (dx φ z)) =
      ∫ z in Qh, inner ℝ (mT T h hh (fun z => G z - dx v z) z) (dx χ z) := by
    have h1 := hswap (fun z => G z - dx v z) (dx χ) (m1 h hh) hdG_int hdx_cd.continuous hdx_supp hdx_time
      hρ_cd.continuous hρ_supp hρ_nonneg_zero
    refine (iCA (aeA _ fun z => ?_)).trans h1; rw [(dualMollTest_derivs hh χ z).1]
  have hterm2 : -(∫ z in Qset, (u z - v z) * dt φ z) =
      ∫ z in Qh, dt (mT T h hh (fun z => u z - v z)) z * χ z := by
    have h1 := hswap (fun z => u z - v z) (χ : ST d → ℝ) (deriv (m1 h hh)) hdu_int χ.contDiff.continuous
      χ.hasCompactSupport hχ_time hdρ_cd.continuous hdρ_supp hdρ_nonneg_zero
    have heqL : (∫ z in Qset, (u z - v z) * dt φ z) =
        ∫ z in Qset, inner ℝ (u z - v z) (∫ t : ℝ, deriv (m1 h hh) (z.2 - t) • χ (z.1, t)) := by
      refine iCA (aeA _ fun z => ?_); dsimp only [φ]; rw [(dualMollTest_derivs hh χ z).2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [heqL, h1, ← integral_neg, hmQh]
    have hdu_prod : Integrable (fun z => u z - v z)
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      rwa [← hmQ]
    refine iCA ?_
    filter_upwards [qFst.ae hdu_prod.prod_right_ae] with z hz
    have hdt := (mollT_hasDerivAt_time (w := fun z => u z - v z) hh hz z.2).deriv; dsimp only [dt] at hdt ⊢; rw [hdt, RCLike.inner_apply, conj_trivial]; simp only [smul_eq_mul]; ring
  have hterm3 : (∫ z in Qset, (f z - F z) * φ z) =
      ∫ z in Qh, mT T h hh (fun z => f z - F z) z * χ z := by
    have h1 := hswap (fun z => f z - F z) (χ : ST d → ℝ) (m1 h hh) hdf_int χ.contDiff.continuous
      χ.hasCompactSupport hχ_time hρ_cd.continuous hρ_supp hρ_nonneg_zero
    have heqL : (∫ z in Qset, (f z - F z) * φ z) =
        ∫ z in Qset, inner ℝ (f z - F z) (∫ t : ℝ, m1 h hh (z.2 - t) • χ (z.1, t)) := by
      refine iCA (aeA _ fun z => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [heqL, h1]; refine iCA (aeA _ fun z => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hterm4 : (∫ x in (Ω : Set (Sp d)), (u₀ x - g x) * φ (x, 0)) =
      ∫ z in Qh, (m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z := by
    have hint2d : Integrable (fun z : ST d => (m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z)
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
      have hdom : Integrable (fun z : ST d => (Mρ * Mχ * ‖u₀ z.1 - g z.1‖) * (1 : ℝ))
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
        (hdu₀_int.norm.const_mul (Mρ * Mχ)).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
      refine hdom.mono'
        ((((hρ_cd.continuous.comp continuous_neg).measurable.comp mSnd).aestronglyMeasurable.mul hdu₀_int.aestronglyMeasurable.comp_fst).mul χ.contDiff.continuous.aestronglyMeasurable)
        (aeA _ fun z => ?_)
      rw [mul_one, nM, nM]; have hMρ0 : 0 ≤ Mρ := le_trans (nN _) (hMρ 0)
      have h1 : ‖m1 h hh (-z.2)‖ * ‖u₀ z.1 - g z.1‖ ≤ Mρ * ‖u₀ z.1 - g z.1‖ :=
        mR (hMρ _) (nN _)
      calc ‖m1 h hh (-z.2)‖ * ‖u₀ z.1 - g z.1‖ * ‖χ z‖
          ≤ Mρ * ‖u₀ z.1 - g z.1‖ * Mχ := mLM h1 (hMχ z) (nN _) (mNN hMρ0 (nN _))
        _ = Mρ * Mχ * ‖u₀ z.1 - g z.1‖ := by ring
    rw [hmQh, iP _ hint2d]; refine iCA (aeA _ fun x => ?_)
    have hφ0 : φ (x, 0) = ∫ t in Ioo 0 (T - h), m1 h hh (-t) * χ (x, t) := by
      change ∫ t : ℝ, m1 h hh (0 - t) * χ (x, t) = _; simp only [zero_sub]; rw [← integral_indicator mIoo]; refine iCA (aeA _ fun t => ?_)
      by_cases ht : t ∈ Ioo 0 (T - h)
      · rw [iM ht]
      · rw [iNM ht]
        by_cases ht0 : t ≤ 0
        · dsimp only; rw [hρ_nonneg_zero (-t) (by linarith), zero_mul]
        · push Not at ht0
          have htT : ¬ (t < T - h) := fun hlt => ht ⟨ht0, hlt⟩
          have hχ0 : χ (x, t) = 0 := by by_contra hne; exact htT (hχ_time _ hne)
          simp [hχ0]
    dsimp only; rw [hφ0, ← iCM]
    refine iCA (aeA _ fun t => by ring)
  obtain ⟨⟨hφdx_cd, hφdx_supp, _⟩, ⟨hφdt_cd, hφdt_supp, _⟩, _, _, _⟩ := tfdp φ; obtain ⟨Mφdx, hMφdx⟩ := hφdx_supp.exists_bound_of_continuous hφdx_cd.continuous; obtain ⟨Mφdt, hMφdt⟩ := hφdt_supp.exists_bound_of_continuous hφdt_cd.continuous
  have hi_G : IntegrableOn (fun z => inner ℝ (G z - dx v z) (dx φ z)) Qset :=
    (hdG_int.norm.mul_const Mφdx).mono' (hdG_int.aestronglyMeasurable.inner hφdx_cd.continuous.aestronglyMeasurable.restrict)
      (aeA _ fun z => by
        have := abs_real_inner_le_norm (G z - dx v z) (dx φ z); rw [← rNA] at this
        exact this.trans (mL (hMφdx z) (nN _)))
  have hi_u : IntegrableOn (fun z => (u z - v z) * dt φ z) Qset :=
    (hdu_int.norm.mul_const Mφdt).mono' (hdu_int.aestronglyMeasurable.mul hφdt_cd.continuous.aestronglyMeasurable.restrict)
      (aeA _ fun z => by rw [nM]; exact mL (hMφdt z) (nN _))
  rw [iS hi_G hi_u] at hdiff_eq
  have hi1 : IntegrableOn (fun z => inner ℝ (mT T h hh (fun z => G z - dx v z) z) (dx χ z)) Qh :=
    hmoll_int (fun z => G z - dx v z) (dx χ) (m1 h hh) hdG_int hdx_cd.continuous hdx_supp hρ_cd.continuous hρ_supp
  have hi2 : IntegrableOn (fun z => dt (mT T h hh (fun z => u z - v z)) z * χ z) Qh := by
    have hraw := (hmoll_int (fun z => u z - v z) (χ : ST d → ℝ) (deriv (m1 h hh)) hdu_int χ.contDiff.continuous χ.hasCompactSupport hdρ_cd.continuous hdρ_supp).neg; refine hraw.congr ?_
    have hdu_p : Integrable (fun z => u z - v z)
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
    rw [hmQh]
    filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
    have hdt := (mollT_hasDerivAt_time (w := fun z => u z - v z) hh hz z.2).deriv; dsimp only [dt, Pi.neg_apply] at hdt ⊢; rw [hdt, RCLike.inner_apply, conj_trivial]; simp only [smul_eq_mul]; ring
  have hi3 : IntegrableOn (fun z => mT T h hh (fun z => f z - F z) z * χ z) Qh := by
    have hraw := hmoll_int (fun z => f z - F z) (χ : ST d → ℝ) (m1 h hh) hdf_int
      χ.contDiff.continuous χ.hasCompactSupport hρ_cd.continuous hρ_supp
    refine hraw.congr (aeA _ fun z => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hi4 : IntegrableOn (fun z => (m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z) Qh := by
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hdom := (hdu₀_int.norm.const_mul (Mρ * Mχ)).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
    refine hdom.mono'
      ((((hρ_cd.continuous.comp continuous_neg).measurable.comp mSnd).aestronglyMeasurable.mul hdu₀_int.aestronglyMeasurable.comp_fst).mul χ.contDiff.continuous.aestronglyMeasurable)
      (aeA _ fun z => ?_)
    rw [mul_one, nM, nM]; have hMρ0 : 0 ≤ Mρ := le_trans (nN _) (hMρ 0)
    have h1 : ‖m1 h hh (-z.2)‖ * ‖u₀ z.1 - g z.1‖ ≤ Mρ * ‖u₀ z.1 - g z.1‖ :=
      mR (hMρ _) (nN _)
    calc ‖m1 h hh (-z.2)‖ * ‖u₀ z.1 - g z.1‖ * ‖χ z‖
        ≤ Mρ * ‖u₀ z.1 - g z.1‖ * Mχ := mLM h1 (hMχ z) (nN _) (mNN hMρ0 (nN _))
      _ = Mρ * Mχ * ‖u₀ z.1 - g z.1‖ := by ring
  rw [iA hi1 hi2]
  have hrhs_split : (∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z) =
      (∫ z in Qh, mT T h hh (fun z => f z - F z) z * χ z) +
      ∫ z in Qh, (m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * χ z := by
    rw [← iA hi3 hi4]
    refine iCA (aeA _ fun z => by ring)
  rw [hrhs_split, ← hterm1, ← hterm3, ← hterm4]; linarith [hterm2, hdiff_eq]
lemma mTp {d : ℕ} {Ω : Opens (Sp d)} {T h : ℝ} (hh : 0 < h)
    (φ : 𝓓(cylinder Ω T, ℝ)) :
    ContDiff ℝ ∞ (mT T h hh (φ : ST d → ℝ)) ∧
    (∀ z : ST d, mT T h hh (φ : ST d → ℝ) z ≠ 0 → z.1 ∈ Prod.fst '' tsupport (φ : ST d → ℝ)) ∧
    (∀ z : ST d, dx (mT T h hh (φ : ST d → ℝ)) z = mT T h hh (dx φ) z) := by
  obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p hh
  have heq : mT T h hh (φ : ST d → ℝ) = fun z => ∫ s : ℝ, m1 h hh s • φ (z.1, z.2 + s) := by
    funext z; unfold mT
    rw [← integral_indicator mIoo]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun s : ℝ => (Ioo 0 T).indicator (fun τ => m1 h hh (τ - z.2) • φ (z.1, τ)) s) z.2
    rw [← hshift]; refine iCA (aeA _ fun s => ?_); dsimp only
    by_cases hs : s + z.2 ∈ Ioo 0 T
    · rw [iM hs]; simp only [add_sub_cancel_right, add_comm]
    · rw [iNM hs]
      have hnot : (z.1, z.2 + s) ∉ tsupport (φ : ST d → ℝ) := fun hm =>
        hs (by rw [add_comm]; exact (φ.tsupport_subset hm).2)
      rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
  refine ⟨by rw [heq]; exact contDiff_infty_time_shift_integral hρ_cd.continuous hρ_supp φ.contDiff φ.hasCompactSupport, ?_, ?_⟩
  · intro z hz
    by_contra hnot
    apply hz; unfold mT; refine setIntegral_eq_zero_of_forall_eq_zero fun τ _ => ?_; have h0 : φ (z.1, τ) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨(z.1, τ), hm, rfl⟩; simp [h0]
  · intro z
    obtain ⟨⟨hdx_cd, hdx_supp, _⟩, _, _, _, _⟩ := tfdp φ; obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous; obtain ⟨Mdx, hMdx⟩ := hdx_supp.exists_bound_of_continuous hdx_cd.continuous; obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous
    have hfin_I : volume (Ioo 0 T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioo 0 T)) (x₀ := z.1)
      (F := fun (x : Sp d) (τ : ℝ) => m1 h hh (τ - z.2) * φ (x, τ))
      (F' := fun (x : Sp d) (τ : ℝ) => m1 h hh (τ - z.2) • toD ℝ (Sp d) (dx φ (x, τ)))
      (bound := fun _ => Mρ * Mdx)
      Filter.univ_mem
      (Eventually.of_forall fun x => ((hρ_cd.continuous.comp (cId.sub cC)).mul (φ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable)
      ((iOC (C := Mρ * Mφ) (hs := hfin_I.ne)).mono' ((hρ_cd.continuous.comp (cId.sub cC)).mul (φ.contDiff.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
        (aeA _ fun τ => by rw [nM]; exact mLM (hMρ _) (hMφ _) (nN _) (le_trans (nN _) (hMρ 0))))
      ((hρ_cd.continuous.comp (cId.sub cC)).smul ((toD ℝ (Sp d)).continuous.comp (hdx_cd.continuous.comp (cC.prodMk cId)))).aestronglyMeasurable
      (aeA _ fun τ x _ => by
        rw [nS, LinearIsometryEquiv.norm_map]
        exact mLM (hMρ _) (hMdx _) (nN _) (le_trans (nN _) (hMρ 0)))
      (iOC (C := Mρ * Mdx) (hs := hfin_I.ne))
      (aeA _ fun τ x _ => by
        have h1 := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := (x, τ))).hasFDerivAt
        have h2 : HasFDerivAt (fun x' : Sp d => (x', τ)) (ContinuousLinearMap.inl ℝ (Sp d) ℝ) x :=
          (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const τ x)
        have h3 := h1.comp x h2
        have hdx_pt : toD ℝ (Sp d) (dx φ (x, τ)) =
            (fderiv ℝ (φ : ST d → ℝ) (x, τ)).comp (ContinuousLinearMap.inl ℝ (Sp d) ℝ) := by
          simp only [dx, gradient, LinearIsometryEquiv.apply_symm_apply]; exact h3.fderiv
        simpa only [Function.comp_def, ← hdx_pt] using h3.const_mul (m1 h hh (τ - z.2)))
    have hint_g : Integrable (fun τ : ℝ => m1 h hh (τ - z.2) • dx φ (z.1, τ)) (volume.restrict (Ioo 0 T)) :=
      (iOC (C := Mρ * Mdx) (hs := hfin_I.ne)).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).smul (hdx_cd.continuous.comp (cC.prodMk cId))).aestronglyMeasurable
        (aeA _ fun τ => by rw [nS]; exact mLM (hMρ _) (hMdx _) (nN _) (le_trans (nN _) (hMρ 0)))
    have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
    have hmap : ∫ τ in Ioo 0 T, m1 h hh (τ - z.2) • toD ℝ (Sp d) (dx φ (z.1, τ)) =
        toD ℝ (Sp d) (∫ τ in Ioo 0 T, m1 h hh (τ - z.2) • dx φ (z.1, τ)) := by
      change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun τ => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
    rw [hmap] at hfd
    have hgrad : HasGradientAt (fun x => mT T h hh (φ : ST d → ℝ) (x, z.2))
        (mT T h hh (dx φ) z) z.1 := by
      rw [hasGradientAt_iff_hasFDerivAt]; simpa only [mT, smul_eq_mul] using hfd
    exact hgrad.gradient
lemma mollT_vSol_smooth_approx {d : ℕ} (hd : 1 ≤ d) {T h : ℝ} (hT : 0 < T) (hh : 0 < h)
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T) :
    let V := mT T h hh (vS d g F); let GV := mT T h hh (dx (vS d g F))
    ∃ (Mv Mgv : ℝ) (Vseq : ℕ → ST d → ℝ),
      (∀ z, 0 ≤ V z) ∧ (∀ z, ‖V z‖ ≤ Mv) ∧ (∀ z, ‖GV z‖ ≤ Mgv) ∧
      Continuous V ∧ Continuous GV ∧ (∀ z, dx V z = GV z) ∧
      (∀ j, ContDiff ℝ ∞ (Vseq j) ∧ Continuous (dx (Vseq j)) ∧ (∀ z, 0 ≤ Vseq j z) ∧ (∀ z, ‖Vseq j z‖ ≤ Mv) ∧ (∀ z, ‖dx (Vseq j) z‖ ≤ Mgv)) ∧
      (∀ z, Tendsto (fun j => Vseq j z) atTop (nhds (V z))) ∧
      (∀ z, Tendsto (fun j => dx (Vseq j) z) atTop (nhds (GV z))) := by
  intro V GV
  obtain ⟨⟨Mv, hMv⟩, ⟨Mgv, hMgv⟩, hv_cont, hgv_cont⟩ :=
    vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
  have hMv0 : 0 ≤ Mv := le_trans (nN _) (hMv (0, T / 2) (by positivity) (by linarith))
  have hMgv0 : 0 ≤ Mgv := le_trans (nN _) (hMgv (0, T / 2) (by positivity) (by linarith))
  obtain ⟨hρ_cd, hρ_supp, hρ_nn, hρ_int1, _⟩ := m1p hh; obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous
  have hfin_I : volume (Ioo 0 T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hρ_int_le1 : ∀ t : ℝ, ∫ τ in Ioo 0 T, m1 h hh (τ - t) ≤ 1 := fun t => by
    have hint_all : Integrable (fun τ : ℝ => m1 h hh (τ - t)) volume :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_sub_right t
    calc ∫ τ in Ioo 0 T, m1 h hh (τ - t)
        ≤ ∫ τ : ℝ, m1 h hh (τ - t) :=
          iSL hint_all (aeA _ fun _ => hρ_nn _)
      _ = 1 := by rw [integral_sub_right_eq_self _ t, hρ_int1]
  have hV_nn : ∀ z, 0 ≤ V z := fun z =>
    iSN mIoo fun τ _ => mNN (hρ_nn _) (vSol_nonneg hg_nn hF_nn _)
  have hV_bdd : ∀ z, ‖V z‖ ≤ Mv := fun z => by
    have hρ_i : IntegrableOn (fun τ : ℝ => m1 h hh (τ - z.2)) (Ioo 0 T) :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_sub_right z.2 |>.integrableOn
    calc ‖V z‖ ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) * vS d g F (z.1, τ)‖ := nI _
      _ ≤ ∫ τ in Ioo 0 T, m1 h hh (τ - z.2) * Mv :=
          iMnN (aeA _ fun _ => nN _) (hρ_i.mul_const Mv)
            (by filter_upwards [aeM mIoo] with τ hτ
                rw [nM, rNN (hρ_nn _)]
                exact mL (hMv _ hτ.1 hτ.2) (hρ_nn _))
      _ = (∫ τ in Ioo 0 T, m1 h hh (τ - z.2)) * Mv := iMC _ _
      _ ≤ 1 * Mv := mR (hρ_int_le1 z.2) hMv0
      _ = Mv := one_mul Mv
  have hGV_bdd : ∀ z, ‖GV z‖ ≤ Mgv := fun z => by
    have hρ_i : IntegrableOn (fun τ : ℝ => m1 h hh (τ - z.2)) (Ioo 0 T) :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_sub_right z.2 |>.integrableOn
    calc ‖GV z‖ ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) • dx (vS d g F) (z.1, τ)‖ := nI _
      _ ≤ ∫ τ in Ioo 0 T, m1 h hh (τ - z.2) * Mgv :=
          iMnN (aeA _ fun _ => nN _) (hρ_i.mul_const Mgv)
            (by filter_upwards [aeM mIoo] with τ hτ
                rw [nS, rNN (hρ_nn _)]
                exact mL (hMgv _ hτ.1 hτ.2) (hρ_nn _))
      _ = (∫ τ in Ioo 0 T, m1 h hh (τ - z.2)) * Mgv := iMC _ _
      _ ≤ 1 * Mgv := mR (hρ_int_le1 z.2) hMgv0
      _ = Mgv := one_mul Mgv
  have hV_cont : Continuous V := by
    refine continuous_of_dominated (bound := fun _ => Mρ * Mv) (fun z => ?_) (fun z => ?_)
      (iOC (C := Mρ * Mv) (hs := hfin_I.ne)) ?_
    · exact ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul ((hv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
    · filter_upwards [aeM mIoo] with τ hτ
      rw [smul_eq_mul, nM]; exact mLM (hMρ _) (hMv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0))
    · filter_upwards [aeM mIoo] with τ hτ
      exact (hρ_cd.continuous.comp (cC.sub cSnd)).mul
        (hv_cont.comp_continuous (cFst.prodMk cC) (fun _ => ⟨trivial, hτ⟩))
  have hGV_cont : Continuous GV := by
    refine continuous_of_dominated (bound := fun _ => Mρ * Mgv) (fun z => ?_) (fun z => ?_)
      (iOC (C := Mρ * Mgv) (hs := hfin_I.ne)) ?_
    · exact ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul ((hgv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
    · filter_upwards [aeM mIoo] with τ hτ
      rw [nS]; exact mLM (hMρ _) (hMgv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0))
    · filter_upwards [aeM mIoo] with τ hτ
      exact (hρ_cd.continuous.comp (cC.sub cSnd)).smul
        (hgv_cont.comp_continuous (cFst.prodMk cC) (fun _ => ⟨trivial, hτ⟩))
  have hdxV : ∀ z : ST d, dx V z = GV z := fun z => by
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioo 0 T)) (x₀ := z.1)
      (F := fun (x : Sp d) (τ : ℝ) => m1 h hh (τ - z.2) * vS d g F (x, τ))
      (F' := fun (x : Sp d) (τ : ℝ) => m1 h hh (τ - z.2) • toD ℝ (Sp d) (dx (vS d g F) (x, τ)))
      (bound := fun _ => Mρ * Mgv)
      Filter.univ_mem
      (Eventually.of_forall fun x => (hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul ((hv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
      ((iOC (C := Mρ * Mv) (hs := hfin_I.ne)).mono' ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul ((hv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
        (by filter_upwards [aeM mIoo] with τ hτ
            rw [nM]; exact mLM (hMρ _) (hMv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0))))
      ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul ((toD ℝ (Sp d)).continuous.comp_aestronglyMeasurable ((hgv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo)))
      (by filter_upwards [aeM mIoo] with τ hτ
          intro x _; rw [nS, LinearIsometryEquiv.norm_map]
          exact mLM (hMρ _) (hMgv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0)))
      (iOC (C := Mρ * Mgv) (hs := hfin_I.ne))
      (by filter_upwards [aeM mIoo] with τ hτ
          intro x _; have hg := vSol_hasGradientAt (z := (x, τ)) hd hT hg_cd hg_supp hF_cd hF_supp hF_time hτ.1 hτ.2; rw [← hg.gradient] at hg; rw [hasGradientAt_iff_hasFDerivAt] at hg
          exact hg.const_mul (m1 h hh (τ - z.2)))
    have hint_g : Integrable (fun τ : ℝ => m1 h hh (τ - z.2) • dx (vS d g F) (z.1, τ)) (volume.restrict (Ioo 0 T)) :=
      (iOC (C := Mρ * Mgv) (hs := hfin_I.ne)).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul ((hgv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
        (by filter_upwards [aeM mIoo] with τ hτ
            rw [nS]; exact mLM (hMρ _) (hMgv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0)))
    have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
    have hmap : ∫ τ in Ioo 0 T, m1 h hh (τ - z.2) • toD ℝ (Sp d) (dx (vS d g F) (z.1, τ)) =
        toD ℝ (Sp d) (∫ τ in Ioo 0 T, m1 h hh (τ - z.2) • dx (vS d g F) (z.1, τ)) := by
      change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun τ => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
    rw [hmap] at hfd
    have hgrad : HasGradientAt (fun x => V (x, z.2)) (GV z) z.1 := by rw [hasGradientAt_iff_hasFDerivAt]; simpa only [V, GV, mT, smul_eq_mul] using hfd
    exact hgrad.gradient
  have : (volume : Measure (ST d)).IsAddLeftInvariant := by rw [mVP]; exact vpL d
  have : (volume : Measure (ST d)).IsNegInvariant := by rw [mVP]; exact vpN d
  let rad : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let bump : ℕ → ContDiffBump (0 : ST d) := fun j =>
    ⟨rad j / 2, rad j, by positivity, by dsimp [rad]; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]⟩
  let Vseq : ℕ → ST d → ℝ := fun j =>
    convolution ((bump j).normed volume) V (ContinuousLinearMap.mul ℝ ℝ) volume
  have hVseq_def : ∀ j z, Vseq j z = ∫ y : ST d, (bump j).normed volume y * V (z - y) := fun j z => by simp [Vseq, convolution_def]
  have hdx_Vseq : ∀ j z, dx (Vseq j) z = ∫ y : ST d, (bump j).normed volume y • GV (z - y) := fun j z => by
    have hkj_cd : ContDiff ℝ ∞ ((bump j).normed volume) := (bump j).contDiff_normed (n := (⊤ : ℕ∞))
    have hkj_int : Integrable ((bump j).normed volume) volume :=
      hkj_cd.continuous.integrable_of_hasCompactSupport (bump j).hasCompactSupport_normed
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (x₀ := z.1)
      (F := fun (x : Sp d) (y : ST d) => (bump j).normed volume y * V (x - y.1, z.2 - y.2))
      (F' := fun (x : Sp d) (y : ST d) => (bump j).normed volume y • toD ℝ (Sp d) (GV (x - y.1, z.2 - y.2)))
      (bound := fun y => (bump j).normed volume y * Mgv)
      Filter.univ_mem
      (Eventually.of_forall fun x => (hkj_cd.continuous.mul (hV_cont.comp ((cC.sub cFst).prodMk (cC.sub cSnd)))).aestronglyMeasurable)
      ((hkj_int.mul_const Mv).mono' (hkj_cd.continuous.mul (hV_cont.comp ((cC.sub cFst).prodMk (cC.sub cSnd)))).aestronglyMeasurable
        (aeA _ fun y => by
          rw [nM, rNN ((bump j).nonneg_normed y)]
          exact mL (hV_bdd _) ((bump j).nonneg_normed y)))
      (hkj_cd.continuous.smul ((toD ℝ (Sp d)).continuous.comp (hGV_cont.comp ((cC.sub cFst).prodMk (cC.sub cSnd))))).aestronglyMeasurable
      (aeA _ fun y x _ => by
        rw [nS, rNN ((bump j).nonneg_normed y), LinearIsometryEquiv.norm_map]
        exact mL (hGV_bdd _) ((bump j).nonneg_normed y))
      (hkj_int.mul_const Mgv)
      (aeA _ fun y x _ => by
        have hV_diff : HasFDerivAt (fun x' : Sp d => V (x', z.2 - y.2))
            (toD ℝ (Sp d) (GV (x - y.1, z.2 - y.2))) (x - y.1) := by
          have hg : HasGradientAt (fun x' : Sp d => V (x', z.2 - y.2)) (GV (x - y.1, z.2 - y.2)) (x - y.1) := by
            rw [← hdxV (x - y.1, z.2 - y.2)]
            have hfd0 := hasFDerivAt_integral_of_dominated_of_fderiv_le
              (μ := volume.restrict (Ioo 0 T)) (x₀ := x - y.1)
              (F := fun (x' : Sp d) (τ : ℝ) => m1 h hh (τ - (z.2 - y.2)) * vS d g F (x', τ))
              (F' := fun (x' : Sp d) (τ : ℝ) => m1 h hh (τ - (z.2 - y.2)) • toD ℝ (Sp d) (dx (vS d g F) (x', τ)))
              (bound := fun _ => Mρ * Mgv)
              Filter.univ_mem
              (Eventually.of_forall fun x' => (hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul ((hv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
              ((iOC (C := Mρ * Mv) (hs := hfin_I.ne)).mono' ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul ((hv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo))
                (by filter_upwards [aeM mIoo] with τ hτ
                    rw [nM]; exact mLM (hMρ _) (hMv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0))))
              ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul ((toD ℝ (Sp d)).continuous.comp_aestronglyMeasurable ((hgv_cont.comp (cC.prodMk cId).continuousOn (fun τ hτ => ⟨trivial, hτ⟩)).aestronglyMeasurable mIoo)))
              (by filter_upwards [aeM mIoo] with τ hτ
                  intro x' _; rw [nS, LinearIsometryEquiv.norm_map]
                  exact mLM (hMρ _) (hMgv _ hτ.1 hτ.2) (nN _) (le_trans (nN _) (hMρ 0)))
              (iOC (C := Mρ * Mgv) (hs := hfin_I.ne))
              (by filter_upwards [aeM mIoo] with τ hτ
                  intro x' _; have hg := vSol_hasGradientAt (z := (x', τ)) hd hT hg_cd hg_supp hF_cd hF_supp hF_time hτ.1 hτ.2; rw [← hg.gradient] at hg; rw [hasGradientAt_iff_hasFDerivAt] at hg
                  exact hg.const_mul (m1 h hh (τ - (z.2 - y.2))))
            exact hfd0.differentiableAt.hasGradientAt
          exact (hasGradientAt_iff_hasFDerivAt.mp hg)
        have hcomp := hV_diff.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y.1); rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.const_mul ((bump j).normed volume y))
    have hint_g : Integrable (fun y : ST d => (bump j).normed volume y • GV (z.1 - y.1, z.2 - y.2)) volume :=
      (hkj_int.mul_const Mgv).mono'
        (hkj_cd.continuous.smul (hGV_cont.comp ((cC.sub cFst).prodMk (cC.sub cSnd)))).aestronglyMeasurable
        (aeA _ fun y => by
          rw [nS, rNN ((bump j).nonneg_normed y)]
          exact mL (hGV_bdd _) ((bump j).nonneg_normed y))
    have hcomm := (toD ℝ (Sp d)).toContinuousLinearMap.integral_comp_comm hint_g
    have hmap : ∫ y : ST d, (bump j).normed volume y • toD ℝ (Sp d) (GV (z.1 - y.1, z.2 - y.2)) =
        toD ℝ (Sp d) (∫ y : ST d, (bump j).normed volume y • GV (z.1 - y.1, z.2 - y.2)) := by
      change _ = (toD ℝ (Sp d)).toContinuousLinearMap _; rw [← hcomm]; refine iCA (aeA _ fun y => ?_); dsimp only; rw [ContinuousLinearMap.map_smul]; rfl
    rw [hmap] at hfd
    have heq_f : (fun x : Sp d => Vseq j (x, z.2)) =
        fun x => ∫ y : ST d, (bump j).normed volume y * V (x - y.1, z.2 - y.2) := by
      funext x; rw [hVseq_def]; rfl
    have hgrad : HasGradientAt (fun x => Vseq j (x, z.2))
        (∫ y : ST d, (bump j).normed volume y • GV (z - y)) z.1 := by
      rw [heq_f, hasGradientAt_iff_hasFDerivAt]; exact hfd
    exact hgrad.gradient
  have htend_conv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (H : ST d → E) (MH : ℝ), Continuous H → (∀ z, ‖H z‖ ≤ MH) →
      ∀ z : ST d, Tendsto (fun j => ∫ y : ST d, (bump j).normed volume y • H (z - y))
        atTop (nhds (H z)) := by
    intro E _ _ _ H MH hH_c hH_b z; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hH_c.continuousAt (x := z)) (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun j hj => ?_⟩
    have hrad_lt : rad j < δ := by
      have hj1 : (1 : ℝ) / δ < (j : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hj)
      dsimp only [rad]; rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ_pos).mp hj1; linarith
    have hkj_cd : ContDiff ℝ ∞ ((bump j).normed volume) := (bump j).contDiff_normed (n := (⊤ : ℕ∞))
    have hkj_int : Integrable ((bump j).normed volume) volume :=
      hkj_cd.continuous.integrable_of_hasCompactSupport (bump j).hasCompactSupport_normed
    have hint1 : Integrable (fun y : ST d => (bump j).normed volume y • H (z - y)) volume :=
      (hkj_int.mul_const MH).mono'
        (hkj_cd.continuous.smul (hH_c.comp (cC.sub cId))).aestronglyMeasurable
        (aeA _ fun y => by
          rw [nS, rNN ((bump j).nonneg_normed y)]
          exact mL (hH_b _) ((bump j).nonneg_normed y))
    have hint2 : Integrable (fun y : ST d => (bump j).normed volume y • H z) volume :=
      hkj_int.smul_const (H z)
    rw [dist_eq_norm]
    have hdiff : (∫ y : ST d, (bump j).normed volume y • H (z - y)) - H z =
        ∫ y : ST d, (bump j).normed volume y • (H (z - y) - H z) := by
      have hHz : H z = ∫ y : ST d, (bump j).normed volume y • H z := by rw [integral_smul_const, (bump j).integral_normed, one_smul]
      conv_lhs => rw [hHz]
      rw [← iS hint1 hint2]; refine iCA (aeA _ fun y => (smul_sub _ _ _).symm)
    rw [hdiff]
    calc ‖∫ y : ST d, (bump j).normed volume y • (H (z - y) - H z)‖
        ≤ ∫ y : ST d, ‖(bump j).normed volume y • (H (z - y) - H z)‖ := nI _
      _ ≤ ∫ y : ST d, (bump j).normed volume y * (ε / 2) :=
          iMnN (aeA _ fun _ => nN _) (hkj_int.mul_const _)
            (aeA _ fun y => by
              dsimp only
              by_cases hy : (bump j).normed volume y = 0
              · simp [hy]
              · have hyb : y ∈ Metric.ball (0 : ST d) (rad j) := by
                  have hs := (bump j).support_normed_eq (μ := volume); rw [← hs]; exact hy
                have hyn : ‖y‖ < δ := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hyb) hrad_lt
                have hdist : dist (z - y) z < δ := by simpa [dist_eq_norm] using hyn
                have hle := (hδ hdist).le; rw [dist_eq_norm] at hle; rw [nS, rNN ((bump j).nonneg_normed y)]
                exact mL hle ((bump j).nonneg_normed y))
      _ = ε / 2 := by rw [iMC, (bump j).integral_normed, one_mul]
      _ < ε := by linarith
  refine ⟨Mv, Mgv, Vseq, hV_nn, hV_bdd, hGV_bdd, hV_cont, hGV_cont, hdxV, fun j => ?_, ?_, ?_⟩
  · have hkj_cd : ContDiff ℝ ∞ ((bump j).normed volume) := (bump j).contDiff_normed (n := (⊤ : ℕ∞))
    have hkj_int : Integrable ((bump j).normed volume) volume :=
      hkj_cd.continuous.integrable_of_hasCompactSupport (bump j).hasCompactSupport_normed
    refine ⟨(bump j).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hkj_cd hV_cont.locallyIntegrable,
      by
        have heq : dx (Vseq j) = fun z => ∫ y : ST d, (bump j).normed volume y • GV (z - y) := funext (hdx_Vseq j); rw [heq]
        refine continuous_of_dominated (bound := fun y => (bump j).normed volume y * Mgv)
          (fun z => (hkj_cd.continuous.smul (hGV_cont.comp (cC.sub cId))).aestronglyMeasurable)
          (fun z => aeA _ fun y => by
            rw [nS, rNN ((bump j).nonneg_normed y)]
            exact mL (hGV_bdd _) ((bump j).nonneg_normed y))
          (hkj_int.mul_const Mgv)
          (aeA _ fun y => (cC : Continuous (fun _ : ST d => (bump j).normed volume y)).smul (hGV_cont.comp (cId.sub cC))),
      fun z => by rw [hVseq_def]; exact integral_nonneg fun y => mNN ((bump j).nonneg_normed y) (hV_nn _),
      fun z => by
        rw [hVseq_def]
        calc ‖∫ y : ST d, (bump j).normed volume y * V (z - y)‖
            ≤ ∫ y : ST d, ‖(bump j).normed volume y * V (z - y)‖ := nI _
          _ ≤ ∫ y : ST d, (bump j).normed volume y * Mv :=
              iMnN (aeA _ fun _ => nN _) (hkj_int.mul_const Mv)
                (aeA _ fun y => by
                  dsimp only; rw [nM, rNN ((bump j).nonneg_normed y)]
                  exact mL (hV_bdd _) ((bump j).nonneg_normed y))
          _ = Mv := by rw [iMC, (bump j).integral_normed, one_mul],
      fun z => by
        rw [hdx_Vseq]
        calc ‖∫ y : ST d, (bump j).normed volume y • GV (z - y)‖
            ≤ ∫ y : ST d, ‖(bump j).normed volume y • GV (z - y)‖ := nI _
          _ ≤ ∫ y : ST d, (bump j).normed volume y * Mgv :=
              iMnN (aeA _ fun _ => nN _) (hkj_int.mul_const Mgv)
                (aeA _ fun y => by
                  dsimp only; rw [nS, rNN ((bump j).nonneg_normed y)]
                  exact mL (hGV_bdd _) ((bump j).nonneg_normed y))
          _ = Mgv := by rw [iMC, (bump j).integral_normed, one_mul]⟩
  · intro z; simpa only [hVseq_def, smul_eq_mul] using htend_conv V Mv hV_cont hV_bdd z
  · intro z; simpa only [hdx_Vseq] using htend_conv GV Mgv hGV_cont hGV_bdd z
lemma timeCutoff_props {T h : ℝ} (hT : 0 < T) (hh : 0 < h) (hhT : 6 * h < T) :
    ∃ (θ η : ℝ → ℝ),
      ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ η ∧
      (∀ t, θ t ≠ 0 → -2 < t ∧ t < T - 2 * h) ∧
      (∀ t ∈ Icc 0 (T - h), 0 ≤ θ t ∧ θ t ≤ T ∧ HasDerivAt θ (- η t) t) ∧
      θ (T - h) = 0 ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t ∈ Icc 0 (T - 3 * h), η t = 1) := by
  let η : ℝ → ℝ := fun t => Real.smoothTransition ((T - 2 * h - t) / h); let I : ℝ → ℝ := fun t => ∫ s in t..(T - 2 * h), η s; let θ : ℝ → ℝ := fun t => I t * Real.smoothTransition (t + 2)
  have hη_cd : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (((contDiff_const.sub contDiff_id).div_const h))
  have hη_nn : ∀ t, 0 ≤ η t := fun t => Real.smoothTransition.nonneg _; have hη_le1 : ∀ t, η t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hη_zero : ∀ t, T - 2 * h ≤ t → η t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  have hη_one : ∀ t, t ≤ T - 3 * h → η t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hh]; linarith)
  have hI_deriv : ∀ t, HasDerivAt I (- η t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left (hη_cd.continuous.intervalIntegrable _ _)
      (hη_cd.continuous.stronglyMeasurableAtFilter _ _) hη_cd.continuous.continuousAt
  have hI_cd : ContDiff ℝ ∞ I := by
    rw [contDiff_infty]; intro k
    cases k with
    | zero => rw [Nat.cast_zero, contDiff_zero]; exact dC (fun t => (hI_deriv t).differentiableAt)
    | succ k =>
      rw [show (↑(k + 1) : WithTop ℕ∞) = (↑k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hI_deriv t).differentiableAt, fun h => by simp at h, ?_⟩
      have hd : deriv I = fun t => - η t := funext fun t => (hI_deriv t).deriv; rw [hd]; exact (hη_cd.neg).of_le (WithTop.coe_le_coe.mpr le_top)
  have hθ_cd : ContDiff ℝ ∞ θ :=
    hI_cd.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.add contDiff_const))
  have hI_zero : ∀ t, T - 2 * h ≤ t → I t = 0 := fun t ht => by
    dsimp only [I]; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    have h0 : ∫ s in Ioc (T - 2 * h) t, η s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => hη_zero s hs.1.le
    rw [h0, neg_zero]
  have hθ_eq_I : ∀ t, -1 ≤ t → θ t = I t := fun t ht => by
    dsimp only [θ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  refine ⟨θ, η, hθ_cd, hη_cd, ?_, ?_, ?_, fun t => ⟨hη_nn t, hη_le1 t⟩, fun t ht => hη_one t ht.2⟩
  · intro t ht
    constructor
    · by_contra hle; push Not at hle
      exact ht (by dsimp only [θ]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero])
    · by_contra hle; push Not at hle
      exact ht (by dsimp only [θ]; rw [hI_zero t hle, zero_mul])
  · intro t ht
    have hI_nn : 0 ≤ I t := by
      by_cases hle : t ≤ T - 2 * h
      · exact intervalIntegral.integral_nonneg hle fun s _ => hη_nn s
      · push Not at hle; rw [hI_zero t hle.le]
    have hI_leT : I t ≤ T := by
      by_cases hle : t ≤ T - 2 * h
      · calc I t ≤ ∫ _ in t..(T - 2 * h), (1 : ℝ) :=
              intervalIntegral.integral_mono_on hle (hη_cd.continuous.intervalIntegrable _ _)
                intervalIntegrable_const fun s _ => hη_le1 s
          _ = T - 2 * h - t := by simp
          _ ≤ T := by linarith [ht.1]
      · push Not at hle; rw [hI_zero t hle.le]; exact hT.le
    have hder : HasDerivAt θ (- η t) t := by
      refine (hI_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith [ht.1] : -1 < t)] with s hs
      exact hθ_eq_I s hs.le
    rw [hθ_eq_I t (by linarith [ht.1])]
    exact ⟨hI_nn, hI_leT, hder⟩
  · rw [hθ_eq_I (T - h) (by linarith), hI_zero (T - h) (by linarith)]
lemma mollT_L1_L2_bounds {d : ℕ} {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T h : ℝ} (hT : 0 < T) (hh : 0 < h) (hhT : 6 * h < T) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (w : ST d → E), MemLp w 2 (volume.restrict (cylinder Ω T : Set (ST d))) →
        MemLp (mT T h hh w) 2 (volume.restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h))) ∧
        (∫⁻ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h), ‖mT T h hh w z‖ₑ) ≤
          ofReal C1 * eLpNorm w 2 (volume.restrict (cylinder Ω T : Set (ST d))) ∧
        (∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h), ‖mT T h hh w z‖ ^ 2) ≤
          C2 * ∫ z in (cylinder Ω T : Set (ST d)), ‖w z‖ ^ 2 := by
  obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p hh; obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; have hMρ0 : 0 ≤ Mρ := le_trans (nN _) (hMρ 0); let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let Qh : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  have hmQ : (volume : Measure (ST d)).restrict Qset =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
  have hmQh : (volume : Measure (ST d)).restrict Qh =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) = _; rw [mVP, ← mPR]
  have hfin_I : volume (Ioo 0 (T - h)) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hfin_IT : volume (Ioo 0 T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hqmp_proj : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
      (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))).prod (volume.restrict (Ioo 0 T)))
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    have hmeas_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) :=
      (mFst.comp mFst).prodMk mSnd
    refine ⟨hmeas_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hmeas_p hs, Measure.prod_apply (hmeas_p hs)]; rw [Measure.prod_apply hs] at h0
    have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) =
        Prod.mk p.1 ⁻¹' s := fun _ => rfl
    simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
  obtain ⟨C_hold, hC_hold⟩ := ennLp_le_ennLp_of_le (μ := volume.restrict Qset)
    (by rw [mRA]; exact hQ_fin) le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨T * Mρ * (C_hold : ℝ), (T * Mρ) ^ 2, by positivity, by positivity, fun {E} _ _ _ w hw => ?_⟩
  have hw_sq : Integrable (fun z => ‖w z‖ ^ 2) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rw [← hmQ]; exact hw.norm.integrable_sq
  have : IsFiniteMeasure (volume.restrict Qset) := ⟨by rw [mRA]; exact hQ_fin⟩
  have hw_int : Integrable w ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    rw [← hmQ]; exact hw.integrable (by norm_num)
  have hmeas_moll : AEStronglyMeasurable (mT T h hh w)
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
    have h1 := (hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul
      (hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)
    exact h1.integral_prod_right'
  have hcs_ae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Sp d))),
      (∫ τ in Ioo 0 T, ‖w (x, τ)‖) ^ 2 ≤ T * ∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2 := by
    filter_upwards [hw_int.prod_right_ae, hw_sq.prod_right_ae] with x hx1 hx2
    set c : ℝ := T⁻¹ * ∫ τ in Ioo 0 T, ‖w (x, τ)‖
    have hnn : 0 ≤ ∫ τ in Ioo 0 T, (‖w (x, τ)‖ - c) ^ 2 := iSN mIoo fun _ _ => sNN _
    have hexp : ∫ τ in Ioo 0 T, (‖w (x, τ)‖ - c) ^ 2 =
        (∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - 2 * c * (∫ τ in Ioo 0 T, ‖w (x, τ)‖) + c ^ 2 * T := by
      have hi1 : IntegrableOn (fun τ => ‖w (x, τ)‖ ^ 2) (Ioo 0 T) := hx2; have hi2 : IntegrableOn (fun τ => 2 * c * ‖w (x, τ)‖) (Ioo 0 T) := hx1.norm.const_mul (2 * c); have hi3 : IntegrableOn (fun _ : ℝ => c ^ 2) (Ioo 0 T) := iOC (hs := hfin_IT.ne); have hi12 : IntegrableOn (fun τ => ‖w (x, τ)‖ ^ 2 - 2 * c * ‖w (x, τ)‖) (Ioo 0 T) := hi1.sub hi2
      have hcongr : (fun τ => (‖w (x, τ)‖ - c) ^ 2) = fun τ => (‖w (x, τ)‖ ^ 2 - 2 * c * ‖w (x, τ)‖) + c ^ 2 := by funext τ; ring
      rw [hcongr, iA hi12 hi3, iS hi1 hi2, iCM, iSCt, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, tRoR hT.le]; ring
    have hcalc : (∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - T⁻¹ * (∫ τ in Ioo 0 T, ‖w (x, τ)‖) ^ 2 ≥ 0 := by
      have : (∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - 2 * c * (∫ τ in Ioo 0 T, ‖w (x, τ)‖) + c ^ 2 * T =
          (∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - T⁻¹ * (∫ τ in Ioo 0 T, ‖w (x, τ)‖) ^ 2 := by
        dsimp only [c]; field_simp [hT.ne']; ring
      linarith
    have := mNN hT.le hcalc
    have hmul : T * ((∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - T⁻¹ * (∫ τ in Ioo 0 T, ‖w (x, τ)‖) ^ 2) =
        T * (∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) - (∫ τ in Ioo 0 T, ‖w (x, τ)‖) ^ 2 := by
      field_simp [hT.ne']
    linarith
  have hpt_bound : ∀ᵐ z ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))),
      ‖mT T h hh w z‖ ≤ Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ∧
      ‖mT T h hh w z‖ ^ 2 ≤ Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2 := by
    filter_upwards [qFst.ae (hw_int.prod_right_ae.and hcs_ae)] with z ⟨hz1, hzcs⟩
    have h1 : ‖mT T h hh w z‖ ≤ Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ := by
      calc ‖mT T h hh w z‖ ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) • w (z.1, τ)‖ := nI _
        _ ≤ ∫ τ in Ioo 0 T, Mρ * ‖w (z.1, τ)‖ :=
            iMnN (aeA _ fun _ => nN _) (hz1.norm.const_mul Mρ)
              (aeA _ fun τ => by dsimp only; rw [nS]; exact mR (hMρ _) (nN _))
        _ = Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ := iCM _ _
    have h2 : ‖mT T h hh w z‖ ^ 2 ≤ Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2 := by
      calc ‖mT T h hh w z‖ ^ 2 ≤ (Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖) ^ 2 := by
            nlinarith [nN (mT T h hh w z)]
        _ = Mρ ^ 2 * (∫ τ in Ioo 0 T, ‖w (z.1, τ)‖) ^ 2 := by ring
        _ ≤ Mρ ^ 2 * (T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2) := mL hzcs (sNN Mρ)
        _ = Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2 := by ring
    exact ⟨h1, h2⟩
  have hdom_sq : Integrable (fun z : ST d => (Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2) * (1 : ℝ))
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
    (hw_sq.integral_prod_left.const_mul (Mρ ^ 2 * T)).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
  have hmoll_sq_int : Integrable (fun z => ‖mT T h hh w z‖ ^ 2)
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
    hdom_sq.mono' (hmeas_moll.norm.pow 2) (by
      filter_upwards [hpt_bound] with z hz
      rw [mul_one, rNN (sNN _)]; exact hz.2)
  have hmoll_mem : MemLp (mT T h hh w) 2 (volume.restrict Qh) := by
    rw [hmQh]; refine (memLp_two_iff_integrable_sq_norm hmeas_moll).mpr hmoll_sq_int
  have hL2_est : (∫ z in Qh, ‖mT T h hh w z‖ ^ 2) ≤ (T * Mρ) ^ 2 * ∫ z in Qset, ‖w z‖ ^ 2 := by
    rw [hmQh, hmQ]
    calc ∫ z, ‖mT T h hh w z‖ ^ 2 ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))))
        ≤ ∫ z, (Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖ ^ 2) * (1 : ℝ)
            ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
          iMnA hmoll_sq_int hdom_sq (by filter_upwards [hpt_bound] with z hz; rw [mul_one]; exact hz.2)
      _ = (Mρ ^ 2 * T * ∫ x in (Ω : Set (Sp d)), ∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) * (T - h) := by
          rw [iPM (f := fun x => Mρ ^ 2 * T * ∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) (g := fun _ : ℝ => (1 : ℝ)), iCM, iSCt, smul_eq_mul, mul_one, Measure.real,
            Real.volume_Ioo, sub_zero, tRoR (by linarith)]
      _ ≤ (Mρ ^ 2 * T * ∫ x in (Ω : Set (Sp d)), ∫ τ in Ioo 0 T, ‖w (x, τ)‖ ^ 2) * T :=
          mL (by linarith)
            (mNN (by positivity) (iSN Ω.isOpen.measurableSet fun _ _ =>
              iSN mIoo fun _ _ => sNN _))
      _ = (T * Mρ) ^ 2 * ∫ z, ‖w z‖ ^ 2 ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rw [← iP _ hw_sq]; ring
  have hL1_est : (∫⁻ z in Qh, ‖mT T h hh w z‖ₑ) ≤ ofReal (T * Mρ * (C_hold : ℝ)) * eLpNorm w 2 (volume.restrict Qset) := by
    have hdom1 : Integrable (fun z : ST d => (Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖) * (1 : ℝ))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
      (hw_int.norm.integral_prod_left.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_I.ne))
    have hmoll_int1 : Integrable (fun z => ‖mT T h hh w z‖) (volume.restrict Qh) := by
      rw [hmQh]
      exact hdom1.mono' hmeas_moll.norm (by
        filter_upwards [hpt_bound] with z hz; rw [mul_one, rNN (nN _)]; exact hz.1)
    have hreal_L1 : ∫ z in Qh, ‖mT T h hh w z‖ ≤ T * Mρ * ∫ z in Qset, ‖w z‖ := by
      rw [hmQh, hmQ]
      calc ∫ z, ‖mT T h hh w z‖ ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))))
          ≤ ∫ z, (Mρ * ∫ τ in Ioo 0 T, ‖w (z.1, τ)‖) * (1 : ℝ)
              ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) :=
            iMnA (by rwa [← hmQh]) hdom1 (by filter_upwards [hpt_bound] with z hz; rw [mul_one]; exact hz.1)
        _ = (Mρ * ∫ x in (Ω : Set (Sp d)), ∫ τ in Ioo 0 T, ‖w (x, τ)‖) * (T - h) := by
            rw [iPM (f := fun x => Mρ * ∫ τ in Ioo 0 T, ‖w (x, τ)‖) (g := fun _ : ℝ => (1 : ℝ)), iCM, iSCt, smul_eq_mul, mul_one, Measure.real,
              Real.volume_Ioo, sub_zero, tRoR (by linarith)]
        _ ≤ (Mρ * ∫ x in (Ω : Set (Sp d)), ∫ τ in Ioo 0 T, ‖w (x, τ)‖) * T :=
            mL (by linarith)
              (mNN hMρ0 (iSN Ω.isOpen.measurableSet fun _ _ => iSN mIoo fun _ _ => nN _))
        _ = T * Mρ * ∫ z, ‖w z‖ ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rw [← iP _ hw_int.norm]; ring
    have heq_l1 : (∫⁻ z in Qh, ‖mT T h hh w z‖ₑ) = ofReal (∫ z in Qh, ‖mT T h hh w z‖) := by
      rw [oRI hmoll_int1 (aeA _ fun _ => nN _)]; exact lC fun z => (oRN (mT T h hh w z)).symm
    have heq_w1 : ofReal (∫ z in Qset, ‖w z‖) = eLpNorm w 1 (volume.restrict Qset) := by
      rw [eLpNorm_one_eq_lintegral_enorm, oRI (by rw [hmQ]; exact hw_int.norm)
        (aeA _ fun _ => nN _)]
      exact lC fun z => oRN (w z)
    have hhold : eLpNorm w 1 (volume.restrict Qset) ≤ (C_hold : ℝ≥0∞) * eLpNorm w 2 (volume.restrict Qset) := by
      have hm_en := hw.aestronglyMeasurable.enorm; have h1 := hC_hold (hm_en.mk (fun z => ‖w z‖ₑ)) hm_en.measurable_mk; rw [← ennLp_congr_ae hm_en.ae_eq_mk, ← ennLp_congr_ae hm_en.ae_eq_mk] at h1
      have hnorm_eq : ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm w p (volume.restrict Qset) = ennLp (fun z => ‖w z‖ₑ) p (volume.restrict Qset) := by
        intro p hp; rw [← eLpNorm_norm (f := w), eLpNorm_eq_ennLp (fun z => ‖w z‖) hp]; congr 1; funext z; rw [Real.enorm_eq_ofReal (nN _), oRN]
      rwa [← hnorm_eq 1 le_rfl, ← hnorm_eq 2 (by norm_num)] at h1
    rw [heq_l1]
    calc ofReal (∫ z in Qh, ‖mT T h hh w z‖)
        ≤ ofReal (T * Mρ * ∫ z in Qset, ‖w z‖) := oRL hreal_L1
      _ = ofReal (T * Mρ) * ofReal (∫ z in Qset, ‖w z‖) := oRM (by positivity)
      _ = ofReal (T * Mρ) * eLpNorm w 1 (volume.restrict Qset) := by rw [heq_w1]
      _ ≤ ofReal (T * Mρ) * ((C_hold : ℝ≥0∞) * eLpNorm w 2 (volume.restrict Qset)) := mul_le_mul' le_rfl hhold
      _ = ofReal (T * Mρ * (C_hold : ℝ)) * eLpNorm w 2 (volume.restrict Qset) := by
          rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal (p := C_hold), ← oRM (by positivity)]
  exact ⟨hmoll_mem, hL1_est, hL2_est⟩
lemma smoothSigma_props {ε : ℝ} (hε : 0 < ε) :
    let σ : ℝ → ℝ := fun r => Real.smoothTransition (r / ε); let ψ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, σ r
    ContDiff ℝ ∞ σ ∧ Continuous (deriv σ) ∧
    (∀ r, 0 ≤ σ r ∧ σ r ≤ 1) ∧ (∀ r, r ≤ 0 → σ r = 0) ∧
    (∀ r, 0 ≤ deriv σ r) ∧ (∃ Mσ : ℝ, 0 ≤ Mσ ∧ ∀ r, ‖deriv σ r‖ ≤ Mσ) ∧
    (∀ s, HasDerivAt ψ (σ s) s) ∧ ψ 0 = 0 ∧ (∀ s, 0 ≤ ψ s) ∧ (∀ s, max s 0 - ε ≤ ψ s) := by
  intro σ ψ; have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)); have hσ_cd : ContDiff ℝ ∞ σ := hst_cd.comp (contDiff_id.div_const ε); have hdσ_cd : ContDiff ℝ ∞ (deriv σ) := cdDi hσ_cd; have hσ_mono : Monotone σ := fun a b hab => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)
  have hdst_supp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_; rw [Function.mem_support] at hx
    constructor
    · by_contra hlt; push Not at hlt
      have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      exact hx (by rw [hev.deriv_eq, deriv_const])
    · by_contra hgt; push Not at hgt
      have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      exact hx (by rw [hev.deriv_eq, deriv_const])
  obtain ⟨M0, hM0⟩ := hdst_supp.exists_bound_of_continuous (cdDi hst_cd).continuous; have hM0_nn : 0 ≤ M0 := le_trans (nN _) (hM0 0)
  have hdσ_bdd : ∀ r, ‖deriv σ r‖ ≤ M0 / ε := fun r => by
    have h1 : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) r := (hasDerivAt_id r).div_const ε
    have h2 := ((hst_cd.differentiable (by simp)).differentiableAt (x := r / ε)).hasDerivAt.comp r h1
    have hd : deriv σ r = deriv Real.smoothTransition (r / ε) * (1 / ε) := h2.deriv
    rw [hd, nM, rNN (by positivity : (0 : ℝ) ≤ 1 / ε)]
    calc ‖deriv Real.smoothTransition (r / ε)‖ * (1 / ε) ≤ M0 * (1 / ε) := mR (hM0 _) (by positivity)
      _ = M0 / ε := by ring
  have hψ_deriv : ∀ s, HasDerivAt ψ (σ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hσ_cd.continuous.intervalIntegrable _ _)
      (hσ_cd.continuous.stronglyMeasurableAtFilter _ _) hσ_cd.continuous.continuousAt
  have hψ_nn : ∀ s, 0 ≤ ψ s := fun s => by
    by_cases hs : 0 ≤ s
    · exact intervalIntegral.integral_nonneg hs fun r _ => Real.smoothTransition.nonneg _
    · push Not at hs
      dsimp only [ψ]; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le]
      have h0 : ∫ r in Ioc s 0, σ r = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr.2 hε.le)
      rw [h0, neg_zero]
  have hψ_lower : ∀ s, max s 0 - ε ≤ ψ s := fun s => by
    by_cases hs : s ≤ ε
    · have : max s 0 - ε ≤ 0 := by
        rcases le_total s 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      exact this.trans (hψ_nn s)
    · push Not at hs
      have hsplit : ψ s = (∫ r in (0 : ℝ)..ε, σ r) + ∫ r in ε..s, σ r :=
        (intervalIntegral.integral_add_adjacent_intervals (hσ_cd.continuous.intervalIntegrable _ _) (hσ_cd.continuous.intervalIntegrable _ _)).symm
      have h1 : 0 ≤ ∫ r in (0 : ℝ)..ε, σ r := intervalIntegral.integral_nonneg hε.le fun _ _ => Real.smoothTransition.nonneg _
      have h2 : s - ε ≤ ∫ r in ε..s, σ r := by
        have hEq : ∫ r in ε..s, σ r = ∫ _ in ε..s, (1 : ℝ) :=
          intervalIntegral.integral_congr fun r hr => by
            rw [Set.uIcc_of_le hs.le] at hr
            exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith [hr.1])
        rw [hEq]; simp
      rw [max_eq_left (by linarith : 0 ≤ s), hsplit]; linarith
  refine ⟨hσ_cd, hdσ_cd.continuous, fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun r hr => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hε.le),
    fun r => hσ_mono.deriv_nonneg, ⟨M0 / ε, by positivity, hdσ_bdd⟩,
    hψ_deriv, by simp [ψ], hψ_nn, hψ_lower⟩
lemma mollified_trunc_identity {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T h : ℝ} (hT : 0 < T) (hh : 0 < h) (hhT : 6 * h < T)
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} {G : ST d → Sp d}
    (hu₀ : MemLp u₀ 2 (volume.restrict (Ω : Set (Sp d))))
    (hf : IntegrableOn f (cylinder Ω T : Set (ST d)))
    (hu_mem : MemLp u 2 (volume.restrict (cylinder Ω T : Set (ST d))))
    (hG_mem : MemLp G 2 (volume.restrict (cylinder Ω T : Set (ST d))))
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : 𝓓(cylinder Ω T, ℝ), eLpNorm (fun z => u z - φ z) 2 (volume.restrict (cylinder Ω T : Set (ST d))) + eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict (cylinder Ω T : Set (ST d))) < ε)
    (hweak : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ), (∫ z in (cylinder Ω T : Set (ST d)), inner ℝ (G z) (dx φ z) - u z * dt φ z) = (∫ z in (cylinder Ω T : Set (ST d)), f z * φ z) + ∫ x in (Ω : Set (Sp d)), u₀ x * φ (x, 0))
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T)
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_supp_t : ∀ t, θ t ≠ 0 → -2 < t ∧ t < T - 2 * h)
    (hθ_bnd : ∀ t ∈ Icc 0 (T - h), 0 ≤ θ t ∧ θ t ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    let Qh : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h); let W := mT T h hh (fun z => u z - vS d g F z); let DW := mT T h hh (fun z => G z - dx (vS d g F) z); let σ : ℝ → ℝ := fun r => Real.smoothTransition (r / ε)
    (∫ z in Qh, (θ z.2 * deriv σ (W z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (W z)))) =
    ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
      (θ z.2 * σ (W z)) := by
  intro Qh W DW σ; let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let v := vS d g F; let U := mT T h hh u; let Gh := mT T h hh G; let V := mT T h hh v; let GV := mT T h hh (dx v)
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Qset) := ⟨by rw [mRA]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Sp d))) := ⟨by rw [mRA]; exact hΩ_fin⟩
  have hmQ : (volume : Measure (ST d)).restrict Qset =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
  have hmQh : (volume : Measure (ST d)).restrict Qh =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) = _; rw [mVP, ← mPR]
  have hfin_Ih : volume (Ioo 0 (T - h)) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hQh_fin : volume Qh < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) < ⊤; rw [mP]; exact eMT hΩ_fin hfin_Ih
  have : IsFiniteMeasure (volume.restrict Qh) := ⟨by rw [mRA]; exact hQh_fin⟩
  obtain ⟨Mv, Mgv, Vseq, hV_nn, hV_bdd, hGV_bdd, hV_cont, hGV_cont, _, hVseq_p, hVseq_t, hGVseq_t⟩ :=
    mollT_vSol_smooth_approx hd hT hh hg_cd hg_supp hg_nn hF_cd hF_supp hF_nn hF_time
  obtain ⟨C1, C2, hC1_nn, hC2_nn, hmoll_bd⟩ := mollT_L1_L2_bounds hΩ_bdd hT hh hhT; obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p hh; have hdρ_cd : ContDiff ℝ ∞ (deriv (m1 h hh)) := cdDi hρ_cd
  have hdρ_supp : HasCompactSupport (deriv (m1 h hh)) :=
    hρ_supp.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mdρ, hMdρ⟩ := hdρ_supp.exists_bound_of_continuous hdρ_cd.continuous; have hMρ0 : 0 ≤ Mρ := le_trans (nN _) (hMρ 0)
  obtain ⟨⟨Mv0, hMv0⟩, ⟨Mgv0, hMgv0⟩, hv_cont, hgv_cont⟩ :=
    vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
  have hv_mem : MemLp v 2 (volume.restrict Qset) :=
    MemLp.of_bound ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet)
      (max Mv0 0) (by filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz using
        (hMv0 z hz.2.1 hz.2.2).trans (le_max_left _ _))
  have hgv_mem : MemLp (dx v) 2 (volume.restrict Qset) :=
    MemLp.of_bound ((hgv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet)
      (max Mgv0 0) (by filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz using
        (hMgv0 z hz.2.1 hz.2.2).trans (le_max_left _ _))
  have hDW_mem : MemLp DW 2 (volume.restrict Qh) := (hmoll_bd _ (hG_mem.sub hgv_mem)).1; have hU_mem : MemLp U 2 (volume.restrict Qh) := (hmoll_bd _ hu_mem).1; have hGh_mem : MemLp Gh 2 (volume.restrict Qh) := (hmoll_bd _ hG_mem).1
  have hdu_int : IntegrableOn (fun z => u z - v z) Qset := (hu_mem.sub hv_mem).integrable (by norm_num)
  have hu₀_int : IntegrableOn u₀ (Ω : Set (Sp d)) := hu₀.integrable (by norm_num)
  have hg_int : IntegrableOn g (Ω : Set (Sp d)) := (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp).integrableOn; have hF_int : IntegrableOn F Qset := (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp).integrableOn; have hdf_int : IntegrableOn (fun z => f z - F z) Qset := hf.sub hF_int; have hdu₀_int : IntegrableOn (fun x => u₀ x - g x) (Ω : Set (Sp d)) := hu₀_int.sub hg_int
  have hW_eq : ∀ᵐ z ∂(volume.restrict Qh), W z = U z - V z := by
    rw [hmQh]
    have hu_p : Integrable u ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      rw [← hmQ]; exact hu_mem.integrable (by norm_num)
    have hv_p : Integrable v ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      rw [← hmQ]; exact hv_mem.integrable (by norm_num)
    filter_upwards [qFst.ae (hu_p.prod_right_ae.and hv_p.prod_right_ae)] with z ⟨hu1, hv1⟩
    have hi1 : IntegrableOn (fun τ => m1 h hh (τ - z.2) * u (z.1, τ)) (Ioo 0 T) :=
      (hu1.norm.const_mul Mρ).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hu1.aestronglyMeasurable)
        (aeA _ fun τ => by rw [nM]; exact mR (hMρ _) (nN _))
    have hi2 : IntegrableOn (fun τ => m1 h hh (τ - z.2) * v (z.1, τ)) (Ioo 0 T) :=
      (hv1.norm.const_mul Mρ).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hv1.aestronglyMeasurable)
        (aeA _ fun τ => by rw [nM]; exact mR (hMρ _) (nN _))
    simp only [W, U, V, mT, smul_eq_mul, mul_sub]; exact iS hi1 hi2
  have hDW_eq : ∀ᵐ z ∂(volume.restrict Qh), DW z = Gh z - GV z := by
    rw [hmQh]
    have hG_p : Integrable G ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      rw [← hmQ]; exact hG_mem.integrable (by norm_num)
    have hgv_p : Integrable (dx v) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      rw [← hmQ]; exact hgv_mem.integrable (by norm_num)
    filter_upwards [qFst.ae (hG_p.prod_right_ae.and hgv_p.prod_right_ae)] with z ⟨hG1, hgv1⟩
    have hi1 : IntegrableOn (fun τ => m1 h hh (τ - z.2) • G (z.1, τ)) (Ioo 0 T) :=
      (hG1.norm.const_mul Mρ).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul hG1.aestronglyMeasurable)
        (aeA _ fun τ => by rw [nS]; exact mR (hMρ _) (nN _))
    have hi2 : IntegrableOn (fun τ => m1 h hh (τ - z.2) • dx v (z.1, τ)) (Ioo 0 T) :=
      (hgv1.norm.const_mul Mρ).mono'
        ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul hgv1.aestronglyMeasurable)
        (aeA _ fun τ => by rw [nS]; exact mR (hMρ _) (nN _))
    simp only [DW, Gh, GV, mT, smul_sub]; exact iS hi1 hi2
  have hqmp_proj : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
      (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))).prod (volume.restrict (Ioo 0 T)))
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    have hmeas_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) :=
      (mFst.comp mFst).prodMk mSnd
    refine ⟨hmeas_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hmeas_p hs, Measure.prod_apply (hmeas_p hs)]; rw [Measure.prod_apply hs] at h0
    have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) =
        Prod.mk p.1 ⁻¹' s := fun _ => rfl
    simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
  have hdtW_int : IntegrableOn (dt W) Qh := by
    have hdu_p : Integrable (fun z => u z - v z) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
    change Integrable (dt W) ((volume : Measure (ST d)).restrict Qh); rw [hmQh]
    have hraw_int : Integrable (fun z : ST d => - ∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ)))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
      have hm1 := ((hdρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.mul (hdu_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)).integral_prod_right'.neg; have hdom := (hdu_p.norm.integral_prod_left.const_mul Mdρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne)); refine hdom.mono' hm1 ?_
      filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
      rw [mul_one, norm_neg]
      calc ‖∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ))‖
          ≤ ∫ τ in Ioo 0 T, ‖deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ))‖ := nI _
        _ ≤ ∫ τ in Ioo 0 T, Mdρ * ‖u (z.1, τ) - v (z.1, τ)‖ :=
            iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mdρ)
              (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMdρ _) (nN _))
        _ = Mdρ * ∫ τ in Ioo 0 T, ‖u (z.1, τ) - v (z.1, τ)‖ := iCM _ _
    refine hraw_int.congr ?_
    filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
    exact ((mollT_hasDerivAt_time (w := fun z => u z - v z) hh hz z.2).deriv).symm
  have hmf_int : IntegrableOn (mT T h hh (fun z => f z - F z)) Qh := by
    have hdf_p : Integrable (fun z => f z - F z) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hm1 := ((hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul (hdf_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)).integral_prod_right'; have hdom := (hdf_p.norm.integral_prod_left.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne)); refine hdom.mono' hm1 ?_
    filter_upwards [qFst.ae hdf_p.prod_right_ae] with z hz
    rw [mul_one]
    calc ‖mT T h hh (fun z => f z - F z) z‖
        ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) * (f (z.1, τ) - F (z.1, τ))‖ := nI _
      _ ≤ ∫ τ in Ioo 0 T, Mρ * ‖f (z.1, τ) - F (z.1, τ)‖ :=
          iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mρ)
            (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMρ _) (nN _))
      _ = Mρ * ∫ τ in Ioo 0 T, ‖f (z.1, τ) - F (z.1, τ)‖ := iCM _ _
  have hmu0_int : IntegrableOn (fun z : ST d => m1 h hh (-z.2) * (u₀ z.1 - g z.1)) Qh := by
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hdom := (hdu₀_int.norm.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne))
    refine hdom.mono'
      (((hρ_cd.continuous.comp continuous_neg).measurable.comp mSnd).aestronglyMeasurable.mul
        hdu₀_int.aestronglyMeasurable.comp_fst) (aeA _ fun z => by
      rw [mul_one, nM]; exact mR (hMρ _) (nN _))
  have hex_φ : ∀ m : ℕ, ∃ φ : 𝓓(cylinder Ω T, ℝ),
      eLpNorm (fun z => u z - φ z) 2 (volume.restrict Qset) +
      eLpNorm (fun z => G z - dx φ z) 2 (volume.restrict Qset) < ofReal ((1 / 2 : ℝ) ^ m) := fun m =>
    happrox _ (ENNReal.ofReal_pos.mpr (by positivity))
  choose φseq hφseq using hex_φ
  let Φseq : ℕ → ST d → ℝ := fun m => mT T h hh (φseq m : ST d → ℝ); let GΦseq : ℕ → ST d → Sp d := fun m => mT T h hh (dx (φseq m))
  have hΦ_ae : ∀ᵐ z ∂(volume.restrict Qh), Tendsto (fun m => Φseq m z) atTop (nhds (U z)) := by
    have htsum_fin : ∫⁻ z in Qh, ∑' m : ℕ, ‖U z - Φseq m z‖ₑ < ⊤ := by
      have hmeas_m : ∀ m : ℕ, AEMeasurable (fun z => ‖U z - Φseq m z‖ₑ) (volume.restrict Qh) := fun m =>
        (hU_mem.aestronglyMeasurable.sub (mTp hh (φseq m)).1.continuous.aestronglyMeasurable).enorm
      rw [lintegral_tsum hmeas_m]
      have hterm : ∀ m : ℕ, ∫⁻ z in Qh, ‖U z - Φseq m z‖ₑ ≤ ofReal (C1 * (1 / 2 : ℝ) ^ m) := fun m => by
        obtain ⟨Mφ, hMφ⟩ := (φseq m).hasCompactSupport.exists_bound_of_continuous (φseq m).contDiff.continuous
        have hφ_mem : MemLp (φseq m : ST d → ℝ) 2 (volume.restrict Qset) :=
          MemLp.of_bound (φseq m).contDiff.continuous.aestronglyMeasurable.restrict Mφ (aeA _ hMφ)
        have hdiff_ae : ∀ᵐ z ∂(volume.restrict Qh), U z - Φseq m z = mT T h hh (fun z => u z - φseq m z) z := by
          rw [hmQh]
          have hu_p : Integrable u ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
            rw [← hmQ]; exact hu_mem.integrable (by norm_num)
          filter_upwards [qFst.ae hu_p.prod_right_ae] with z hz
          have hi1 : IntegrableOn (fun τ => m1 h hh (τ - z.2) * u (z.1, τ)) (Ioo 0 T) :=
            (hz.norm.const_mul Mρ).mono'
              ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hz.aestronglyMeasurable)
              (aeA _ fun τ => by rw [nM]; exact mR (hMρ _) (nN _))
          have hi2 : IntegrableOn (fun τ => m1 h hh (τ - z.2) * φseq m (z.1, τ)) (Ioo 0 T) :=
            ((hρ_cd.continuous.comp (cId.sub cC)).mul ((φseq m).contDiff.continuous.comp (cC.prodMk cId))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          simp only [U, Φseq, mT, smul_eq_mul, mul_sub]; exact (iS hi1 hi2).symm
        calc ∫⁻ z in Qh, ‖U z - Φseq m z‖ₑ
            = ∫⁻ z in Qh, ‖mT T h hh (fun z => u z - φseq m z) z‖ₑ :=
              lCA (by filter_upwards [hdiff_ae] with z hz; rw [hz])
          _ ≤ ofReal C1 * eLpNorm (fun z => u z - φseq m z) 2 (volume.restrict Qset) :=
              (hmoll_bd _ (hu_mem.sub hφ_mem)).2.1
          _ ≤ ofReal C1 * ofReal ((1 / 2 : ℝ) ^ m) :=
              mul_le_mul' le_rfl (le_trans le_self_add (hφseq m).le)
          _ = ofReal (C1 * (1 / 2 : ℝ) ^ m) := (oRM hC1_nn).symm
      calc ∑' m : ℕ, ∫⁻ z in Qh, ‖U z - Φseq m z‖ₑ
          ≤ ∑' m : ℕ, ofReal (C1 * (1 / 2 : ℝ) ^ m) := ENNReal.tsum_le_tsum hterm
        _ = ofReal (∑' m : ℕ, C1 * (1 / 2 : ℝ) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_geometric_two.mul_left C1)).symm
        _ < ⊤ := oRT
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m => (hU_mem.aestronglyMeasurable.sub (mTp hh (φseq m)).1.continuous.aestronglyMeasurable).enorm) htsum_fin.ne] with z hz
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne; rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))); refine ⟨N, fun m hm => ?_⟩; rw [dist_comm, dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp (by rw [oRN]; exact hN m hm)
  have hGΦ_L2 : Tendsto (fun m : ℕ => ∫ z in Qh, ‖Gh z - GΦseq m z‖ ^ 2) atTop (nhds 0) := by
    have hupper : Tendsto (fun m : ℕ => C2 * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => ((1 / 4 : ℝ) ^ m)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using ((tendsto_const_nhds (x := C2)).mul h1).congr fun m => by congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine squeeze_zero (fun m => iSN (Ω.isOpen.measurableSet.prod mIoo) fun _ _ => sNN _)
      (fun m => ?_) hupper
    have hdφ_mem : MemLp (dx (φseq m)) 2 (volume.restrict Qset) := by
      obtain ⟨⟨hcd, hsupp, _⟩, _, _, _, _⟩ := tfdp (φseq m); obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hcd.continuous; exact MemLp.of_bound hcd.continuous.aestronglyMeasurable.restrict M (aeA _ hM)
    have hdiff_ae : ∀ᵐ z ∂(volume.restrict Qh), Gh z - GΦseq m z = mT T h hh (fun z => G z - dx (φseq m) z) z := by
      rw [hmQh]
      have hG_p : Integrable G ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        rw [← hmQ]; exact hG_mem.integrable (by norm_num)
      filter_upwards [qFst.ae hG_p.prod_right_ae] with z hz
      obtain ⟨⟨hcd, _, _⟩, _, _, _, _⟩ := tfdp (φseq m)
      have hi1 : IntegrableOn (fun τ => m1 h hh (τ - z.2) • G (z.1, τ)) (Ioo 0 T) :=
        (hz.norm.const_mul Mρ).mono'
          ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.smul hz.aestronglyMeasurable)
          (aeA _ fun τ => by rw [nS]; exact mR (hMρ _) (nN _))
      have hi2 : IntegrableOn (fun τ => m1 h hh (τ - z.2) • dx (φseq m) (z.1, τ)) (Ioo 0 T) :=
        ((hρ_cd.continuous.comp (cId.sub cC)).smul (hcd.continuous.comp (cC.prodMk cId))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      simp only [Gh, GΦseq, mT, smul_sub]; exact (iS hi1 hi2).symm
    have hL2_sq : ∫ z in Qset, ‖G z - dx (φseq m) z‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
      have hsub_mem : MemLp (fun z => G z - dx (φseq m) z) 2 (volume.restrict Qset) := hG_mem.sub hdφ_mem
      have hlt : eLpNorm (fun z => G z - dx (φseq m) z) 2 (volume.restrict Qset) ≤ ofReal ((1 / 2 : ℝ) ^ m) :=
        le_trans le_add_self (hφseq m).le
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)] at hlt
      simp only [ENNReal.toReal_ofNat, one_div] at hlt
      have hsq : ∫⁻ z in Qset, ‖G z - dx (φseq m) z‖ₑ ^ (2 : ℝ) ≤ ofReal (((1 / 2 : ℝ) ^ m) ^ 2) := by
        have h1 := eRL hlt (by norm_num : (0 : ℝ) ≤ 2)
        rw [← eRM2, inv_mul_cancel₀ (by norm_num), eR1, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (by positivity)] at h1
        simpa only [one_div] using h1
      have hlin_eq : ofReal (∫ z in Qset, ‖G z - dx (φseq m) z‖ ^ 2) =
          ∫⁻ z in Qset, ‖G z - dx (φseq m) z‖ₑ ^ (2 : ℝ) := by
        rw [oRI hsub_mem.norm.integrable_sq (aeA _ fun _ => sNN _)]; refine lC fun z => ?_; rw [ENNReal.ofReal_pow (nN _), oRN, ENNReal.rpow_two]
      rw [← hlin_eq] at hsq
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq
    calc ∫ z in Qh, ‖Gh z - GΦseq m z‖ ^ 2
        = ∫ z in Qh, ‖mT T h hh (fun z => G z - dx (φseq m) z) z‖ ^ 2 :=
          iCA (by filter_upwards [hdiff_ae] with z hz; rw [hz])
      _ ≤ C2 * ∫ z in Qset, ‖G z - dx (φseq m) z‖ ^ 2 := (hmoll_bd _ (hG_mem.sub hdφ_mem)).2.2
      _ ≤ C2 * ((1 / 2 : ℝ) ^ m) ^ 2 := mL hL2_sq hC2_nn
  obtain ⟨hσ_cd, hdσ_cont, hσ_bnd, hσ_zero, _, ⟨Mσ, hMσ0, hMσ⟩, _, _, _, _⟩ := smoothSigma_props hε
  have hstep_m : ∀ m : ℕ,
      (∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - V z)) • (GΦseq m z - GV z)) + dt W z * (θ z.2 * σ (Φseq m z - V z)))) =
      ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
        (θ z.2 * σ (Φseq m z - V z)) := by
    intro m; obtain ⟨hΦ_cd, hΦ_supp_x, hΦ_dx⟩ := mTp hh (φseq m); obtain ⟨⟨hdφ_cd, hdφ_supp, _⟩, _, _, _, _⟩ := tfdp (φseq m); obtain ⟨Mdφ, hMdφ⟩ := hdφ_supp.exists_bound_of_continuous hdφ_cd.continuous
    have hGΦ_mem : MemLp (GΦseq m) 2 (volume.restrict Qh) :=
      (hmoll_bd _ (MemLp.of_bound hdφ_cd.continuous.aestronglyMeasurable.restrict Mdφ (aeA _ hMdφ))).1
    have hGΦ_bdd : ∀ z : ST d, ‖GΦseq m z‖ ≤ T * Mρ * Mdφ := fun z => by
      calc ‖GΦseq m z‖ ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) • dx (φseq m) (z.1, τ)‖ := nI _
        _ ≤ ∫ _ in Ioo 0 T, Mρ * Mdφ :=
            iMnN (aeA _ fun _ => nN _)
              (iOC (hs := (by rw [Real.volume_Ioo]; exact oRT : volume (Ioo 0 T) < ⊤).ne))
              (aeA _ fun τ => by dsimp only; rw [nS]; exact mLM (hMρ _) (hMdφ _) (nN _) hMρ0)
        _ = T * Mρ * Mdφ := by rw [iSCt, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, tRoR hT.le]; ring
    have heq_j : ∀ j : ℕ,
        (∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z)) + dt W z * (θ z.2 * σ (Φseq m z - Vseq j z)))) =
        ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
          (θ z.2 * σ (Φseq m z - Vseq j z)) := fun j => by
      let χfun : ST d → ℝ := fun z => θ z.2 * σ (Φseq m z - Vseq j z); have hχ_cd : ContDiff ℝ ∞ χfun := (hθ_cd.comp contDiff_snd).mul (hσ_cd.comp (hΦ_cd.sub (hVseq_p j).1)); let Kx : Set (Sp d) := Prod.fst '' tsupport (φseq m : ST d → ℝ); have hKx_comp : IsCompact Kx := (φseq m).hasCompactSupport.image cFst
      have hχ_supp_sub : Function.support χfun ⊆ Kx ×ˢ Icc (-2) (T - 2 * h) := by
        intro z hz; rw [Function.mem_support] at hz; have ht := hθ_supp_t z.2 (left_ne_zero_of_mul hz)
        have hpos : 0 < Φseq m z - Vseq j z := by by_contra hle; push Not at hle; exact right_ne_zero_of_mul hz (hσ_zero _ hle)
        exact ⟨hΦ_supp_x z (by linarith [(hVseq_p j).2.2.1 z]), ht.1.le, ht.2.le⟩
      have hχ_csupp : HasCompactSupport χfun :=
        HasCompactSupport.of_support_subset_isCompact (hKx_comp.prod isCompact_Icc) hχ_supp_sub
      have hχ_tsub : tsupport χfun ⊆ (beforeFinalTime Ω (T - h) : Set (ST d)) := by
        refine ((closure_mono hχ_supp_sub).trans (hKx_comp.prod isCompact_Icc).isClosed.closure_eq.le).trans ?_; rintro ⟨x, t⟩ ⟨⟨z', hz', rfl⟩, ht⟩
        exact ⟨((φseq m).tsupport_subset hz').1, by change t < T - h; linarith [ht.2]⟩
      let χ : 𝓓(beforeFinalTime Ω (T - h), ℝ) := ⟨χfun, hχ_cd, hχ_csupp, hχ_tsub⟩
      have hχ_dx : ∀ z : ST d, dx χ z = (θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z) := fun z => by
        have h1 : HasGradientAt (fun x => Φseq m (x, z.2)) (GΦseq m z) z.1 := by
          dsimp only [Φseq, GΦseq]; rw [← hΦ_dx z]
          exact (DifferentiableAt.comp (f := fun x : Sp d => (x, z.2)) (g := mT T h hh (φseq m)) z.1
            ((hΦ_cd.differentiable (by simp)).differentiableAt (x := z))
            (differentiableAt_id.prodMk (differentiableAt_const z.2))).hasGradientAt
        have h2 : HasGradientAt (fun x => Vseq j (x, z.2)) (dx (Vseq j) z) z.1 :=
          ((((hVseq_p j).1.differentiable (by simp)).differentiableAt (x := z)).comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const z.2))).hasGradientAt
        have hsub : HasFDerivAt (fun x => Φseq m (x, z.2) - Vseq j (x, z.2))
            (toD ℝ (Sp d) (GΦseq m z - dx (Vseq j) z)) z.1 := by
          rw [map_sub]; exact (hasGradientAt_iff_hasFDerivAt.mp h1).sub (hasGradientAt_iff_hasFDerivAt.mp h2)
        have hcomp := (((hσ_cd.differentiable (by simp)).differentiableAt (x := Φseq m z - Vseq j z)).hasDerivAt).comp_hasFDerivAt z.1 hsub
        have hgrad : HasGradientAt (fun x => χ (x, z.2))
            ((θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z)) z.1 := by
          rw [hasGradientAt_iff_hasFDerivAt, map_smul, mul_smul]; exact hcomp.const_mul (θ z.2)
        exact hgrad.gradient
      have hwk := mollified_weak_diff_eq hd hΩ_bdd hT hh hhT hu₀ hf ⟨hu_mem, hG_mem⟩ hweak hg_cd hg_supp hF_cd hF_supp hF_time χ; simp_rw [hχ_dx] at hwk; exact hwk
    have hL_tend : Tendsto (fun j : ℕ => ∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z)) + dt W z * (θ z.2 * σ (Φseq m z - Vseq j z)))) atTop
        (nhds (∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - V z)) • (GΦseq m z - GV z)) +
          dt W z * (θ z.2 * σ (Φseq m z - V z))))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z => T * Mσ * (T * Mρ * Mdφ + Mgv) * ‖DW z‖ + T * ‖dt W z‖)
        (fun j => (hDW_mem.aestronglyMeasurable.inner (((hθ_cd.continuous.comp cSnd).mul (hdσ_cont.comp (hΦ_cd.continuous.sub (hVseq_p j).1.continuous))).aestronglyMeasurable.smul (hGΦ_mem.aestronglyMeasurable.sub (hVseq_p j).2.1.aestronglyMeasurable))).add (hdtW_int.aestronglyMeasurable.mul ((hθ_cd.continuous.comp cSnd).mul (hσ_cd.continuous.comp (hΦ_cd.continuous.sub (hVseq_p j).1.continuous))).aestronglyMeasurable))
        (((hDW_mem.integrable (by norm_num)).norm.const_mul _).add (hdtW_int.norm.const_mul T))
        (fun j => by
          filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
          have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩
          have h1 : ‖inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z))‖ ≤
              T * Mσ * (T * Mρ * Mdφ + Mgv) * ‖DW z‖ := by
            have ha := abs_real_inner_le_norm (DW z) ((θ z.2 * deriv σ (Φseq m z - Vseq j z)) • (GΦseq m z - dx (Vseq j) z)); rw [← rNA, nS, nM, rNN hθb.1] at ha
            have hb1 : θ z.2 * ‖deriv σ (Φseq m z - Vseq j z)‖ ≤ T * Mσ :=
              mLM hθb.2 (hMσ _) (nN _) hT.le
            have hb2 : ‖GΦseq m z - dx (Vseq j) z‖ ≤ T * Mρ * Mdφ + Mgv :=
              (norm_sub_le _ _).trans (add_le_add (hGΦ_bdd z) ((hVseq_p j).2.2.2.2 z))
            calc ‖inner ℝ (DW z) _‖ ≤ ‖DW z‖ * (θ z.2 * ‖deriv σ (Φseq m z - Vseq j z)‖ * ‖GΦseq m z - dx (Vseq j) z‖) := ha
              _ ≤ ‖DW z‖ * (T * Mσ * (T * Mρ * Mdφ + Mgv)) :=
                  mL (mLM hb1 hb2 (nN _) (mNN hT.le hMσ0)) (nN _)
              _ = T * Mσ * (T * Mρ * Mdφ + Mgv) * ‖DW z‖ := by ring
          have h2 : ‖dt W z * (θ z.2 * σ (Φseq m z - Vseq j z))‖ ≤ T * ‖dt W z‖ := by
            rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
            have : θ z.2 * σ (Φseq m z - Vseq j z) ≤ T := by
              calc θ z.2 * σ (Φseq m z - Vseq j z) ≤ T * 1 := mLM hθb.2 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
                _ = T := mul_one T
            calc ‖dt W z‖ * (θ z.2 * σ (Φseq m z - Vseq j z)) ≤ ‖dt W z‖ * T := mL this (nN _)
              _ = T * ‖dt W z‖ := mul_comm _ _
          exact (norm_add_le _ _).trans (add_le_add h1 h2))
        (aeA _ fun z => by
          have ht1 := (tendsto_const_nhds (x := Φseq m z)).sub (hVseq_t z); have ht2 := (tendsto_const_nhds (x := GΦseq m z)).sub (hGVseq_t z)
          exact ((tendsto_const_nhds (x := DW z)).inner (((tendsto_const_nhds (x := θ z.2)).mul ((hdσ_cont.continuousAt).tendsto.comp ht1)).smul ht2)).add
            ((tendsto_const_nhds (x := dt W z)).mul ((tendsto_const_nhds (x := θ z.2)).mul ((hσ_cd.continuous.continuousAt).tendsto.comp ht1))))
    have hR_tend : Tendsto (fun j : ℕ => ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (Φseq m z - Vseq j z))) atTop
        (nhds (∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
          (θ z.2 * σ (Φseq m z - V z)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z => T * ‖mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)‖)
        (fun j => (hmf_int.aestronglyMeasurable.add hmu0_int.aestronglyMeasurable).mul ((hθ_cd.continuous.comp cSnd).mul (hσ_cd.continuous.comp (hΦ_cd.continuous.sub (hVseq_p j).1.continuous))).aestronglyMeasurable)
        ((hmf_int.add hmu0_int).norm.const_mul T)
        (fun j => by
          filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
          have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
          have : θ z.2 * σ (Φseq m z - Vseq j z) ≤ T := by
            calc θ z.2 * σ (Φseq m z - Vseq j z) ≤ T * 1 := mLM hθb.2 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
              _ = T := mul_one T
          calc _ ≤ ‖_‖ * T := mL this (nN _)
            _ = T * ‖_‖ := mul_comm _ _)
        (aeA _ fun z => tendsto_const_nhds.mul (tendsto_const_nhds.mul ((hσ_cd.continuous.continuousAt).tendsto.comp (tendsto_const_nhds.sub (hVseq_t z)))))
    exact tendsto_nhds_unique (hL_tend.congr fun j => heq_j j) hR_tend
  have hR_m : Tendsto (fun m : ℕ => ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (Φseq m z - V z))) atTop
      (nhds (∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
        (θ z.2 * σ (W z)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => T * ‖mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)‖)
      (fun m => (hmf_int.aestronglyMeasurable.add hmu0_int.aestronglyMeasurable).mul ((hθ_cd.continuous.comp cSnd).mul (hσ_cd.continuous.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable)
      ((hmf_int.add hmu0_int).norm.const_mul T)
      (fun m => by
        filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
        have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
        have : θ z.2 * σ (Φseq m z - V z) ≤ T := by
          calc θ z.2 * σ (Φseq m z - V z) ≤ T * 1 := mLM hθb.2 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
            _ = T := mul_one T
        calc _ ≤ ‖_‖ * T := mL this (nN _)
          _ = T * ‖_‖ := mul_comm _ _)
      (by filter_upwards [hΦ_ae, hW_eq] with z hz hzw
          rw [hzw]
          exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ((hσ_cd.continuous.continuousAt).tendsto.comp (hz.sub tendsto_const_nhds))))
  have hL1_m : Tendsto (fun m : ℕ => ∫ z in Qh, (θ z.2 * deriv σ (Φseq m z - V z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (Φseq m z - V z)))) atTop
      (nhds (∫ z in Qh, (θ z.2 * deriv σ (W z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (W z))))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => T * Mσ * ‖DW z‖ ^ 2 + T * ‖dt W z‖)
      (fun m => (((hθ_cd.continuous.comp cSnd).mul (hdσ_cont.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable.mul (hDW_mem.aestronglyMeasurable.norm.pow 2)).add (hdtW_int.aestronglyMeasurable.mul ((hθ_cd.continuous.comp cSnd).mul (hσ_cd.continuous.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable))
      ((hDW_mem.norm.integrable_sq.const_mul (T * Mσ)).add (hdtW_int.norm.const_mul T))
      (fun m => by
        filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
        have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩
        have h1 : ‖θ z.2 * deriv σ (Φseq m z - V z) * ‖DW z‖ ^ 2‖ ≤ T * Mσ * ‖DW z‖ ^ 2 := by
          rw [nM, nM, rNN hθb.1, rNN (sNN _)]; exact mR (mLM hθb.2 (hMσ _) (nN _) hT.le) (sNN _)
        have h2 : ‖dt W z * (θ z.2 * σ (Φseq m z - V z))‖ ≤ T * ‖dt W z‖ := by
          rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
          have : θ z.2 * σ (Φseq m z - V z) ≤ T := by
            calc θ z.2 * σ (Φseq m z - V z) ≤ T * 1 := mLM hθb.2 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
              _ = T := mul_one T
          calc _ ≤ ‖dt W z‖ * T := mL this (nN _)
            _ = T * ‖dt W z‖ := mul_comm _ _
        exact (norm_add_le _ _).trans (add_le_add h1 h2))
      (by filter_upwards [hΦ_ae, hW_eq] with z hz hzw
          rw [hzw]
          exact ((tendsto_const_nhds.mul ((hdσ_cont.continuousAt).tendsto.comp (hz.sub tendsto_const_nhds))).mul tendsto_const_nhds).add
            (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((hσ_cd.continuous.continuousAt).tendsto.comp (hz.sub tendsto_const_nhds)))))
  have hL2_m : Tendsto (fun m : ℕ => ∫ z in Qh,
      θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ζ hζ
    set I_DW : ℝ := ∫ z in Qh, ‖DW z‖ ^ 2
    have hIDW_nn : 0 ≤ I_DW := iSN (Ω.isOpen.measurableSet.prod mIoo) fun _ _ => sNN _
    set α : ℝ := ζ / (2 * (T * Mσ + 1) * (I_DW + 1))
    have hα_pos : 0 < α := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hGΦ_L2 (2 * α * ζ / (T * Mσ + 1)) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    have hGm_lt : ∫ z in Qh, ‖Gh z - GΦseq m z‖ ^ 2 < 2 * α * ζ / (T * Mσ + 1) := by
      have := hN m hm; rwa [Real.dist_eq, sub_zero, aON (iSN (Ω.isOpen.measurableSet.prod mIoo) fun _ _ => sNN _)] at this
    have hGΦ_mem : MemLp (GΦseq m) 2 (volume.restrict Qh) := by
      obtain ⟨⟨hcd, hsupp, _⟩, _, _, _, _⟩ := tfdp (φseq m); obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hcd.continuous; exact (hmoll_bd _ (MemLp.of_bound hcd.continuous.aestronglyMeasurable.restrict M (aeA _ hM))).1
    have hdiff_sq : IntegrableOn (fun z => ‖Gh z - GΦseq m z‖ ^ 2) Qh := (hGh_mem.sub hGΦ_mem).norm.integrable_sq
    have hdom_m : IntegrableOn (fun z => (T * Mσ + 1) * (α * ‖DW z‖ ^ 2 + (4 * α)⁻¹ * ‖Gh z - GΦseq m z‖ ^ 2)) Qh :=
      ((hDW_mem.norm.integrable_sq.const_mul α).add (hdiff_sq.const_mul (4 * α)⁻¹)).const_mul _
    have hpt_m : ∀ᵐ z ∂(volume.restrict Qh),
        ‖θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z)‖ ≤
        (T * Mσ + 1) * (α * ‖DW z‖ ^ 2 + (4 * α)⁻¹ * ‖Gh z - GΦseq m z‖ ^ 2) := by
      filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
      have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1]; have ha := abs_real_inner_le_norm (DW z) (GΦseq m z - Gh z); rw [← rNA, norm_sub_rev] at ha
      have hcs : ‖DW z‖ * ‖Gh z - GΦseq m z‖ ≤ α * ‖DW z‖ ^ 2 + (4 * α)⁻¹ * ‖Gh z - GΦseq m z‖ ^ 2 := by
        have hsq : 0 ≤ (sqrt α * ‖DW z‖ - (2 * sqrt α)⁻¹ * ‖Gh z - GΦseq m z‖) ^ 2 := sNN _
        have h1 : (sqrt α * ‖DW z‖ - (2 * sqrt α)⁻¹ * ‖Gh z - GΦseq m z‖) ^ 2 =
            α * ‖DW z‖ ^ 2 - ‖DW z‖ * ‖Gh z - GΦseq m z‖ + (4 * α)⁻¹ * ‖Gh z - GΦseq m z‖ ^ 2 := by
          have hs := Real.sq_sqrt hα_pos.le; have hsn : sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'; field_simp [hsn, hα_pos.ne']; rw [hs]; ring
        linarith
      have hcoeff : θ z.2 * ‖deriv σ (Φseq m z - V z)‖ ≤ T * Mσ + 1 :=
        (mLM hθb.2 (hMσ _) (nN _) hT.le).trans (by linarith)
      exact mLM hcoeff (ha.trans hcs) (nN _) (by positivity)
    rw [Real.dist_eq, sub_zero, ← rNA]
    calc ‖∫ z in Qh, θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z)‖
        ≤ ∫ z in Qh, ‖θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z)‖ := nI _
      _ ≤ ∫ z in Qh, (T * Mσ + 1) * (α * ‖DW z‖ ^ 2 + (4 * α)⁻¹ * ‖Gh z - GΦseq m z‖ ^ 2) :=
          iMnA (hdom_m.mono' ((((hθ_cd.continuous.comp cSnd).mul (hdσ_cont.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable.mul (hDW_mem.aestronglyMeasurable.inner (hGΦ_mem.aestronglyMeasurable.sub hGh_mem.aestronglyMeasurable))).norm)
            (by filter_upwards [hpt_m] with z hz; rwa [norm_norm])) hdom_m hpt_m
      _ = (T * Mσ + 1) * (α * I_DW + (4 * α)⁻¹ * ∫ z in Qh, ‖Gh z - GΦseq m z‖ ^ 2) := by rw [iCM, iA (hDW_mem.norm.integrable_sq.const_mul α) (hdiff_sq.const_mul (4 * α)⁻¹), iCM, iCM]
      _ < (T * Mσ + 1) * (α * (I_DW + 1) + (4 * α)⁻¹ * (2 * α * ζ / (T * Mσ + 1))) :=
          mul_lt_mul_of_pos_left (add_lt_add (by nlinarith) (mul_lt_mul_of_pos_left hGm_lt (by positivity))) (by positivity)
      _ = ζ := by
          have h1 : (T * Mσ + 1) * (α * (I_DW + 1)) = ζ / 2 := by
            dsimp only [α]; field_simp [(by positivity : T * Mσ + 1 ≠ 0), (by positivity : I_DW + 1 ≠ 0)]
          have h2 : (T * Mσ + 1) * ((4 * α)⁻¹ * (2 * α * ζ / (T * Mσ + 1))) = ζ / 2 := by
            field_simp [(by positivity : T * Mσ + 1 ≠ 0), hα_pos.ne']; ring
          linarith
  have hL_split : ∀ m : ℕ,
      (∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - V z)) • (GΦseq m z - GV z)) + dt W z * (θ z.2 * σ (Φseq m z - V z)))) =
      (∫ z in Qh, (θ z.2 * deriv σ (Φseq m z - V z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (Φseq m z - V z)))) +
      ∫ z in Qh, θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z) := fun m => by
    have hGΦ_mem : MemLp (GΦseq m) 2 (volume.restrict Qh) := by
      obtain ⟨⟨hcd, hsupp, _⟩, _, _, _, _⟩ := tfdp (φseq m); obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hcd.continuous; exact (hmoll_bd _ (MemLp.of_bound hcd.continuous.aestronglyMeasurable.restrict M (aeA _ hM))).1
    have hiA : IntegrableOn (fun z => θ z.2 * deriv σ (Φseq m z - V z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (Φseq m z - V z))) Qh :=
      ((hDW_mem.norm.integrable_sq.const_mul (T * Mσ)).add (hdtW_int.norm.const_mul T)).mono'
        ((((hθ_cd.continuous.comp cSnd).mul (hdσ_cont.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable.mul (hDW_mem.aestronglyMeasurable.norm.pow 2)).add (hdtW_int.aestronglyMeasurable.mul ((hθ_cd.continuous.comp cSnd).mul (hσ_cd.continuous.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable))
        (by filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
            have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩
            have h1 : ‖θ z.2 * deriv σ (Φseq m z - V z) * ‖DW z‖ ^ 2‖ ≤ T * Mσ * ‖DW z‖ ^ 2 := by
              rw [nM, nM, rNN hθb.1, rNN (sNN _)]; exact mR (mLM hθb.2 (hMσ _) (nN _) hT.le) (sNN _)
            have h2 : ‖dt W z * (θ z.2 * σ (Φseq m z - V z))‖ ≤ T * ‖dt W z‖ := by
              rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
              have : θ z.2 * σ (Φseq m z - V z) ≤ T := by
                calc θ z.2 * σ (Φseq m z - V z) ≤ T * 1 := mLM hθb.2 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
                  _ = T := mul_one T
              calc _ ≤ ‖dt W z‖ * T := mL this (nN _)
                _ = T * ‖dt W z‖ := mul_comm _ _
            exact (norm_add_le _ _).trans (add_le_add h1 h2))
    have hiB : IntegrableOn (fun z => θ z.2 * deriv σ (Φseq m z - V z) * inner ℝ (DW z) (GΦseq m z - Gh z)) Qh := by
      have hdom := ((hDW_mem.norm.integrable_sq.add (hGh_mem.sub hGΦ_mem).norm.integrable_sq).const_mul (T * Mσ))
      refine hdom.mono'
        (((hθ_cd.continuous.comp cSnd).mul (hdσ_cont.comp ((mTp hh (φseq m)).1.continuous.sub hV_cont))).aestronglyMeasurable.mul (hDW_mem.aestronglyMeasurable.inner (hGΦ_mem.aestronglyMeasurable.sub hGh_mem.aestronglyMeasurable))) ?_
      filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
      have hθb := hθ_bnd z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1]; have ha := abs_real_inner_le_norm (DW z) (GΦseq m z - Gh z); rw [← rNA, norm_sub_rev] at ha
      have hcs : ‖DW z‖ * ‖Gh z - GΦseq m z‖ ≤ ‖DW z‖ ^ 2 + ‖Gh z - GΦseq m z‖ ^ 2 := by nlinarith [sNN (‖DW z‖ - ‖Gh z - GΦseq m z‖)]
      exact mLM (mLM hθb.2 (hMσ _) (nN _) hT.le) (ha.trans hcs) (nN _) (mNN hT.le hMσ0)
    rw [← iA hiA hiB]; refine iCA ?_
    filter_upwards [hDW_eq] with z hzdw
    have hvec : GΦseq m z - GV z = DW z + (GΦseq m z - Gh z) := by rw [hzdw]; abel
    rw [hvec, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hL_tot : Tendsto (fun m : ℕ => ∫ z in Qh, (inner ℝ (DW z) ((θ z.2 * deriv σ (Φseq m z - V z)) • (GΦseq m z - GV z)) + dt W z * (θ z.2 * σ (Φseq m z - V z)))) atTop
      (nhds (∫ z in Qh, (θ z.2 * deriv σ (W z) * ‖DW z‖ ^ 2 + dt W z * (θ z.2 * σ (W z))))) := by
    simpa only [add_zero] using (hL1_m.add hL2_m).congr fun m => (hL_split m).symm
  exact tendsto_nhds_unique (hL_tot.congr fun m => hstep_m m) hR_m
lemma mollified_positive_part_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T h : ℝ} (hT : 0 < T) (hh : 0 < h) (hhT : 6 * h < T)
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} (hsol : IsWeakSolution Ω T u f u₀)
    {g : Sp d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    {F : ST d → ℝ} (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_time : ∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T) :
    ∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * h),
      max (mT T h hh (fun z => u z - vS d g F z) z) 0 ≤
    T * ((∫ z in (cylinder Ω T : Set (ST d)), |(|f z|) - F z|) +
      ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) := by
  rcases hsol with ⟨hu₀, hf, _, G, ⟨hu_mem, hG_mem, happrox⟩, hweak⟩
  let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let Qh : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h); let Q3h : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * h); let v := vS d g F; let W := mT T h hh (fun z => u z - v z); let DW := mT T h hh (fun z => G z - dx v z)
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top
  have hfin_Ih : volume (Ioo 0 (T - h)) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
  have hQh_fin : volume Qh < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) < ⊤; rw [mP]; exact eMT hΩ_fin hfin_Ih
  have hQ3h_fin : volume Q3h < ⊤ :=
    lt_of_le_of_lt (measure_mono (prod_mono_right (Ioo_subset_Ioo_right (by linarith)))) hQh_fin
  have : IsFiniteMeasure (volume.restrict Qset) := ⟨by rw [mRA]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Sp d))) := ⟨by rw [mRA]; exact hΩ_fin⟩
  have : IsFiniteMeasure (volume.restrict Qh) := ⟨by rw [mRA]; exact hQh_fin⟩
  have hmQ : (volume : Measure (ST d)).restrict Qset =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
  have hmQh : (volume : Measure (ST d)).restrict Qh =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h))) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - h)) = _; rw [mVP, ← mPR]
  have hmQ3h : (volume : Measure (ST d)).restrict Q3h =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - 3 * h))) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * h)) = _; rw [mVP, ← mPR]
  obtain ⟨θ, η, hθ_cd, hη_cd, hθ_supp_t, hθ_Icc, hθ_end, hη_bnd, hη_one⟩ := timeCutoff_props hT hh hhT; obtain ⟨_, _, _, _, hmoll_bd⟩ := mollT_L1_L2_bounds hΩ_bdd hT hh hhT; obtain ⟨hρ_cd, hρ_supp, hρ_nn, hρ_int1, _⟩ := m1p hh; have hdρ_cd : ContDiff ℝ ∞ (deriv (m1 h hh)) := cdDi hρ_cd
  have hdρ_supp : HasCompactSupport (deriv (m1 h hh)) :=
    hρ_supp.of_isClosed_subset isClosed_closure tsupport_deriv_subset
  obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mdρ, hMdρ⟩ := hdρ_supp.exists_bound_of_continuous hdρ_cd.continuous
  obtain ⟨⟨Mv0, hMv0⟩, ⟨Mgv0, hMgv0⟩, hv_cont, hgv_cont⟩ :=
    vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
  have hv_mem : MemLp v 2 (volume.restrict Qset) :=
    MemLp.of_bound ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet)
      (max Mv0 0) (by filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz using
        (hMv0 z hz.2.1 hz.2.2).trans (le_max_left _ _))
  have hgv_mem : MemLp (dx v) 2 (volume.restrict Qset) :=
    MemLp.of_bound ((hgv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable (cylinder Ω T).isOpen.measurableSet)
      (max Mgv0 0) (by filter_upwards [aeM (cylinder Ω T).isOpen.measurableSet] with z hz using
        (hMgv0 z hz.2.1 hz.2.2).trans (le_max_left _ _))
  have hW_mem : MemLp W 2 (volume.restrict Qh) := (hmoll_bd _ (hu_mem.sub hv_mem)).1; have hDW_mem : MemLp DW 2 (volume.restrict Qh) := (hmoll_bd _ (hG_mem.sub hgv_mem)).1
  have hdu_p : Integrable (fun z => u z - v z) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    rw [← hmQ]; exact (hu_mem.sub hv_mem).integrable (by norm_num)
  have hu₀_int : IntegrableOn u₀ (Ω : Set (Sp d)) := hu₀.integrable (by norm_num)
  have hg_int : IntegrableOn g (Ω : Set (Sp d)) := (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp).integrableOn; have hF_int : IntegrableOn F Qset := (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp).integrableOn
  have hdf_p : Integrable (fun z => f z - F z) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rw [← hmQ]; exact hf.sub hF_int
  have hqmp_proj : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
      (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))).prod (volume.restrict (Ioo 0 T)))
      ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
    have hmeas_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) :=
      (mFst.comp mFst).prodMk mSnd
    refine ⟨hmeas_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hmeas_p hs, Measure.prod_apply (hmeas_p hs)]; rw [Measure.prod_apply hs] at h0
    have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) =
        Prod.mk p.1 ⁻¹' s := fun _ => rfl
    simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
  have hdtW_int : IntegrableOn (dt W) Qh := by
    change Integrable (dt W) ((volume : Measure (ST d)).restrict Qh); rw [hmQh]
    have hraw_int : Integrable (fun z : ST d => - ∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ)))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by
      have hm1 := ((hdρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.mul (hdu_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)).integral_prod_right'.neg; have hdom := (hdu_p.norm.integral_prod_left.const_mul Mdρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne)); refine hdom.mono' hm1 ?_
      filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
      rw [mul_one, norm_neg]
      calc ‖∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ))‖
          ≤ ∫ τ in Ioo 0 T, ‖deriv (m1 h hh) (τ - z.2) * (u (z.1, τ) - v (z.1, τ))‖ := nI _
        _ ≤ ∫ τ in Ioo 0 T, Mdρ * ‖u (z.1, τ) - v (z.1, τ)‖ :=
            iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mdρ)
              (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMdρ _) (nN _))
        _ = Mdρ * ∫ τ in Ioo 0 T, ‖u (z.1, τ) - v (z.1, τ)‖ := iCM _ _
    refine hraw_int.congr ?_
    filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
    exact ((mollT_hasDerivAt_time (w := fun z => u z - v z) hh hz z.2).deriv).symm
  have hmf_int : IntegrableOn (mT T h hh (fun z => f z - F z)) Qh := by
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hm1 := ((hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul (hdf_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)).integral_prod_right'; have hdom := (hdf_p.norm.integral_prod_left.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne)); refine hdom.mono' hm1 ?_
    filter_upwards [qFst.ae hdf_p.prod_right_ae] with z hz
    rw [mul_one]
    calc ‖mT T h hh (fun z => f z - F z) z‖
        ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) * (f (z.1, τ) - F (z.1, τ))‖ := nI _
      _ ≤ ∫ τ in Ioo 0 T, Mρ * ‖f (z.1, τ) - F (z.1, τ)‖ :=
          iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mρ)
            (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMρ _) (nN _))
      _ = Mρ * ∫ τ in Ioo 0 T, ‖f (z.1, τ) - F (z.1, τ)‖ := iCM _ _
  have hmu0_int : IntegrableOn (fun z : ST d => m1 h hh (-z.2) * (u₀ z.1 - g z.1)) Qh := by
    change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hdom := ((hu₀_int.sub hg_int).norm.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne))
    refine hdom.mono'
      (((hρ_cd.continuous.comp continuous_neg).measurable.comp mSnd).aestronglyMeasurable.mul
        (hu₀_int.sub hg_int).aestronglyMeasurable.comp_fst) (aeA _ fun z => by
      rw [mul_one, nM]; exact mR (hMρ _) (nN _))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / ((volume Q3h).toReal + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨hσ_cd, hdσ_cont, hσ_bnd, hσ_zero, hdσ_nn, ⟨Mσ, hMσ0, hMσ⟩, hψ_deriv, hψ0, hψ_nn, hψ_lower⟩ :=
    smoothSigma_props hε
  let σ : ℝ → ℝ := fun r => Real.smoothTransition (r / ε); let ψ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, σ r
  have hlimit_eq := mollified_trunc_identity hd hΩ_bdd hT hh hhT hu₀ hf hu_mem hG_mem happrox hweak
    hg_cd hg_supp hg_nn hF_cd hF_supp hF_nn hF_time hθ_cd hθ_supp_t (fun t ht => ⟨(hθ_Icc t ht).1, (hθ_Icc t ht).2.1⟩) hε
  have hgrad_int : IntegrableOn (fun z => θ z.2 * deriv σ (W z) * ‖DW z‖ ^ 2) Qh :=
    (hDW_mem.norm.integrable_sq.const_mul (T * Mσ)).mono'
      (((hθ_cd.continuous.comp cSnd).aestronglyMeasurable.mul (hdσ_cont.comp_aestronglyMeasurable hW_mem.aestronglyMeasurable)).mul (hDW_mem.aestronglyMeasurable.norm.pow 2))
      (by filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
          have hθb := hθ_Icc z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1, rNN (sNN _)]
          exact mR (mLM hθb.2.1 (hMσ _) (nN _) hT.le) (sNN _))
  have hdt_int : IntegrableOn (fun z => dt W z * (θ z.2 * σ (W z))) Qh :=
    (hdtW_int.norm.const_mul T).mono'
      (hdtW_int.aestronglyMeasurable.mul ((hθ_cd.continuous.comp cSnd).aestronglyMeasurable.mul (hσ_cd.continuous.comp_aestronglyMeasurable hW_mem.aestronglyMeasurable)))
      (by filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
          have hθb := hθ_Icc z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
          have : θ z.2 * σ (W z) ≤ T := by
            calc θ z.2 * σ (W z) ≤ T * 1 := mLM hθb.2.1 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
              _ = T := mul_one T
          calc _ ≤ ‖dt W z‖ * T := mL this (nN _)
            _ = T * ‖dt W z‖ := mul_comm _ _)
  have hgrad_nn : 0 ≤ ∫ z in Qh, θ z.2 * deriv σ (W z) * ‖DW z‖ ^ 2 :=
    iSN (Ω.isOpen.measurableSet.prod mIoo) fun z hz =>
      mNN (mNN (hθ_Icc z.2 ⟨hz.2.1.le, hz.2.2.le⟩).1 (hdσ_nn _)) (sNN _)
  dsimp only at hlimit_eq; rw [iA hgrad_int hdt_int] at hlimit_eq
  have hineq : (∫ z in Qh, dt W z * (θ z.2 * σ (W z))) ≤
      ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) *
        (θ z.2 * σ (W z)) := by linarith
  have hψ_bdd : ∀ s : ℝ, |ψ s| ≤ |s| := fun s => by
    rw [aON (hψ_nn s)]
    by_cases hs : 0 ≤ s
    · calc ψ s ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hs (hσ_cd.continuous.intervalIntegrable _ _)
              intervalIntegrable_const fun r _ => (hσ_bnd r).2
        _ = s := by simp
        _ ≤ |s| := le_abs_self s
    · push Not at hs
      have h0 : ψ s = 0 := by
        dsimp only [ψ]; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le]; have : ∫ r in Ioc s 0, σ r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr => hσ_zero r hr.2; rw [this, neg_zero]
      change ψ s ≤ |s|; rw [h0]; exact aN s
  have hηψ_int : IntegrableOn (fun z => η z.2 * ψ (W z)) Qh :=
    ((hW_mem.integrable (by norm_num)).norm).mono'
      ((hη_cd.continuous.comp cSnd).aestronglyMeasurable.mul ((dC (fun s => (hψ_deriv s).differentiableAt)).comp_aestronglyMeasurable hW_mem.aestronglyMeasurable))
      (aeA _ fun z => by
        rw [nM, rNN (hη_bnd z.2).1, rNA]
        calc η z.2 * |ψ (W z)| ≤ 1 * |W z| := mLM (hη_bnd z.2).2 (hψ_bdd _) (aN _) zero_le_one
          _ = ‖W z‖ := by rw [one_mul, rNA])
  have hlhs_ibp : (∫ z in Qh, dt W z * (θ z.2 * σ (W z))) = ∫ z in Qh, η z.2 * ψ (W z) := by
    have hdt_p : Integrable (fun z => dt W z * (θ z.2 * σ (W z)))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by rwa [← hmQh]
    have hηψ_p : Integrable (fun z => η z.2 * ψ (W z))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) := by rwa [← hmQh]
    rw [hmQh, iP _ hdt_p, iP _ hηψ_p]; refine iCA ?_
    filter_upwards [hdu_p.prod_right_ae] with x hx
    have hW_der : ∀ t : ℝ, HasDerivAt (fun s => W (x, s))
        (- ∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - t) * (u (x, τ) - v (x, τ))) t := fun t =>
      mollT_hasDerivAt_time (w := fun z => u z - v z) hh hx t
    have hW_cont : Continuous (fun t : ℝ => W (x, t)) := dC fun t => (hW_der t).differentiableAt
    have hdW_cont : Continuous (fun t : ℝ => dt W (x, t)) := by
      have heq : (fun t : ℝ => dt W (x, t)) = fun t => - ∫ τ in Ioo 0 T, deriv (m1 h hh) (τ - t) * (u (x, τ) - v (x, τ)) :=
        funext fun t => (hW_der t).deriv
      rw [heq]
      refine (continuous_of_dominated (bound := fun τ => Mdρ * ‖u (x, τ) - v (x, τ)‖) (fun t => (hdρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hx.aestronglyMeasurable)
        (fun t => aeA _ fun τ => by
          change ‖deriv (m1 h hh) (τ - t) * (u (x, τ) - v (x, τ))‖ ≤ _
          rw [nM]; exact mR (hMdρ _) (nN _))
        (hx.norm.const_mul Mdρ)
        (aeA _ fun τ => (hdρ_cd.continuous.comp (cC.sub cId)).mul cC)).neg
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := T - h) (u := θ) (v := fun t => ψ (W (x, t)))
      (u' := fun t => - η t) (v' := fun t => σ (W (x, t)) * dt W (x, t))
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact (hθ_Icc t ht).2.2)
      (fun t _ => by
        have hd1 : HasDerivAt (fun s => W (x, s)) (dt W (x, t)) t := by rw [show dt W (x, t) = _ from (hW_der t).deriv]; exact hW_der t
        exact (hψ_deriv (W (x, t))).comp t hd1)
      (hη_cd.continuous.neg.intervalIntegrable _ _)
      (((hσ_cd.continuous.comp hW_cont).mul hdW_cont).intervalIntegrable _ _)
    have hW0 : W (x, 0) = 0 := mollT_zero_of_nonpos hh _ le_rfl; have hψ0' : ψ 0 = 0 := hψ0; rw [hθ_end, zero_mul, hW0, hψ0', mul_zero, sub_zero, zero_sub] at hibp
    have heq1 : (∫ t in Ioo 0 (T - h), dt W (x, t) * (θ t * σ (W (x, t)))) =
        ∫ t in (0 : ℝ)..(T - h), θ t * (σ (W (x, t)) * dt W (x, t)) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine iCA (aeA _ fun t => by ring)
    have heq2 : -(∫ t in (0 : ℝ)..(T - h), (- η t) * ψ (W (x, t))) = ∫ t in Ioo 0 (T - h), η t * ψ (W (x, t)) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← integral_neg]
      refine iCA (aeA _ fun t => by ring)
    rw [heq1, hibp, heq2]
  have hlhs_lower : (∫ z in Q3h, max (W z) 0) - δ ≤ ∫ z in Qh, η z.2 * ψ (W z) := by
    have hQ3_sub : Q3h ⊆ Qh := prod_mono_right (Ioo_subset_Ioo_right (by linarith))
    have hQ3_meas : MeasurableSet Q3h := Ω.isOpen.measurableSet.prod mIoo
    have hmax_int : IntegrableOn (fun z => max (W z) 0) Q3h :=
      (IntegrableOn.mono_set (hW_mem.integrable (by norm_num)) hQ3_sub).sup (iOC (hs := hQ3h_fin.ne))
    have hψ_int3 : IntegrableOn (fun z => ψ (W z)) Q3h :=
      ((IntegrableOn.mono_set (hW_mem.integrable (by norm_num)) hQ3_sub).norm).mono'
        ((dC (fun s => (hψ_deriv s).differentiableAt)).comp_aestronglyMeasurable (hW_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ3_sub le_rfl)))
        (aeA _ fun z => by rw [rNA, rNA]; exact hψ_bdd _)
    have hstep1 : (∫ z in Q3h, max (W z) 0) - δ ≤ ∫ z in Q3h, ψ (W z) := by
      have h1 : ∫ z in Q3h, (max (W z) 0 - ε) ≤ ∫ z in Q3h, ψ (W z) :=
        iMn (hmax_int.sub (iOC (hs := hQ3h_fin.ne))) hψ_int3 fun z => hψ_lower (W z)
      rw [iS hmax_int (iOC (hs := hQ3h_fin.ne)), iSCt, smul_eq_mul, Measure.real] at h1
      have hεV : (volume Q3h).toReal * ε ≤ δ := by
        dsimp only [ε]
        have hpos : (0 : ℝ) < (volume Q3h).toReal + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith [tRN (a := volume Q3h)]
      linarith
    have hstep2 : (∫ z in Q3h, ψ (W z)) ≤ ∫ z in Qh, η z.2 * ψ (W z) := by
      have heq3 : (∫ z in Q3h, ψ (W z)) = ∫ z in Q3h, η z.2 * ψ (W z) := by
        refine iSC hQ3_meas fun z hz => ?_; rw [hη_one z.2 ⟨hz.2.1.le, hz.2.2.le⟩, one_mul]
      rw [heq3]
      exact setIntegral_mono_set hηψ_int (aeA _ fun z => mNN (hη_bnd z.2).1 (hψ_nn _))
        (Eventually.of_forall hQ3_sub)
    linarith
  have hrhs_upper :
      (∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (W z))) ≤
      T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) := by
    have hmf_dom : IntegrableOn (fun z => mT T h hh (fun w => |(|f w|) - F w|) z) Qh := by
      have ha_p : Integrable (fun w => |(|f w|) - F w|)
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        rw [← hmQ]; exact (hf.abs.sub hF_int).abs
      change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have hm1 := ((hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul (ha_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_proj)).integral_prod_right'; have hdom := (ha_p.norm.integral_prod_left.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne)); refine hdom.mono' hm1 ?_
      filter_upwards [qFst.ae ha_p.prod_right_ae] with z hz
      rw [mul_one]
      calc ‖mT T h hh (fun w => |(|f w|) - F w|) z‖
          ≤ ∫ τ in Ioo 0 T, ‖m1 h hh (τ - z.2) * |(|f (z.1, τ)|) - F (z.1, τ)|‖ := nI _
        _ ≤ ∫ τ in Ioo 0 T, Mρ * ‖|(|f (z.1, τ)|) - F (z.1, τ)|‖ :=
            iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mρ)
              (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMρ _) (nN _))
        _ = Mρ * ∫ τ in Ioo 0 T, ‖|(|f (z.1, τ)|) - F (z.1, τ)|‖ := iCM _ _
    have hmu0_dom : IntegrableOn (fun z : ST d => m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) Qh := by
      change Integrable _ ((volume : Measure (ST d)).restrict Qh); rw [hmQh]; have ha_0 : IntegrableOn (fun x => |(|u₀ x|) - g x|) (Ω : Set (Sp d)) := (hu₀_int.abs.sub hg_int).abs; have hdom := (ha_0.norm.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_Ih.ne))
      refine hdom.mono'
        (((hρ_cd.continuous.comp continuous_neg).measurable.comp mSnd).aestronglyMeasurable.mul
          ha_0.aestronglyMeasurable.comp_fst) (aeA _ fun z => by
        rw [mul_one, nM]; exact mR (hMρ _) (nN _))
    have hrhs_int : IntegrableOn (fun z => (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (W z))) Qh :=
      ((hmf_int.add hmu0_int).norm.const_mul T).mono'
        ((hmf_int.aestronglyMeasurable.add hmu0_int.aestronglyMeasurable).mul ((hθ_cd.continuous.comp cSnd).aestronglyMeasurable.mul (hσ_cd.continuous.comp_aestronglyMeasurable hW_mem.aestronglyMeasurable)))
        (by filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo)] with z hz
            have hθb := hθ_Icc z.2 ⟨hz.2.1.le, hz.2.2.le⟩; rw [nM, nM, rNN hθb.1, rNN (hσ_bnd _).1]
            have : θ z.2 * σ (W z) ≤ T := by
              calc θ z.2 * σ (W z) ≤ T * 1 := mLM hθb.2.1 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
                _ = T := mul_one T
            calc _ ≤ ‖_‖ * T := mL this (nN _)
              _ = T * ‖_‖ := mul_comm _ _)
    have hpt_rhs : ∀ᵐ z ∂(volume.restrict Qh),
        (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (W z)) ≤
        T * (mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) := by
      have ha_p : Integrable (fun w => |(|f w|) - F w|)
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        rw [← hmQ]; exact (hf.abs.sub hF_int).abs
      rw [hmQh]
      filter_upwards [aeM (Ω.isOpen.measurableSet.prod mIoo) |> fun hm => by rwa [hmQh] at hm,
        qFst.ae (hdf_p.prod_right_ae.and ha_p.prod_right_ae)] with z hz ⟨hzf, hza⟩
      have hθb := hθ_Icc z.2 ⟨hz.2.1.le, hz.2.2.le⟩; have hc_nn : 0 ≤ θ z.2 * σ (W z) := mNN hθb.1 (hσ_bnd _).1
      have hc_le : θ z.2 * σ (W z) ≤ T := by
        calc θ z.2 * σ (W z) ≤ T * 1 := mLM hθb.2.1 (hσ_bnd _).2 (hσ_bnd _).1 hT.le
          _ = T := mul_one T
      have h1 : mT T h hh (fun z => f z - F z) z ≤ mT T h hh (fun w => |(|f w|) - F w|) z := by
        refine iMn ?_ ?_ fun τ => mL (by linarith [le_abs_self (f (z.1, τ)), le_abs_self (|f (z.1, τ)| - F (z.1, τ))]) (hρ_nn _)
        · exact (hzf.norm.const_mul Mρ).mono'
            ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hzf.aestronglyMeasurable)
            (aeA _ fun τ => by dsimp only; rw [nS]; exact mR (hMρ _) (nN _))
        · exact (hza.norm.const_mul Mρ).mono'
            ((hρ_cd.continuous.comp (cId.sub cC)).aestronglyMeasurable.mul hza.aestronglyMeasurable)
            (aeA _ fun τ => by dsimp only; rw [nS]; exact mR (hMρ _) (nN _))
      have h2 : m1 h hh (-z.2) * (u₀ z.1 - g z.1) ≤ m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1| :=
        mL (by linarith [le_abs_self (u₀ z.1), le_abs_self (|u₀ z.1| - g z.1)]) (hρ_nn _)
      have hsum_nn : 0 ≤ mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1| :=
        aNN (iSN mIoo fun _ _ => mNN (hρ_nn _) (aN _))
          (mNN (hρ_nn _) (aN _))
      calc (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (W z))
          ≤ (mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) * (θ z.2 * σ (W z)) :=
            mR (add_le_add h1 h2) hc_nn
        _ ≤ (mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) * T :=
            mL hc_le hsum_nn
        _ = T * (mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) := mul_comm _ _
    have hint_f : ∫ z in Qh, mT T h hh (fun w => |(|f w|) - F w|) z ≤ ∫ z in Qset, |(|f z|) - F z| := by
      have ha_p : Integrable (fun w => |(|f w|) - F w|)
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        rw [← hmQ]; exact (hf.abs.sub hF_int).abs
      rw [hmQh, hmQ, iP _ (by rwa [← hmQh]), iP _ ha_p]
      refine iMnA ((by rwa [← hmQh] : Integrable _ _).integral_prod_left) ha_p.integral_prod_left ?_
      filter_upwards [ha_p.prod_right_ae] with x hx
      have h2d_t : Integrable (fun p : ℝ × ℝ => m1 h hh (p.2 - p.1) * |(|f (x, p.2)|) - F (x, p.2)|)
          ((volume.restrict (Ioo 0 (T - h))).prod (volume.restrict (Ioo 0 T))) := by
        have hdom := (iOC (C := Mρ) (hs := hfin_Ih.ne)).mul_prod hx.norm
        refine hdom.mono'
          ((hρ_cd.continuous.measurable.comp (mSnd.sub mFst)).aestronglyMeasurable.mul hx.aestronglyMeasurable.comp_snd)
          (aeA _ fun p => by rw [nM]; exact mR (hMρ _) (nN _))
      simp only [mT, smul_eq_mul]; rw [iIS (f := fun t τ => m1 h hh (τ - t) * |(|f (x, τ)|) - F (x, τ)|) h2d_t]; refine iMnA h2d_t.swap.integral_prod_left hx (aeA _ fun τ => ?_); dsimp only; rw [iMC]
      have hle1 : ∫ t in Ioo 0 (T - h), m1 h hh (τ - t) ≤ 1 := by
        have hi_all : Integrable (fun t : ℝ => m1 h hh (τ - t)) volume :=
          (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_sub_left τ
        calc ∫ t in Ioo 0 (T - h), m1 h hh (τ - t)
            ≤ ∫ t : ℝ, m1 h hh (τ - t) := iSL hi_all (aeA _ fun _ => hρ_nn _)
          _ = 1 := by rw [integral_sub_left_eq_self (m1 h hh) volume τ, hρ_int1]
      calc (∫ t in Ioo 0 (T - h), m1 h hh (τ - t)) * |(|f (x, τ)|) - F (x, τ)|
          ≤ 1 * |(|f (x, τ)|) - F (x, τ)| := mR hle1 (aN _)
        _ = |(|f (x, τ)|) - F (x, τ)| := one_mul _
    have hint_0 : ∫ z in Qh, m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1| ≤ ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x| := by
      rw [hmQh]
      have hmul_eq : ∫ z, m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|
          ∂((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 (T - h)))) =
          (∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) * (∫ t in Ioo 0 (T - h), m1 h hh (-t)) := by
        rw [← iPM (f := fun x => |(|u₀ x|) - g x|) (g := fun t => m1 h hh (-t))]; exact iCA (aeA _ fun z => mul_comm _ _)
      rw [hmul_eq]
      have hle1 : ∫ t in Ioo 0 (T - h), m1 h hh (-t) ≤ 1 := by
        have hi_all : Integrable (fun t : ℝ => m1 h hh (-t)) volume :=
          (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp).comp_neg
        calc ∫ t in Ioo 0 (T - h), m1 h hh (-t)
            ≤ ∫ t : ℝ, m1 h hh (-t) := iSL hi_all (aeA _ fun _ => hρ_nn _)
          _ = 1 := by rw [integral_neg_eq_self, hρ_int1]
      calc (∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) * (∫ t in Ioo 0 (T - h), m1 h hh (-t))
          ≤ (∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) * 1 :=
            mL hle1 (iSN Ω.isOpen.measurableSet fun _ _ => aN _)
        _ = ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x| := mul_one _
    calc ∫ z in Qh, (mT T h hh (fun z => f z - F z) z + m1 h hh (-z.2) * (u₀ z.1 - g z.1)) * (θ z.2 * σ (W z))
        ≤ ∫ z in Qh, T * (mT T h hh (fun w => |(|f w|) - F w|) z + m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) :=
          iMnA hrhs_int ((hmf_dom.add hmu0_dom).const_mul T) hpt_rhs
      _ = T * ((∫ z in Qh, mT T h hh (fun w => |(|f w|) - F w|) z) + ∫ z in Qh, m1 h hh (-z.2) * |(|u₀ z.1|) - g z.1|) := by rw [iCM, iA hmf_dom hmu0_dom]
      _ ≤ T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) :=
          mL (add_le_add hint_f hint_0) hT.le
  linarith
lemma mollT_L1_tendsto {d : ℕ} {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T : ℝ} (hT : 0 < T)
    {w : ST d → ℝ} (hw : IntegrableOn w (cylinder Ω T : Set (ST d))) :
    Tendsto (fun k : ℕ => ∫ z in (cylinder Ω T : Set (ST d)),
      |mT T (T / (7 * ((k : ℝ) + 1))) (by positivity) w z - w z|) atTop (nhds 0) := by
  let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); have hQ_meas : MeasurableSet Qset := (cylinder Ω T).isOpen.measurableSet
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  rw [Metric.tendsto_atTop]; intro ε hε; have hw_ind : Integrable (Qset.indicator w) volume := IntegrableOn.integrable_indicator hw hQ_meas
  obtain ⟨ψ, hψ_supp, hψ_err, hψ_cont, _⟩ := hw_ind.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  have huc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  set VQ : ℝ := (volume Qset).toReal + 1
  have hVQ_pos : 0 < VQ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / (4 * VQ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / (7 * δ)); refine ⟨N, fun k hk => ?_⟩
  set hk_r : ℝ := T / (7 * ((k : ℝ) + 1))
  have hhk : 0 < hk_r := by positivity
  have hhk_lt : hk_r < δ := by
    have h1 : T / (7 * δ) < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    dsimp only [hk_r]; rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp h1; nlinarith
  obtain ⟨hρ_cd, hρ_supp, hρ_nn, hρ_int1, hρ_zero⟩ := m1p hhk; have hρ_int : Integrable (m1 hk_r hhk) volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp; obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous; obtain ⟨Mψ, hMψ⟩ := hψ_supp.exists_bound_of_continuous hψ_cont; let Mψ_fn : ST d → ℝ := fun z => ∫ s : ℝ, m1 hk_r hhk s * ψ (z.1, z.2 + s)
  have hMψ_cont : Continuous Mψ_fn :=
    continuous_of_dominated (bound := fun s => m1 hk_r hhk s * Mψ)
      (fun z => (hρ_cd.continuous.mul (hψ_cont.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable)
      (fun z => aeA _ fun s => by rw [nM, rNN (hρ_nn s)]; exact mL (hMψ _) (hρ_nn s))
      (hρ_int.mul_const Mψ)
      (aeA _ fun s => cC.mul (hψ_cont.comp (cFst.prodMk (cSnd.add cC))))
  have hmoll_eq : ∀ z ∈ Qset, mT T hk_r hhk w z = ∫ s : ℝ, m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s) := by
    intro z hz; unfold mT; rw [← integral_indicator mIoo]
    have hsh := integral_add_right_eq_self (μ := volume)
      (fun s : ℝ => (Ioo 0 T).indicator (fun τ => m1 hk_r hhk (τ - z.2) • w (z.1, τ)) s) z.2
    rw [← hsh]; refine iCA (aeA _ fun s => ?_); dsimp only
    by_cases hs : s + z.2 ∈ Ioo 0 T
    · have hmem : (z.1, z.2 + s) ∈ Qset := ⟨hz.1, by rwa [add_comm]⟩
      rw [iM hs, iM hmem, smul_eq_mul, add_sub_cancel_right, add_comm]
    · have hnot : (z.1, z.2 + s) ∉ Qset := fun hm => hs (by rw [add_comm]; exact hm.2)
      rw [iNM hs, iNM hnot, mul_zero]
  have h2d_err : Integrable (fun p : (ST d) × ℝ => m1 hk_r hhk p.2 * |Qset.indicator w (p.1.1, p.1.2 + p.2) - ψ (p.1.1, p.1.2 + p.2)|)
      (volume.prod volume) := by
    have hdiff_int : Integrable (fun z : ST d => |Qset.indicator w z - ψ z|) volume :=
      (hw_ind.sub (hψ_cont.integrable_of_hasCompactSupport hψ_supp)).abs
    have hmeas : AEStronglyMeasurable (fun p : (ST d) × ℝ =>
        m1 hk_r hhk p.2 * |Qset.indicator w (p.1.1, p.1.2 + p.2) - ψ (p.1.1, p.1.2 + p.2)|) (volume.prod volume) := by
      have hqmp : MeasurePreserving (fun p : (ST d) × ℝ => ((p.1.1, p.1.2 + p.2), p.2))
          (volume.prod volume) (volume.prod volume) := by
        have hm_sh : Measurable (fun p : (ST d) × ℝ => ((p.1.1, p.1.2 + p.2), p.2)) :=
          ((mFst.comp mFst).prodMk ((mSnd.comp mFst).add mSnd)).prodMk mSnd
        refine ⟨hm_sh, ?_⟩; refine Measure.ext fun s hs => ?_; rw [Measure.map_apply hm_sh hs, Measure.prod_apply_symm (hm_sh hs), Measure.prod_apply_symm hs]; refine lC fun t => ?_
        have hsect : (fun z => (z, t)) ⁻¹' ((fun p : (ST d) × ℝ => ((p.1.1, p.1.2 + p.2), p.2)) ⁻¹' s) =
            (fun z : ST d => z + ((0 : Sp d), t)) ⁻¹' ((fun z => (z, t)) ⁻¹' s) := by
          ext ⟨x, u⟩; simp
        rw [hsect]
        have : (volume : Measure (ST d)).IsAddRightInvariant := by rw [mVP]; exact vpR d
        exact (measurePreserving_add_right (volume : Measure (ST d)) ((0 : Sp d), t)).measure_preimage
          ((measurable_id.prodMk mC) hs).nullMeasurableSet
      exact (hρ_cd.continuous.measurable.comp mSnd).aestronglyMeasurable.mul
        ((hdiff_int.aestronglyMeasurable.comp_fst).comp_measurePreserving hqmp)
    refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_norm, lPS _ hmeas.norm.aemeasurable.ennreal_ofReal]
    have hshift_s : ∀ s : ℝ, ∫⁻ z : ST d,
        ofReal ‖m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)|‖ =
        ofReal (m1 hk_r hhk s) * ∫⁻ z : ST d, ofReal |Qset.indicator w z - ψ z| := fun s => by
      have heq : ∀ z : ST d,
          ofReal ‖m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)|‖ =
          ofReal (m1 hk_r hhk s) *
            ofReal |Qset.indicator w (z + ((0 : Sp d), s)) - ψ (z + ((0 : Sp d), s))| := fun z => by
        rw [nM, rNN (hρ_nn s), rNN (aN _), oRM (hρ_nn s)]
        have hadd : z + ((0 : Sp d), s) = (z.1, z.2 + s) := by ext <;> simp
        rw [hadd]
      simp_rw [heq]
      have : (volume : Measure (ST d)).IsAddRightInvariant := by rw [mVP]; exact vpR d
      have hm_sh : AEMeasurable (fun z : ST d => ofReal |Qset.indicator w (z + ((0 : Sp d), s)) - ψ (z + ((0 : Sp d), s))|) volume :=
        (hdiff_int.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right (volume : Measure (ST d)) ((0 : Sp d), s))).aemeasurable.ennreal_ofReal
      rw [lintegral_const_mul'' _ hm_sh]; congr 1; exact lintegral_add_right_eq_self (μ := volume) (fun z : ST d => ofReal |Qset.indicator w z - ψ z|) ((0 : Sp d), s)
    simp_rw [hshift_s]; rw [lMC _ hρ_cd.continuous.measurable.ennreal_ofReal, ← oRI hρ_int (aeA _ hρ_nn), hρ_int1, oR1, one_mul, ← oRI hdiff_int (aeA _ fun _ => aN _)]; exact oRT
  have hmQ : (volume : Measure (ST d)).restrict Qset =
      (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
    change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
  have hw_p : Integrable w ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
  have hmoll_meas : AEStronglyMeasurable (mT T hk_r hhk w) (volume.restrict Qset) := by
    rw [hmQ]
    have hqmp : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
        (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))).prod (volume.restrict (Ioo 0 T)))
        ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
      have hm_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) := (mFst.comp mFst).prodMk mSnd; refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hm_p hs, Measure.prod_apply (hm_p hs)]; rw [Measure.prod_apply hs] at h0; have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) = Prod.mk p.1 ⁻¹' s := fun _ => rfl; simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
    exact ((hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul (hw_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).integral_prod_right'
  have hterm1 : ∫ z in Qset, |mT T hk_r hhk w z - Mψ_fn z| ≤ ε / 4 := by
    have hdom_z : Integrable (fun z : ST d => ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)|) volume :=
      h2d_err.integral_prod_left
    have hpt1 : ∀ᵐ z ∂(volume.restrict Qset),
        |mT T hk_r hhk w z - Mψ_fn z| ≤ ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| := by
      have hae_x : ∀ᵐ z ∂(volume.restrict Qset), IntegrableOn (fun τ => w (z.1, τ)) (Ioo 0 T) := by rw [hmQ]; exact qFst.ae hw_p.prod_right_ae
      filter_upwards [aeM hQ_meas, hae_x] with z hz hzx
      rw [hmoll_eq z hz]
      have hψ_s : Integrable (fun s : ℝ => m1 hk_r hhk s * ψ (z.1, z.2 + s)) volume :=
        (hρ_int.mul_const Mψ).mono'
          (hρ_cd.continuous.mul (hψ_cont.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable
          (aeA _ fun s => by rw [nM, rNN (hρ_nn s)]; exact mL (hMψ _) (hρ_nn s))
      have hw_s : Integrable (fun s : ℝ => m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s)) volume := by
        have h1 : Integrable (fun s : ℝ => (Ioo 0 T).indicator (fun τ => w (z.1, τ)) (s + z.2)) volume :=
          (IntegrableOn.integrable_indicator hzx mIoo).comp_add_right z.2
        have h2 : ∀ s : ℝ, Qset.indicator w (z.1, z.2 + s) = (Ioo 0 T).indicator (fun τ => w (z.1, τ)) (s + z.2) := fun s => by
          by_cases hs : s + z.2 ∈ Ioo 0 T
          · rw [iM hs, iM (show (z.1, z.2 + s) ∈ Qset from ⟨hz.1, by rwa [add_comm]⟩), add_comm]
          · rw [iNM hs, iNM (fun hm => hs (by rw [add_comm]; exact hm.2))]
        simp_rw [h2]
        exact (h1.norm.const_mul Mρ).mono' (hρ_cd.continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
          (aeA _ fun s => by rw [nM]; exact mR (hMρ _) (nN _))
      rw [← iS hw_s hψ_s, ← rNA]
      calc ‖∫ s : ℝ, (m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s) - m1 hk_r hhk s * ψ (z.1, z.2 + s))‖
          ≤ ∫ s : ℝ, ‖m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s) - m1 hk_r hhk s * ψ (z.1, z.2 + s)‖ :=
            nI _
        _ = ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| :=
            iCA (aeA _ fun s => by dsimp only; rw [← mul_sub, nM, rNN (hρ_nn s), rNA])
    have hm1_int : IntegrableOn (fun z => |mT T hk_r hhk w z - Mψ_fn z|) Qset :=
      hdom_z.integrableOn.mono' (continuous_abs.comp_aestronglyMeasurable (hmoll_meas.sub hMψ_cont.aestronglyMeasurable.restrict))
        (by filter_upwards [hpt1] with z hz; rwa [rNN (aN _)])
    calc ∫ z in Qset, |mT T hk_r hhk w z - Mψ_fn z|
        ≤ ∫ z in Qset, ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| :=
          iMnA hm1_int hdom_z.integrableOn hpt1
      _ ≤ ∫ z : ST d, ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| :=
          iSL hdom_z (aeA _ fun _ => integral_nonneg fun _ => mNN (hρ_nn _) (aN _))
      _ = ∫ s : ℝ, ∫ z : ST d, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| :=
          iIS h2d_err
      _ = ∫ s : ℝ, m1 hk_r hhk s * ∫ z : ST d, |Qset.indicator w z - ψ z| := by
          refine iCA (aeA _ fun s => ?_); dsimp only; rw [iCM]; congr 1
          have : (volume : Measure (ST d)).IsAddRightInvariant := by rw [mVP]; exact vpR d
          have hsh := integral_add_right_eq_self (μ := volume)
            (fun z : ST d => |Qset.indicator w z - ψ z|) ((0 : Sp d), s)
          have heq_a : ∀ a : ST d, (a.1, a.2 + s) = a + ((0 : Sp d), s) := fun a => by ext <;> simp
          simp_rw [heq_a]; exact hsh
      _ = ∫ z : ST d, |Qset.indicator w z - ψ z| := by rw [iMC, hρ_int1, one_mul]
      _ ≤ ε / 4 := by simpa only [rNA] using hψ_err
  have hterm2 : ∫ z in Qset, |Mψ_fn z - ψ z| ≤ ε / 4 := by
    have hpt2 : ∀ z : ST d, |Mψ_fn z - ψ z| ≤ ε / (4 * VQ) := fun z => by
      have hint1 : Integrable (fun s : ℝ => m1 hk_r hhk s * ψ (z.1, z.2 + s)) volume :=
        (hρ_int.mul_const Mψ).mono'
          (hρ_cd.continuous.mul (hψ_cont.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable
          (aeA _ fun s => by rw [nM, rNN (hρ_nn s)]; exact mL (hMψ _) (hρ_nn s))
      have hint2 : Integrable (fun s : ℝ => m1 hk_r hhk s * ψ z) volume := hρ_int.mul_const _
      have hdiff : Mψ_fn z - ψ z = ∫ s : ℝ, m1 hk_r hhk s * (ψ (z.1, z.2 + s) - ψ z) := by
        have h1 : ψ z = ∫ s : ℝ, m1 hk_r hhk s * ψ z := by rw [iMC, hρ_int1, one_mul]
        dsimp only [Mψ_fn]; conv_lhs => rw [h1]; rw [← iS hint1 hint2]
        exact iCA (aeA _ fun s => by ring)
      rw [hdiff, ← rNA]
      calc ‖∫ s : ℝ, m1 hk_r hhk s * (ψ (z.1, z.2 + s) - ψ z)‖
          ≤ ∫ s : ℝ, ‖m1 hk_r hhk s * (ψ (z.1, z.2 + s) - ψ z)‖ := nI _
        _ ≤ ∫ s : ℝ, m1 hk_r hhk s * (ε / (4 * VQ)) :=
            iMnN (aeA _ fun _ => nN _) (hρ_int.mul_const _)
              (aeA _ fun s => by
                dsimp only
                by_cases hs : m1 hk_r hhk s = 0
                · simp [hs]
                · have hsb := hρ_zero s hs
                  have hdist : dist (z.1, z.2 + s) z < δ := by
                    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]; simp only [add_sub_cancel_left]; rw [abs_of_neg hsb.2]; linarith
                  have hle := (hδ hdist).le; rw [Real.dist_eq, ← rNA] at hle; rw [nM, rNN (hρ_nn s)]
                  exact mL hle (hρ_nn s))
        _ = ε / (4 * VQ) := by rw [iMC, hρ_int1, one_mul]
    have hi2 : IntegrableOn (fun z => |Mψ_fn z - ψ z|) Qset :=
      (iOC (C := ε / (4 * VQ)) (hs := hQ_fin.ne)).mono'
        (hMψ_cont.sub hψ_cont).abs.aestronglyMeasurable.restrict
        (aeA _ fun z => by rw [rNN (aN _)]; exact hpt2 z)
    calc ∫ z in Qset, |Mψ_fn z - ψ z|
        ≤ ∫ _ in Qset, ε / (4 * VQ) := iMn hi2 (iOC (hs := hQ_fin.ne)) hpt2
      _ = (volume Qset).toReal * (ε / (4 * VQ)) := by rw [iSCt, smul_eq_mul, Measure.real]
      _ ≤ VQ * (ε / (4 * VQ)) := mR (by dsimp only [VQ]; linarith) (by positivity)
      _ = ε / 4 := by field_simp [hVQ_pos.ne']
  have hterm3 : ∫ z in Qset, |ψ z - w z| ≤ ε / 4 := by
    have heq3 : ∫ z in Qset, |ψ z - w z| = ∫ z in Qset, |Qset.indicator w z - ψ z| :=
      iSC hQ_meas fun z hz => by rw [iM hz, aSC]
    rw [heq3]
    calc ∫ z in Qset, |Qset.indicator w z - ψ z|
        ≤ ∫ z : ST d, |Qset.indicator w z - ψ z| :=
          iSL (hw_ind.sub (hψ_cont.integrable_of_hasCompactSupport hψ_supp)).abs (aeA _ fun _ => aN _)
      _ ≤ ε / 4 := by simpa only [rNA] using hψ_err
  have hi1 : IntegrableOn (fun z => |mT T hk_r hhk w z - Mψ_fn z|) Qset :=
    h2d_err.integral_prod_left.integrableOn.mono'
      (continuous_abs.comp_aestronglyMeasurable (hmoll_meas.sub hMψ_cont.aestronglyMeasurable.restrict))
      (by have hae_x : ∀ᵐ z ∂(volume.restrict Qset), IntegrableOn (fun τ => w (z.1, τ)) (Ioo 0 T) := by
            rw [hmQ]; exact qFst.ae hw_p.prod_right_ae
          filter_upwards [aeM hQ_meas, hae_x] with z hz hzx
          rw [rNN (aN _), hmoll_eq z hz]
          have hψ_s : Integrable (fun s : ℝ => m1 hk_r hhk s * ψ (z.1, z.2 + s)) volume :=
            (hρ_int.mul_const Mψ).mono'
              (hρ_cd.continuous.mul (hψ_cont.comp (cC.prodMk (cC.add cId)))).aestronglyMeasurable
              (aeA _ fun s => by rw [nM, rNN (hρ_nn s)]; exact mL (hMψ _) (hρ_nn s))
          have hw_s : Integrable (fun s : ℝ => m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s)) volume := by
            have h1 : Integrable (fun s : ℝ => (Ioo 0 T).indicator (fun τ => w (z.1, τ)) (s + z.2)) volume :=
              (IntegrableOn.integrable_indicator hzx mIoo).comp_add_right z.2
            have h2 : ∀ s : ℝ, Qset.indicator w (z.1, z.2 + s) = (Ioo 0 T).indicator (fun τ => w (z.1, τ)) (s + z.2) := fun s => by
              by_cases hs : s + z.2 ∈ Ioo 0 T
              · rw [iM hs, iM (show (z.1, z.2 + s) ∈ Qset from ⟨hz.1, by rwa [add_comm]⟩), add_comm]
              · rw [iNM hs, iNM (fun hm => hs (by rw [add_comm]; exact hm.2))]
            simp_rw [h2]
            exact (h1.norm.const_mul Mρ).mono' (hρ_cd.continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
              (aeA _ fun s => by rw [nM]; exact mR (hMρ _) (nN _))
          rw [← iS hw_s hψ_s, ← rNA]
          calc ‖∫ s : ℝ, (m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s) - m1 hk_r hhk s * ψ (z.1, z.2 + s))‖
              ≤ ∫ s : ℝ, ‖m1 hk_r hhk s * Qset.indicator w (z.1, z.2 + s) - m1 hk_r hhk s * ψ (z.1, z.2 + s)‖ :=
                nI _
            _ = ∫ s : ℝ, m1 hk_r hhk s * |Qset.indicator w (z.1, z.2 + s) - ψ (z.1, z.2 + s)| :=
                iCA (aeA _ fun s => by dsimp only; rw [← mul_sub, nM, rNN (hρ_nn s), rNA]))
  have hi2 : IntegrableOn (fun z => |Mψ_fn z - ψ z|) Qset :=
    (iOC (C := 2 * Mψ) (hs := hQ_fin.ne)).mono'
      (hMψ_cont.sub hψ_cont).abs.aestronglyMeasurable.restrict
      (aeA _ fun z => by
        rw [rNN (aN _)]
        have hM1 : |Mψ_fn z| ≤ Mψ := by
          rw [← rNA]
          calc ‖∫ s : ℝ, m1 hk_r hhk s * ψ (z.1, z.2 + s)‖
              ≤ ∫ s : ℝ, ‖m1 hk_r hhk s * ψ (z.1, z.2 + s)‖ := nI _
            _ ≤ ∫ s : ℝ, m1 hk_r hhk s * Mψ :=
                iMnN (aeA _ fun _ => nN _) (hρ_int.mul_const Mψ)
                  (aeA _ fun s => by dsimp only; rw [nM, rNN (hρ_nn s)]; exact mL (hMψ _) (hρ_nn s))
            _ = Mψ := by rw [iMC, hρ_int1, one_mul]
        calc |Mψ_fn z - ψ z| ≤ |Mψ_fn z| + |ψ z| := abs_sub _ _
          _ ≤ Mψ + Mψ := add_le_add hM1 (by simpa [rNA] using hMψ z)
          _ = 2 * Mψ := by ring)
  have hi3 : IntegrableOn (fun z => |ψ z - w z|) Qset :=
    ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn.sub hw).abs
  have hi12 : IntegrableOn (fun z => |mT T hk_r hhk w z - Mψ_fn z| + |Mψ_fn z - ψ z|) Qset := hi1.add hi2
  have hi_tot : IntegrableOn (fun z => |mT T hk_r hhk w z - w z|) Qset :=
    (hi12.add hi3).mono' (continuous_abs.comp_aestronglyMeasurable (hmoll_meas.sub hw.aestronglyMeasurable))
      (aeA _ fun z => by
        rw [rNN (aN _)]
        calc |mT T hk_r hhk w z - w z| = |(mT T hk_r hhk w z - Mψ_fn z) + (Mψ_fn z - ψ z) + (ψ z - w z)| := by ring_nf
          _ ≤ |(mT T hk_r hhk w z - Mψ_fn z) + (Mψ_fn z - ψ z)| + |ψ z - w z| := aAL _ _
          _ ≤ |mT T hk_r hhk w z - Mψ_fn z| + |Mψ_fn z - ψ z| + |ψ z - w z| := by linarith [aAL (mT T hk_r hhk w z - Mψ_fn z) (Mψ_fn z - ψ z)])
  rw [Real.dist_eq, sub_zero, aON (iSN hQ_meas fun _ _ => aN _)]
  calc ∫ z in Qset, |mT T hk_r hhk w z - w z|
      ≤ ∫ z in Qset, ((|mT T hk_r hhk w z - Mψ_fn z| + |Mψ_fn z - ψ z|) + |ψ z - w z|) :=
        iMn hi_tot (hi12.add hi3) fun z => by
          calc |mT T hk_r hhk w z - w z| = |(mT T hk_r hhk w z - Mψ_fn z) + (Mψ_fn z - ψ z) + (ψ z - w z)| := by ring_nf
            _ ≤ |(mT T hk_r hhk w z - Mψ_fn z) + (Mψ_fn z - ψ z)| + |ψ z - w z| := aAL _ _
            _ ≤ |mT T hk_r hhk w z - Mψ_fn z| + |Mψ_fn z - ψ z| + |ψ z - w z| := by linarith [aAL (mT T hk_r hhk w z - Mψ_fn z) (Mψ_fn z - ψ z)]
    _ = ((∫ z in Qset, |mT T hk_r hhk w z - Mψ_fn z|) + ∫ z in Qset, |Mψ_fn z - ψ z|) + ∫ z in Qset, |ψ z - w z| := by rw [iA hi12 hi3, iA hi1 hi2]
    _ ≤ (ε / 4 + ε / 4) + ε / 4 := by linarith
    _ < ε := by linarith
lemma weakSolution_upper_ae {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T : ℝ} (hT : 0 < T)
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} (hsol : IsWeakSolution Ω T u f u₀) :
    let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let f_m := hsol.2.1.aestronglyMeasurable.enorm.mk (fun z => ‖f z‖ₑ); let u0_m := hsol.1.aestronglyMeasurable.enorm.mk (fun x => ‖u₀ x‖ₑ); let Vex := fun z => Tf d (Qset.indicator f_m) z + Ti d ((Ω : Set (Sp d)).indicator u0_m) z
    ∀ᵐ z ∂(volume.restrict Qset), Vex z < ⊤ ∧ u z ≤ (Vex z).toReal := by
  intro Qset f_m u0_m Vex; have hQ_meas : MeasurableSet Qset := (cylinder Ω T).isOpen.measurableSet; have hΩ_meas : MeasurableSet (Ω : Set (Sp d)) := Ω.isOpen.measurableSet
  have hQ_fin : volume Qset < ⊤ := by
    change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_bdd.measure_lt_top oRT
  have hΩ_fin : volume (Ω : Set (Sp d)) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Qset) := ⟨by rw [mRA]; exact hQ_fin⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Sp d))) := ⟨by rw [mRA]; exact hΩ_fin⟩
  have hu_mem : MemLp u 2 (volume.restrict Qset) := by obtain ⟨_, _, _, G, hG, _⟩ := hsol; exact hG.1
  have hu_int : IntegrableOn u Qset := hu_mem.integrable (by norm_num)
  have hu₀_int : IntegrableOn u₀ (Ω : Set (Sp d)) := hsol.1.integrable (by norm_num)
  have hf_int : IntegrableOn f Qset := hsol.2.1; have hfm_meas : Measurable f_m := hsol.2.1.aestronglyMeasurable.enorm.measurable_mk; have hu0m_meas : Measurable u0_m := hsol.1.aestronglyMeasurable.enorm.measurable_mk
  have hsmooth_bound : ∀ {g : Sp d → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ {F : ST d → ℝ}, ContDiff ℝ ∞ F → HasCompactSupport F → (∀ z, 0 ≤ F z) →
      (∀ z : ST d, F z ≠ 0 → 0 < z.2 ∧ z.2 < T) →
      ∫ z in Qset, max (u z - vS d g F z) 0 ≤
      T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) := by
    intro g hg_cd hg_supp hg_nn F hF_cd hF_supp hF_nn hF_time; let v := vS d g F; obtain ⟨⟨Mv, hMv⟩, _, hv_cont, _⟩ := vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
    have hv_int : IntegrableOn v Qset :=
      (iOC (C := max Mv 0) (hs := hQ_fin.ne)).mono'
        ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable hQ_meas)
        (by filter_upwards [aeM hQ_meas] with z hz using (hMv z hz.2.1 hz.2.2).trans (le_max_left _ _))
    have hdu_int : IntegrableOn (fun z => u z - v z) Qset := hu_int.sub hv_int; let hseq : ℕ → ℝ := fun k => T / (7 * ((k : ℝ) + 1))
    have hh_pos : ∀ k, 0 < hseq k := fun k => by positivity
    have h6h : ∀ k, 6 * hseq k < T := fun k => by
      dsimp only [hseq]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hL_tend : Tendsto (fun k : ℕ => ∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k), max (u z - v z) 0)
        atTop (nhds (∫ z in Qset, max (u z - v z) 0)) := by
      have heq_ind : ∀ k, (∫ z in (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k), max (u z - v z) 0) =
          ∫ z in Qset, ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k)).indicator (fun z => max (u z - v z) 0) z := fun k => by
        rw [setIntegral_indicator (hΩ_meas.prod mIoo)]
        have hsub : (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k) ⊆ Qset :=
          prod_mono_right (Ioo_subset_Ioo_right (by linarith [hh_pos k]))
        rw [Set.inter_eq_right.mpr hsub]
      simp_rw [heq_ind]
      have hmax_int : IntegrableOn (fun z => max (u z - v z) 0) Qset :=
        hdu_int.sup (iOC (hs := hQ_fin.ne))
      refine tendsto_integral_of_dominated_convergence (fun z => max (u z - v z) 0)
        (fun k => hmax_int.aestronglyMeasurable.indicator (hΩ_meas.prod mIoo))
        hmax_int (fun k => aeA _ fun z => by
          rw [rNN (indicator_nonneg (fun _ _ => le_max_right _ _) _)]
          by_cases hz : z ∈ (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k)
          · rw [iM hz]
          · rw [iNM hz]; exact le_max_right _ _) ?_
      filter_upwards [aeM hQ_meas] with z hz
      refine tendsto_const_nhds.congr' ?_
      have h3h0 : Tendsto (fun k : ℕ => 3 * hseq k) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        simpa only [mul_zero] using ((tendsto_const_nhds (x := 3 * T / 7)).mul (tendsto_inv_atTop_zero.comp h1)).congr fun k => by
          dsimp only [hseq, Function.comp_apply]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      filter_upwards [h3h0.eventually (Iio_mem_nhds (sub_pos.mpr hz.2.2))] with k hk
      rw [iM (show z ∈ (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k) from ⟨hz.1, hz.2.1, by linarith⟩)]
    have hR_tend : Tendsto (fun k : ℕ => T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) + ∫ z in Qset, |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)|) atTop
        (nhds (T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (mollT_L1_tendsto hΩ_bdd hT hdu_int)
    refine le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun k => ?_); let Q3k : Set (ST d) := (Ω : Set (Sp d)) ×ˢ Ioo 0 (T - 3 * hseq k)
    have hQ3k_sub : Q3k ⊆ Qset := prod_mono_right (Ioo_subset_Ioo_right (by linarith [hh_pos k]))
    have hbd_k := mollified_positive_part_bound hd hΩ_bdd hT (hh_pos k) (h6h k) hsol hg_cd hg_supp hg_nn hF_cd hF_supp hF_nn hF_time
    have htri : ∀ z, max (u z - v z) 0 ≤ max (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z) 0 +
        |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)| := fun z => by
      have ha : u z - v z ≤ mT T (hseq k) (hh_pos k) (fun z => u z - v z) z +
          |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)| := by
        linarith [neg_abs_le (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z))]
      exact max_le (by linarith [le_max_left (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z) 0])
        (aNN (le_max_right _ _) (aN _))
    have hW_int : IntegrableOn (mT T (hseq k) (hh_pos k) (fun z => u z - v z)) Q3k := by
      obtain ⟨_, _, _, _, hmb⟩ := mollT_L1_L2_bounds hΩ_bdd hT (hh_pos k) (h6h k)
      have hv_mem : MemLp v 2 (volume.restrict Qset) :=
        MemLp.of_bound ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable hQ_meas)
          (max Mv 0) (by filter_upwards [aeM hQ_meas] with z hz using (hMv z hz.2.1 hz.2.2).trans (le_max_left _ _))
      have hQh_fin : volume ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - hseq k)) < ⊤ := by
        change (volume.prod volume) ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - hseq k)) < ⊤; rw [mP, Real.volume_Ioo]; exact eMT hΩ_fin oRT
      have : IsFiniteMeasure (volume.restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 (T - hseq k))) :=
        ⟨by rw [mRA]; exact hQh_fin⟩
      exact IntegrableOn.mono_set ((hmb _ (hu_mem.sub hv_mem)).1.integrable (by norm_num))
        (prod_mono_right (Ioo_subset_Ioo_right (by linarith [hh_pos k])))
    have hQ3k_fin : volume Q3k < ⊤ := lt_of_le_of_lt (measure_mono hQ3k_sub) hQ_fin
    have hmaxW_int : IntegrableOn (fun z => max (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z) 0) Q3k :=
      hW_int.sup (iOC (hs := hQ3k_fin.ne))
    have herr_int3 : IntegrableOn (fun z => |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)|) Q3k :=
      (hW_int.sub (hdu_int.mono_set hQ3k_sub)).abs
    have herr_intQ : IntegrableOn (fun z => |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)|) Qset := by
      obtain ⟨hρ_cd, hρ_supp, _, _, _⟩ := m1p (hh_pos k); obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous
      have hmQ : (volume : Measure (ST d)).restrict Qset =
          (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
        change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
      have hdu_p : Integrable (fun z => u z - v z) ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by rwa [← hmQ]
      have hfin_IT : volume (Ioo 0 T) < ⊤ := by rw [Real.volume_Ioo]; exact oRT
      have hqmp : Measure.QuasiMeasurePreserving (fun q : (ST d) × ℝ => (q.1.1, q.2))
          (((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))).prod (volume.restrict (Ioo 0 T)))
          ((volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T))) := by
        have hm_p : Measurable (fun q : (ST d) × ℝ => (q.1.1, q.2)) := (mFst.comp mFst).prodMk mSnd; refine ⟨hm_p, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hm_p hs, Measure.prod_apply (hm_p hs)]; rw [Measure.prod_apply hs] at h0; have hsect : ∀ p : ST d, Prod.mk p ⁻¹' ((fun q : (ST d) × ℝ => (q.1.1, q.2)) ⁻¹' s) = Prod.mk p.1 ⁻¹' s := fun _ => rfl; simp_rw [hsect]; rw [lP _ (show Measurable (fun p : ST d => (volume.restrict (Ioo 0 T)) (Prod.mk p.1 ⁻¹' s)) from (measurable_measure_prodMk_left hs).comp mFst).aemeasurable]; simp_rw [lintegral_const, mRA]; rw [lMC _ (measurable_measure_prodMk_left hs), h0, zero_mul]
      have hm_W : IntegrableOn (mT T (hseq k) (hh_pos k) (fun z => u z - v z)) Qset := by
        change Integrable _ ((volume : Measure (ST d)).restrict Qset); rw [hmQ]; have hm1 := ((hρ_cd.continuous.measurable.comp (mSnd.sub (mSnd.comp mFst))).aestronglyMeasurable.smul (hdu_p.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).integral_prod_right'; refine ((hdu_p.norm.integral_prod_left.const_mul Mρ).mul_prod (iOC (C := (1 : ℝ)) (hs := hfin_IT.ne))).mono' hm1 ?_
        filter_upwards [qFst.ae hdu_p.prod_right_ae] with z hz
        rw [mul_one]
        calc ‖mT T (hseq k) (hh_pos k) (fun z => u z - v z) z‖
            ≤ ∫ τ in Ioo 0 T, ‖m1 (hseq k) (hh_pos k) (τ - z.2) * (u (z.1, τ) - v (z.1, τ))‖ := nI _
          _ ≤ ∫ τ in Ioo 0 T, Mρ * ‖u (z.1, τ) - v (z.1, τ)‖ :=
              iMnN (aeA _ fun _ => nN _) (hz.norm.const_mul Mρ)
                (aeA _ fun τ => by dsimp only; rw [nM]; exact mR (hMρ _) (nN _))
          _ = Mρ * ∫ τ in Ioo 0 T, ‖u (z.1, τ) - v (z.1, τ)‖ := iCM _ _
      exact (hm_W.sub hdu_int).abs
    calc ∫ z in Q3k, max (u z - v z) 0
        ≤ ∫ z in Q3k, (max (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z) 0 +
            |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)|) :=
          iMn ((hdu_int.mono_set hQ3k_sub).sup (iOC (hs := hQ3k_fin.ne))) (hmaxW_int.add herr_int3) htri
      _ = (∫ z in Q3k, max (mT T (hseq k) (hh_pos k) (fun z => u z - v z) z) 0) +
            ∫ z in Q3k, |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)| :=
          iA hmaxW_int herr_int3
      _ ≤ T * ((∫ z in Qset, |(|f z|) - F z|) + ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x|) +
            ∫ z in Qset, |mT T (hseq k) (hh_pos k) (fun z => u z - v z) z - (u z - v z)| :=
          add_le_add hbd_k (setIntegral_mono_set herr_intQ (aeA _ fun _ => aN _) (Eventually.of_forall hQ3k_sub))
  have hVex_meas : Measurable Vex :=
    (mTf (hfm_meas.indicator hQ_meas)).add (mTi (hu0m_meas.indicator hΩ_meas))
  have hVex_L1 : ∫⁻ z in Qset, Vex z < ⊤ := by
    have hp1 : (1 : ℝ≥0∞) ≤ 1 := le_rfl
    have hsub_f : (1 : ℝ≥0∞)⁻¹ < (1 : ℝ≥0∞)⁻¹ + 2 / (d + 2 : ℝ≥0∞) := by
      simp only [inv_one]
      have hpos : (0 : ℝ≥0∞) < 2 / (d + 2 : ℝ≥0∞) := ENNReal.div_pos (by simp) (by exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, by simp⟩)
      exact ENNReal.lt_add_right (by simp) hpos.ne'
    have hsub_i : (d : ℝ≥0∞) * (1 : ℝ≥0∞)⁻¹ < (d + 2 : ℝ≥0∞) * (1 : ℝ≥0∞)⁻¹ := by
      simp only [inv_one, mul_one]
      exact ENNReal.lt_add_right (ENNReal.natCast_ne_top d) (by simp)
    obtain ⟨C_f, hCf⟩ := T_force_admissible_bound hd hΩ_bdd hT hp1 hp1 (Or.inl hsub_f); obtain ⟨C_i, hCi⟩ := T_init_admissible_bound hd hΩ_bdd hT hp1 hp1 (Or.inl hsub_i)
    have hf_l1 : ennLp f_m 1 (volume.restrict Qset) < ⊤ := by
      rw [eLnt _ ENNReal.one_ne_top, ENNReal.toReal_one, div_one, eR1]; simp only [eR1]; rw [lCA hsol.2.1.aestronglyMeasurable.enorm.ae_eq_mk.symm]; exact hf_int.hasFiniteIntegral
    have hu0_l1 : ennLp u0_m 1 (volume.restrict (Ω : Set (Sp d))) < ⊤ := by
      rw [eLnt _ ENNReal.one_ne_top, ENNReal.toReal_one, div_one, eR1]; simp only [eR1]; rw [lCA hsol.1.aestronglyMeasurable.enorm.ae_eq_mk.symm]; exact hu₀_int.hasFiniteIntegral
    have h1 : ∫⁻ z in Qset, Tf d (Qset.indicator f_m) z < ⊤ := by
      have h := hCf f_m hfm_meas; rw [eLnt _ ENNReal.one_ne_top, ENNReal.toReal_one, div_one, eR1] at h; simp only [eR1] at h; exact lt_of_le_of_lt h (eMT ENNReal.coe_lt_top hf_l1)
    have h2 : ∫⁻ z in Qset, Ti d ((Ω : Set (Sp d)).indicator u0_m) z < ⊤ := by
      have h := hCi u0_m hu0m_meas; rw [eLnt _ ENNReal.one_ne_top, ENNReal.toReal_one, div_one, eR1] at h; simp only [eR1] at h; exact lt_of_le_of_lt h (eMT ENNReal.coe_lt_top hu0_l1)
    rw [lAL (mTf (hfm_meas.indicator hQ_meas)) _]; exact eAT.mpr ⟨h1, h2⟩
  have hVex_fin : ∀ᵐ z ∂(volume.restrict Qset), Vex z < ⊤ := ae_lt_top hVex_meas hVex_L1.ne
  have hVex_int : IntegrableOn (fun z => (Vex z).toReal) Qset := by
    refine ⟨hVex_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩; change ∫⁻ z in Qset, ‖(Vex z).toReal‖ₑ < ⊤
    calc ∫⁻ z in Qset, ‖(Vex z).toReal‖ₑ
        ≤ ∫⁻ z in Qset, Vex z := lM fun z => by rw [← oRN, rNN tRN]; exact ENNReal.ofReal_toReal_le
      _ < ⊤ := hVex_L1
  have hpos_le0 : ∫ z in Qset, max (u z - (Vex z).toReal) 0 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_; rw [zero_add]
    set ε : ℝ := δ / (4 * T)
    have hε : 0 < ε := by positivity
    obtain ⟨g, hg_cd, hg_supp, hg_nn, hg_err⟩ := exists_smooth_approx_init hu₀_int hε; obtain ⟨F, hF_cd, hF_supp, hF_nn, hF_time, hF_err⟩ := exists_smooth_approx_force hT hf_int hε; let err_g : Sp d → ℝ := fun x => |(Ω : Set (Sp d)).indicator (fun x => |u₀ x|) x - g x|
    let err_F : ST d → ℝ := fun z => |Qset.indicator (fun z => |f z|) z - F z|
    have herr_g_int : Integrable err_g volume :=
      ((IntegrableOn.integrable_indicator hu₀_int.abs hΩ_meas).sub (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)).abs
    have herr_F_int : Integrable err_F volume :=
      ((IntegrableOn.integrable_indicator hf_int.abs hQ_meas).sub (hF_cd.continuous.integrable_of_hasCompactSupport hF_supp)).abs
    have herr_g_m := herr_g_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal; have herr_F_m := herr_F_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal; let Eg : Sp d → ℝ≥0∞ := herr_g_m.mk (fun x => ofReal (err_g x)); let EF : ST d → ℝ≥0∞ := herr_F_m.mk (fun z => ofReal (err_F z)); have hEg_meas : Measurable Eg := herr_g_m.measurable_mk; have hEF_meas : Measurable EF := herr_F_m.measurable_mk
    have hv_dom : ∀ z : ST d, ofReal (vS d g F z) ≤ Vex z + Ti d Eg z + Tf d EF z := fun z => by
      have hg_ae : ∀ᵐ y : Sp d, ofReal (g y) ≤ (Ω : Set (Sp d)).indicator u0_m y + Eg y := by
        have h1 : ∀ᵐ y : Sp d, (Ω : Set (Sp d)).indicator (fun x => ‖u₀ x‖ₑ) y = (Ω : Set (Sp d)).indicator u0_m y := by
          have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Sp d))), ‖u₀ x‖ₑ = u0_m x := hsol.1.aestronglyMeasurable.enorm.ae_eq_mk; rw [ae_restrict_iff' hΩ_meas] at hae
          filter_upwards [hae] with y hy
          by_cases hmy : y ∈ (Ω : Set (Sp d))
          · simp [iM hmy, hy hmy]
          · simp [iNM hmy]
        filter_upwards [h1, herr_g_m.ae_eq_mk] with y hy1 hy2
        dsimp only [Eg]; rw [← hy1, ← hy2]
        by_cases hmy : y ∈ (Ω : Set (Sp d))
        · rw [iM hmy, ← oRN, rNA, ← oRA (aN _) (aN _)]
          refine oRL ?_; rw [iM hmy]; linarith [neg_abs_le (|u₀ y| - g y)]
        · rw [iNM hmy, zero_add]
          refine oRL ?_; dsimp only [err_g]; rw [iNM hmy, zero_sub, abs_neg, aON (hg_nn y)]
      have hF_ae : ∀ᵐ w : ST d, ofReal (F w) ≤ Qset.indicator f_m w + EF w := by
        have h1 : ∀ᵐ w : ST d, Qset.indicator (fun z => ‖f z‖ₑ) w = Qset.indicator f_m w := by
          have hae : ∀ᵐ z ∂(volume.restrict Qset), ‖f z‖ₑ = f_m z := hsol.2.1.aestronglyMeasurable.enorm.ae_eq_mk; rw [ae_restrict_iff' hQ_meas] at hae
          filter_upwards [hae] with w hw
          by_cases hmw : w ∈ Qset
          · simp [iM hmw, hw hmw]
          · simp [iNM hmw]
        filter_upwards [h1, herr_F_m.ae_eq_mk] with w hw1 hw2
        dsimp only [EF]; rw [← hw1, ← hw2]
        by_cases hmw : w ∈ Qset
        · rw [iM hmw, ← oRN, rNA, ← oRA (aN _) (aN _)]
          refine oRL ?_; rw [iM hmw]; linarith [neg_abs_le (|f w| - F w)]
        · rw [iNM hmw, zero_add]
          refine oRL ?_; dsimp only [err_F]; rw [iNM hmw, zero_sub, abs_neg, aON (hF_nn w)]
      have h1 : ofReal (vI d g z) ≤ Ti d ((Ω : Set (Sp d)).indicator u0_m) z + Ti d Eg z := by
        rw [ofReal_vInit_eq_T_init hg_cd.continuous hg_supp hg_nn]
        unfold Ti; split_ifs with ht
        · rw [← lAL (f := fun y => ofReal (hk d z.2 (z.1 - y)) * (Ω : Set (Sp d)).indicator u0_m y) (((c_hk d z.2).comp (cC.sub cId)).measurable.ennreal_ofReal.mul (hu0m_meas.indicator hΩ_meas))]
          refine lMA ?_
          filter_upwards [hg_ae] with y hy
          rw [← mul_add]; exact mul_le_mul' le_rfl hy
        · simp
      have h2 : ofReal (vF d F z) ≤ Tf d (Qset.indicator f_m) z + Tf d EF z := by
        rw [ofReal_vForce_eq_T_force hd hF_cd.continuous hF_supp hF_nn]; unfold Tf; rw [← lAL (f := fun w => ofReal (hk d (z.2 - w.2) (z.1 - w.1)) * Qset.indicator f_m w) (((m_hk d).comp ((mC.sub mFst).prodMk (mC.sub mSnd))).ennreal_ofReal.mul (hfm_meas.indicator hQ_meas))]; refine lMA ?_
        filter_upwards [hF_ae] with w hw
        rw [← mul_add]; exact mul_le_mul' le_rfl hw
      rw [vS, oRA (vInit_nonneg hg_nn z) (vForce_nonneg hF_nn z)]
      calc ofReal (vI d g z) + ofReal (vF d F z)
          ≤ (Ti d ((Ω : Set (Sp d)).indicator u0_m) z + Ti d Eg z) +
              (Tf d (Qset.indicator f_m) z + Tf d EF z) := add_le_add h1 h2
        _ = Vex z + Ti d Eg z + Tf d EF z := by dsimp only [Vex]; ring
    have hEg_L1 : ∫⁻ z in Qset, Ti d Eg z ≤ ofReal (T * ε) := by
      have hmQ : (volume : Measure (ST d)).restrict Qset =
          (volume.restrict (Ω : Set (Sp d))).prod (volume.restrict (Ioo 0 T)) := by
        change (volume : Measure (ST d)).restrict ((Ω : Set (Sp d)) ×ˢ Ioo 0 T) = _; rw [mVP, ← mPR]
      calc ∫⁻ z in Qset, Ti d Eg z
          ≤ ∫⁻ z in (univ : Set (Sp d)) ×ˢ Ioo 0 T, Ti d Eg z :=
            lintegral_mono_set (prod_mono_left (subset_univ _))
        _ = ∫⁻ t in Ioo 0 T, ∫⁻ x : Sp d, Ti d Eg (x, t) := by
            have hm : (volume : Measure (ST d)).restrict ((univ : Set (Sp d)) ×ˢ Ioo 0 T) =
                volume.prod (volume.restrict (Ioo 0 T)) := by
              rw [mVP, ← mPR, Measure.restrict_univ]
            rw [hm, lPS _ (mTi hEg_meas).aemeasurable]
        _ = ∫⁻ _t in Ioo 0 T, ∫⁻ y : Sp d, Eg y := by
            refine setLIntegral_congr_fun mIoo fun t ht => ?_
            have hT : ∀ x, Ti d Eg (x, t) = ∫⁻ y : Sp d, ofReal (hk d t (x - y)) * Eg y := fun x =>
              if_pos ht.1
            simp_rw [hT]; rw [lIS (((m_hk d).comp ((mFst.sub mSnd).prodMk mC)).ennreal_ofReal.mul (hEg_meas.comp mSnd)).aemeasurable]; refine lC fun y => ?_; rw [lMC (f := fun x => ofReal (hk d t (x - y))) _ (((c_hk d t).comp (cId.sub cC)).measurable.ennreal_ofReal), lintegral_sub_right_eq_self (μ := volume) (fun u => ofReal (hk d t u)) y]; obtain ⟨hint, hval⟩ := i_hk (d := d) ht.1; rw [← oRI hint (aeA _ (hk_nn d t)), hval, oR1, one_mul]
        _ = ofReal T * ∫⁻ y : Sp d, Eg y := by rw [lintegral_const, mRA, Real.volume_Ioo, sub_zero, mul_comm]
        _ ≤ ofReal T * ofReal ε := by
            refine mul_le_mul' le_rfl ?_; rw [lCA herr_g_m.ae_eq_mk.symm, ← oRI herr_g_int (aeA _ fun _ => aN _)]; exact oRL hg_err.le
        _ = ofReal (T * ε) := (oRM hT.le).symm
    have hEF_L1 : ∫⁻ z in Qset, Tf d EF z ≤ ofReal (T * ε) := by
      have : (volume.prod volume : Measure (ST d)).IsAddLeftInvariant := vpL d; have : (volume.prod volume : Measure (ST d)).IsAddRightInvariant := vpR d; have : (volume.prod volume : Measure (ST d)).IsNegInvariant := vpN d; let K_T : ST d → ℝ≥0∞ := fun u => if 0 < u.2 ∧ u.2 < T then ofReal (hk d u.2 u.1) else 0
      have hKT_meas : Measurable K_T :=
        (m_hk d).ennreal_ofReal.ite
          ((isOpen_lt cC cSnd).inter (isOpen_lt cSnd cC)).measurableSet mC
      have hEF_time_ae : ∀ᵐ w ∂(volume.prod volume : Measure (ST d)), EF w ≠ 0 → 0 < w.2 ∧ w.2 < T := by
        rw [← mVP]
        filter_upwards [herr_F_m.ae_eq_mk] with w hw hne
        dsimp only [EF] at hne; rw [← hw] at hne
        have herr_ne : err_F w ≠ 0 := fun h0 => hne (by simp [h0])
        by_cases hmw : w ∈ Qset
        · exact hmw.2
        · have hFne : F w ≠ 0 := fun h0 => herr_ne (by simp [err_F, iNM hmw, h0])
          exact hF_time w hFne
      have hT_eq : ∀ z ∈ Qset, Tf d EF z = ∫⁻ w : ST d, K_T (z - w) * EF w ∂(volume.prod volume) := fun z hz => by
        unfold Tf; refine lCA ?_
        filter_upwards [hEF_time_ae] with w hw
        by_cases hEF0 : EF w = 0
        · simp [hEF0]
        · have hwt := hw hEF0
          simp only [K_T, Prod.fst_sub, Prod.snd_sub]
          by_cases hpos : 0 < z.2 - w.2
          · rw [if_pos ⟨hpos, by linarith [hz.2.2, hwt.1]⟩]
          · rw [if_neg (fun h => hpos h.1), hk_np (not_lt.mp hpos), oR0]
      calc ∫⁻ z in Qset, Tf d EF z
          = ∫⁻ z in Qset, ∫⁻ w : ST d, K_T (z - w) * EF w ∂(volume.prod volume) :=
            setLIntegral_congr_fun hQ_meas hT_eq
        _ ≤ ∫⁻ z : ST d, ∫⁻ w : ST d, K_T (z - w) * EF w ∂(volume.prod volume) ∂(volume.prod volume) := by rw [← mVP]; exact setLIntegral_le_lintegral _ _
        _ = ∫⁻ w : ST d, (∫⁻ z : ST d, K_T (z - w) ∂(volume.prod volume)) * EF w ∂(volume.prod volume) := by
            rw [lIS ((hKT_meas.comp (mFst.sub mSnd)).mul (hEF_meas.comp mSnd)).aemeasurable]; exact lC fun w => lMC _ (hKT_meas.comp (measurable_id.sub mC))
        _ = ofReal T * ∫⁻ w : ST d, EF w ∂(volume.prod volume) := by
            have hKT_int : ∀ w : ST d, ∫⁻ z : ST d, K_T (z - w) ∂(volume.prod volume) = ofReal T := fun w => by
              rw [lintegral_sub_right_eq_self (μ := volume.prod volume) K_T w]; obtain ⟨hKT_i, hKT_v⟩ := integrable_heatKernelTrunc hd hT
              have heq : ∀ u, K_T u = ofReal (hkT d T u) := fun u => by unfold K_T hkT; split_ifs <;> simp
              simp_rw [heq]; rw [← oRI hKT_i (aeA _ (hkt_nn d T)), hKT_v]
            simp_rw [hKT_int]; exact lCM _ hEF_meas
        _ ≤ ofReal T * ofReal ε := by
            refine mul_le_mul' le_rfl ?_; rw [← mVP, lCA herr_F_m.ae_eq_mk.symm, ← oRI herr_F_int (aeA _ fun _ => aN _)]; exact oRL hF_err.le
        _ = ofReal (T * ε) := (oRM hT.le).symm
    have hEg_fin : ∀ᵐ z ∂(volume.restrict Qset), Ti d Eg z < ⊤ :=
      ae_lt_top (mTi hEg_meas) (lt_of_le_of_lt hEg_L1 oRT).ne
    have hEF_fin : ∀ᵐ z ∂(volume.restrict Qset), Tf d EF z < ⊤ :=
      ae_lt_top (mTf hEF_meas) (lt_of_le_of_lt hEF_L1 oRT).ne
    have hEg_int : IntegrableOn (fun z => (Ti d Eg z).toReal) Qset := by
      refine ⟨(mTi hEg_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩; change ∫⁻ z in Qset, ‖(Ti d Eg z).toReal‖ₑ < ⊤
      exact lt_of_le_of_lt (lM fun z => by
        rw [← oRN, rNN tRN]; exact ENNReal.ofReal_toReal_le)
        (lt_of_le_of_lt hEg_L1 oRT)
    have hEF_int : IntegrableOn (fun z => (Tf d EF z).toReal) Qset := by
      refine ⟨(mTf hEF_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩; change ∫⁻ z in Qset, ‖(Tf d EF z).toReal‖ₑ < ⊤
      exact lt_of_le_of_lt (lM fun z => by
        rw [← oRN, rNN tRN]; exact ENNReal.ofReal_toReal_le)
        (lt_of_le_of_lt hEF_L1 oRT)
    have hEg_real : ∫ z in Qset, (Ti d Eg z).toReal ≤ T * ε := by
      have h1 := oRI hEg_int (aeA _ fun _ => tRN)
      have h2 : ofReal (∫ z in Qset, (Ti d Eg z).toReal) ≤ ofReal (T * ε) := by rw [h1]; exact (lM fun _ => ENNReal.ofReal_toReal_le).trans hEg_L1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    have hEF_real : ∫ z in Qset, (Tf d EF z).toReal ≤ T * ε := by
      have h1 := oRI hEF_int (aeA _ fun _ => tRN)
      have h2 : ofReal (∫ z in Qset, (Tf d EF z).toReal) ≤ ofReal (T * ε) := by rw [h1]; exact (lM fun _ => ENNReal.ofReal_toReal_le).trans hEF_L1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    obtain ⟨⟨Mv, hMv⟩, _, hv_cont, _⟩ := vSbc hd hT hg_cd hg_supp hF_cd hF_supp hF_time
    have hv_int : IntegrableOn (vS d g F) Qset :=
      (iOC (C := max Mv 0) (hs := hQ_fin.ne)).mono'
        ((hv_cont.mono (fun z hz => ⟨trivial, hz.2⟩)).aestronglyMeasurable hQ_meas)
        (by filter_upwards [aeM hQ_meas] with z hz using (hMv z hz.2.1 hz.2.2).trans (le_max_left _ _))
    have hmax_v_int : IntegrableOn (fun z => max (u z - vS d g F z) 0) Qset :=
      (hu_int.sub hv_int).sup (iOC (hs := hQ_fin.ne))
    have hmax_ex_int : IntegrableOn (fun z => max (u z - (Vex z).toReal) 0) Qset :=
      (hu_int.sub hVex_int).sup (iOC (hs := hQ_fin.ne))
    have hpt_ae : ∀ᵐ z ∂(volume.restrict Qset),
        max (u z - (Vex z).toReal) 0 ≤ max (u z - vS d g F z) 0 + (Ti d Eg z).toReal + (Tf d EF z).toReal := by
      filter_upwards [hVex_fin, hEg_fin, hEF_fin] with z hz1 hz2 hz3
      have hle_enn := hv_dom z
      have hle_real : vS d g F z ≤ (Vex z).toReal + (Ti d Eg z).toReal + (Tf d EF z).toReal := by
        have hsum_ne : Vex z + Ti d Eg z + Tf d EF z ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hz1.ne, hz2.ne⟩, hz3.ne⟩
        have hto := ENNReal.toReal_mono hsum_ne hle_enn; rw [tRoR (vSol_nonneg hg_nn hF_nn z), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hz1.ne, hz2.ne⟩) hz3.ne, ENNReal.toReal_add hz1.ne hz2.ne] at hto; exact hto
      exact max_le (by linarith [le_max_left (u z - vS d g F z) 0])
        (aNN (aNN (le_max_right _ _) tRN) tRN)
    have herr_Q : ∫ z in Qset, |(|f z|) - F z| ≤ ε := by
      have heq : ∫ z in Qset, |(|f z|) - F z| = ∫ z in Qset, err_F z :=
        iSC hQ_meas fun z hz => by simp [err_F, iM hz]
      rw [heq]; exact (iSL herr_F_int (aeA _ fun _ => aN _)).trans hF_err.le
    have herr_Ω : ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x| ≤ ε := by
      have heq : ∫ x in (Ω : Set (Sp d)), |(|u₀ x|) - g x| = ∫ x in (Ω : Set (Sp d)), err_g x :=
        iSC hΩ_meas fun x hx => by simp [err_g, iM hx]
      rw [heq]; exact (iSL herr_g_int (aeA _ fun _ => aN _)).trans hg_err.le
    have hsm := hsmooth_bound hg_cd hg_supp hg_nn hF_cd hF_supp hF_nn hF_time; have hi12 : IntegrableOn (fun z => max (u z - vS d g F z) 0 + (Ti d Eg z).toReal) Qset := hmax_v_int.add hEg_int
    calc ∫ z in Qset, max (u z - (Vex z).toReal) 0
        ≤ ∫ z in Qset, ((max (u z - vS d g F z) 0 + (Ti d Eg z).toReal) + (Tf d EF z).toReal) :=
          iMnA hmax_ex_int (hi12.add hEF_int) hpt_ae
      _ = ((∫ z in Qset, max (u z - vS d g F z) 0) + ∫ z in Qset, (Ti d Eg z).toReal) +
            ∫ z in Qset, (Tf d EF z).toReal := by rw [iA hi12 hEF_int, iA hmax_v_int hEg_int]
      _ ≤ (T * (ε + ε) + T * ε) + T * ε := by linarith [mL (add_le_add herr_Q herr_Ω) hT.le]
      _ = δ := by dsimp only [ε]; field_simp [hT.ne']; ring
  have hpos_eq0 : ∫ z in Qset, max (u z - (Vex z).toReal) 0 = 0 :=
    le_antisymm hpos_le0 (iSN hQ_meas fun _ _ => le_max_right _ _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (aeA _ fun _ => le_max_right _ _) ((hu_int.sub hVex_int).sup (iOC (hs := hQ_fin.ne)))).mp hpos_eq0
  filter_upwards [hVex_fin, hae0] with z hzfin hz0
  refine ⟨hzfin, ?_⟩; have hle : max (u z - (Vex z).toReal) 0 = 0 := hz0; linarith [le_max_left (u z - (Vex z).toReal) 0]
lemma isWeakSolution_neg {d : ℕ} {Ω : Opens (Sp d)} {T : ℝ}
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} (hsol : IsWeakSolution Ω T u f u₀) :
    IsWeakSolution Ω T (fun z => -u z) (fun z => -f z) (fun x => -u₀ x) := by
  rcases hsol with ⟨hu₀, hf, ⟨K, hK⟩, G, ⟨hu_mem, hG_mem, happrox⟩, hweak⟩
  refine ⟨hu₀.neg, hf.neg, ⟨K, fun φ => ?_⟩, fun z => -G z, ⟨hu_mem.neg, hG_mem.neg, fun ε hε => ?_⟩, fun φ => ?_⟩
  · have heq : (∫ z in (cylinder Ω T : Set (ST d)), (-u z) * dt φ z) =
        - ∫ z in (cylinder Ω T : Set (ST d)), u z * dt φ z := by
      rw [← integral_neg]; exact iCA (aeA _ fun z => by ring)
    rw [heq, abs_neg]; exact hK φ
  · obtain ⟨φ, hφ⟩ := happrox ε hε
    let nφ : 𝓓(cylinder Ω T, ℝ) := ⟨fun z => -φ z, φ.contDiff.neg, φ.hasCompactSupport.neg, by
      refine (closure_mono fun z hz => ?_).trans φ.tsupport_subset
      simpa using hz⟩
    have hdx_neg : ∀ z, dx nφ z = -dx φ z := fun z => by
      have h1 : HasGradientAt (fun x => φ (x, z.2)) (dx φ z) z.1 :=
        (((φ.contDiff.differentiable (by simp)).differentiableAt (x := z)).comp z.1
          (differentiableAt_id.prodMk (differentiableAt_const z.2))).hasGradientAt
      have h2 : HasGradientAt (fun x => nφ (x, z.2)) (-dx φ z) z.1 := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact (hasGradientAt_iff_hasFDerivAt.mp h1).neg
      exact h2.gradient
    refine ⟨nφ, ?_⟩
    have h1 : (fun z => -u z - nφ z) = -(fun z => u z - φ z) := by funext z; change -u z - (-φ z) = -(u z - φ z); ring
    have h2 : (fun z => -G z - dx nφ z) = -(fun z => G z - dx φ z) := by funext z; rw [hdx_neg]; change -G z - -dx φ z = -(G z - dx φ z); abel
    rw [h1, h2, eLpNorm_neg, eLpNorm_neg]; exact hφ
  · have h1 : (∫ z in (cylinder Ω T : Set (ST d)), inner ℝ (-G z) (dx φ z) - (-u z) * dt φ z) =
        - ∫ z in (cylinder Ω T : Set (ST d)), inner ℝ (G z) (dx φ z) - u z * dt φ z := by
      rw [← integral_neg]; refine iCA (aeA _ fun z => ?_); dsimp only; rw [inner_neg_left]; ring
    have h2 : (∫ z in (cylinder Ω T : Set (ST d)), (-f z) * φ z) =
        - ∫ z in (cylinder Ω T : Set (ST d)), f z * φ z := by
      rw [← integral_neg]; exact iCA (aeA _ fun z => by ring)
    have h3 : (∫ x in (Ω : Set (Sp d)), (-u₀ x) * φ (x, 0)) =
        - ∫ x in (Ω : Set (Sp d)), u₀ x * φ (x, 0) := by
      rw [← integral_neg]; exact iCA (aeA _ fun x => by ring)
    rw [h1, h2, h3, hweak φ]; ring
lemma weakSolution_pointwise_domination {d : ℕ} (hd : 1 ≤ d) {Ω : Opens (Sp d)}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Sp d))) {T : ℝ} (hT : 0 < T)
    {u f : ST d → ℝ} {u₀ : Sp d → ℝ} (hsol : IsWeakSolution Ω T u f u₀) :
    let Qset : Set (ST d) := (cylinder Ω T : Set (ST d)); let f_m := hsol.2.1.aestronglyMeasurable.enorm.mk (fun z => ‖f z‖ₑ); let u0_m := hsol.1.aestronglyMeasurable.enorm.mk (fun x => ‖u₀ x‖ₑ)
    ∀ᵐ z ∂(volume.restrict Qset),
      ‖u z‖ₑ ≤ Tf d (Qset.indicator f_m) z + Ti d ((Ω : Set (Sp d)).indicator u0_m) z := by
  intro Qset f_m u0_m; have hpos := weakSolution_upper_ae hd hΩ_bdd hT hsol; have hneg := weakSolution_upper_ae hd hΩ_bdd hT (isWeakSolution_neg hsol); have hQ_meas : MeasurableSet Qset := (cylinder Ω T).isOpen.measurableSet; have hΩ_meas : MeasurableSet (Ω : Set (Sp d)) := Ω.isOpen.measurableSet; let f_m' := (isWeakSolution_neg hsol).2.1.aestronglyMeasurable.enorm.mk (fun z => ‖-f z‖ₑ); let u0_m' := (isWeakSolution_neg hsol).1.aestronglyMeasurable.enorm.mk (fun x => ‖-u₀ x‖ₑ)
  have hf_eq : ∀ z : ST d, Tf d (Qset.indicator f_m') z = Tf d (Qset.indicator f_m) z := fun z => by
    unfold Tf; refine lCA ?_; have hae1 : ∀ᵐ w ∂(volume.restrict Qset), ‖f w‖ₑ = f_m w := hsol.2.1.aestronglyMeasurable.enorm.ae_eq_mk; have hae2 : ∀ᵐ w ∂(volume.restrict Qset), ‖-f w‖ₑ = f_m' w := (isWeakSolution_neg hsol).2.1.aestronglyMeasurable.enorm.ae_eq_mk; rw [ae_restrict_iff' hQ_meas] at hae1 hae2
    filter_upwards [hae1, hae2] with w hw1 hw2
    by_cases hmw : w ∈ Qset
    · simp only [iM hmw]; congr 1
      have h1 := hw1 hmw; have h2 := hw2 hmw; simp only [enorm_neg] at h2; exact h2.symm.trans h1
    · simp [iNM hmw]
  have hu0_eq : ∀ z : ST d, Ti d ((Ω : Set (Sp d)).indicator u0_m') z =
      Ti d ((Ω : Set (Sp d)).indicator u0_m) z := fun z => by
    unfold Ti; split_ifs with ht
    · refine lCA ?_
      have hae1 : ∀ᵐ y ∂(volume.restrict (Ω : Set (Sp d))), ‖u₀ y‖ₑ = u0_m y := hsol.1.aestronglyMeasurable.enorm.ae_eq_mk; have hae2 : ∀ᵐ y ∂(volume.restrict (Ω : Set (Sp d))), ‖-u₀ y‖ₑ = u0_m' y := (isWeakSolution_neg hsol).1.aestronglyMeasurable.enorm.ae_eq_mk; rw [ae_restrict_iff' hΩ_meas] at hae1 hae2
      filter_upwards [hae1, hae2] with y hy1 hy2
      by_cases hmy : y ∈ (Ω : Set (Sp d))
      · simp only [iM hmy]; congr 1
        have h1 := hy1 hmy; have h2 := hy2 hmy; simp only [enorm_neg] at h2; exact h2.symm.trans h1
      · simp [iNM hmy]
    · rfl
  filter_upwards [hpos, hneg] with z ⟨hzfin, hzle⟩ ⟨_, hznle⟩
  rw [hf_eq z, hu0_eq z] at hznle
  have habs : |u z| ≤ (Tf d (Qset.indicator f_m) z + Ti d ((Ω : Set (Sp d)).indicator u0_m) z).toReal :=
    abs_le.mpr ⟨by linarith, hzle⟩
  rw [← oRN, rNA]; exact (oRL habs).trans ENNReal.ofReal_toReal_le
end OMA.Mo418304
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal
open OMA.S_mo_418304 OMA.Mo418304
theorem OMA.solution : type_of% @OMA.S_mo_418304.main := by
  intro d hd Ω _ hΩ_bdd T hT p q r hadm
  rcases hadm with ⟨hp1, hq1, hr1, hpq, hpr⟩
  obtain ⟨C₁, hC₁⟩ := T_force_admissible_bound hd hΩ_bdd hT hp1 hq1 hpq; obtain ⟨C₂, hC₂⟩ := T_init_admissible_bound hd hΩ_bdd hT hp1 hr1 hpr
  refine ⟨2 * max C₁ C₂ + 1, by positivity, fun u f u₀ hsol _ _ => ?_⟩
  let Qset : Set (Space d × ℝ) := (cylinder Ω T : Set (Space d × ℝ)); let f_m := hsol.2.1.aestronglyMeasurable.enorm.mk (fun z => ‖f z‖ₑ); let u0_m := hsol.1.aestronglyMeasurable.enorm.mk (fun x => ‖u₀ x‖ₑ); have hdom := weakSolution_pointwise_domination hd hΩ_bdd hT hsol; have hQ_meas : MeasurableSet Qset := (cylinder Ω T).isOpen.measurableSet; have hΩ_meas : MeasurableSet (Ω : Set (Space d)) := Ω.isOpen.measurableSet; have hfm_meas : Measurable f_m := hsol.2.1.aestronglyMeasurable.enorm.measurable_mk; have hu0m_meas : Measurable u0_m := hsol.1.aestronglyMeasurable.enorm.measurable_mk; have h1 := hC₁ f_m hfm_meas; have h2 := hC₂ u0_m hu0m_meas
  have hf_eq : ennLp f_m q (volume.restrict Qset) = eLpNorm f q (volume.restrict Qset) := by
    rw [eLpNorm_eq_ennLp f hq1]; exact ennLp_congr_ae hsol.2.1.aestronglyMeasurable.enorm.ae_eq_mk.symm
  have hu0_eq : ennLp u0_m r (volume.restrict (Ω : Set (Space d))) = eLpNorm u₀ r (volume.restrict (Ω : Set (Space d))) := by
    rw [eLpNorm_eq_ennLp u₀ hr1]; exact ennLp_congr_ae hsol.1.aestronglyMeasurable.enorm.ae_eq_mk.symm
  rw [eLpNorm_eq_ennLp u hp1]
  calc ennLp (fun z => ‖u z‖ₑ) p (volume.restrict Qset)
      ≤ ennLp (fun z => Tf d (Qset.indicator f_m) z + Ti d ((Ω : Set (Space d)).indicator u0_m) z)
          p (volume.restrict Qset) := ennLp_mono_ae hdom
    _ ≤ 2 * (ennLp (Tf d (Qset.indicator f_m)) p (volume.restrict Qset) + ennLp (Ti d ((Ω : Set (Space d)).indicator u0_m)) p (volume.restrict Qset)) :=
        ennLp_add_le (mTf (hfm_meas.indicator hQ_meas)) hp1 (volume.restrict Qset)
    _ ≤ 2 * ((C₁ : ℝ≥0∞) * ennLp f_m q (volume.restrict Qset) + (C₂ : ℝ≥0∞) * ennLp u0_m r (volume.restrict (Ω : Set (Space d)))) :=
        mul_le_mul' le_rfl (add_le_add h1 h2)
    _ ≤ 2 * (((max C₁ C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm f q (volume.restrict Qset) +
          ((max C₁ C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm u₀ r (volume.restrict (Ω : Set (Space d)))) := by
        rw [hf_eq, hu0_eq]; exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left C₁ C₂)) le_rfl) (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right C₁ C₂)) le_rfl))
    _ = ((2 * max C₁ C₂ : ℝ≥0) : ℝ≥0∞) * (eLpNorm f q (volume.restrict Qset) +
          eLpNorm u₀ r (volume.restrict (Ω : Set (Space d)))) := by
        rw [← mul_add, ← mul_assoc, ENNReal.coe_mul]; simp
    _ ≤ ((2 * max C₁ C₂ + 1 : ℝ≥0) : ℝ≥0∞) * (eLpNorm f q (volume.restrict Qset) + eLpNorm u₀ r (volume.restrict (Ω : Set (Space d)))) :=
        mul_le_mul' (ENNReal.coe_le_coe.mpr (le_self_add)) le_rfl
