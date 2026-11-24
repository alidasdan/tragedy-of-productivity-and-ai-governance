import Tragedy.OrderedField
import Tragedy.Real
import Tragedy.StageGame
import Tragedy.RepeatedGame
import Tragedy.TragedyIndex
import Tragedy.Productivity

/-!
# Master Verification File for All Theoretical Results in the paper

Imports all six modules (including the concrete `CompleteOrderedField Real`
construction), instantiates concrete non-vacuity witnesses over `Real` for both
the true and false sides of the `iff` equivalences in Proposition 8, and prints
the axiom dependencies of every top-level theorem to confirm zero `sorry`
(`sorryAx`) and zero custom axioms.
-/

namespace Tragedy
open OrderedField CompleteOrderedField

/-! ### Concrete Non-Vacuity Witnesses over `Real` (Both Sides of `iff`) -/

section RealWitnesses

private theorem real_ofNat_lt {a b : Nat} (h : a < b) : (ofNat a : Real) < ofNat b := by
  have hk : 0 < b - a := Nat.sub_pos_of_lt h
  have hba : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt h)
  rw [← hba, ofNat_add]
  have := add_lt_add_left (ofNat_pos (R := Real) hk) (ofNat a)
  rw [add_zero] at this; exact this

/-- Standard 2-player Prisoner's Dilemma over `Real`: `T = 4, R = 3, P = 1, S = 0`
    (`G = 1, v = 2, τ = 1/2`), with binary public signal `ψ = 1/2`. -/
noncomputable def pd2Real : StageGame 2 Real := symmTwoPlayer 4 3 1 0

noncomputable def pd2SignalReal : PublicSignal 2 Real where
  alarmProb := fun s =>
    letI := Classical.propDecidable
    if s = allC 2 then 0 else 1 / 2
  ψ := fun _ => 1 / 2
  prob_bounds := fun s => by
    split
    · exact ⟨le_refl' 0, zero_le_one⟩
    · exact ⟨le_of_lt (div_pos zero_lt_one two_pos),
        by rw [div_le_iff two_pos, one_mul']; exact le_of_lt (real_ofNat_lt (by decide))⟩
  no_false_alarm := by simp
  ψ_pos := fun _ => div_pos zero_lt_one two_pos
  ψ_le_one := fun _ => by rw [div_le_iff two_pos, one_mul']; exact le_of_lt (real_ofNat_lt (by decide))
  single_dev := fun i => by
    have hne : update (allC 2) i .D ≠ allC 2 := by
      intro heq; have := congrFun heq i; rw [update_same] at this; exact Action.noConfusion this
    simp [hne]

/-- Concrete witness over `Real` showing BOTH the true side (`δ = 9/10`) and the
    false side (`δ = 1/10`) of Proposition 8(i) and 8(ii), and BOTH the true side
    (`δ = 1/2`) and the false side (`δ = 1/5`) of Proposition 8(iii). -/
theorem repeated_game_witnesses_real :
    IsPPE pd2Real pd2SignalReal (9 / 10) triggerStrat ∧
    (¬ ∃ σ : Fin 2 → PubStrat Real,
      IsPPE pd2Real pd2SignalReal (1 / 10) σ ∧
      ∀ k, (fun i => σ i (List.replicate k false)) = pureMixed (allC 2)) ∧
    IsSPE pd2Real (1 / 2) grimStrat ∧
    (¬ ∃ σ : Fin 2 → PerfStrat 2 Real,
      IsSPE pd2Real (1 / 5) σ ∧
      ∀ k, (fun i => σ i (List.replicate k (allC 2))) = pureMixed (allC 2)) := by
  have h2 : (0 : Real) < 2 := two_pos
  have h5 : (0 : Real) < 5 := ofNat_pos (by decide)
  have h10 : (0 : Real) < 10 := ofNat_pos (by decide)
  have hPD : CondC3 pd2Real ∧ CondC4 pd2Real :=
    (symm_two_player_pd_iff (4 : Real) 3 1 0).mpr
      ⟨real_ofNat_lt (by decide), real_ofNat_lt (by decide), zero_lt_one⟩
  have hDne : IsMixedNE pd2Real (pureMixed (allD 2)) := (thm_main_b pd2Real hPD.1 hPD.2).2.1
  have hC2 : CondC2Weak pd2Real := by
    intro i j s hji
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hji
    · cases h0 : s 0 <;> simp [pd2Real, symmTwoPlayer, update, h0]
      · exact le_of_lt (real_ofNat_lt (by decide))
      · exact le_of_lt (real_ofNat_lt (by decide))
    · cases h1 : s 1 <;> simp [pd2Real, symmTwoPlayer, update, h1]
      · exact le_of_lt (real_ofNat_lt (by decide))
      · exact le_of_lt (real_ofNat_lt (by decide))
    · exact absurd rfl hji
  have hmin : ∀ i s, punishPayoff pd2Real i ≤ pd2Real.U i (update s i .D) :=
    condC2Weak_implies_defectorFloor pd2Real hC2
  have hG : ∀ i, gainAtC pd2Real i = 1 := fun i => by
    unfold gainAtC gain pd2Real
    rcases fin2_cases i with rfl | rfl <;> (
      simp [symmTwoPlayer, update, allC]
      apply add_right_cancel (c := (3 : Real)); rw [sub_add_cancel]
      change ofNat 4 = ofNat 1 + ofNat 3; rw [← ofNat_add])
  have hv : ∀ i, surplus pd2Real i = 2 := fun i => by
    unfold surplus rewardPayoff punishPayoff pd2Real
    rcases fin2_cases i with rfl | rfl <;> (
      simp [symmTwoPlayer, allC, allD]
      apply add_right_cancel (c := (1 : Real)); rw [sub_add_cancel]
      change ofNat 3 = ofNat 2 + ofNat 1; rw [← ofNat_add])
  have hδ9_0 : (0 : Real) ≤ 9 / 10 := le_of_lt (div_pos (ofNat_pos (by decide)) h10)
  have hδ9_1 : (9 / 10 : Real) < 1 := by
    rw [div_lt_iff h10, one_mul']; exact real_ofNat_lt (by decide)
  have hδ1_0 : (0 : Real) ≤ 1 / 10 := le_of_lt (div_pos zero_lt_one h10)
  have hδ1_1 : (1 / 10 : Real) < 1 := by
    rw [div_lt_iff h10, one_mul']; exact real_ofNat_lt (by decide)
  have hδhalf_0 : (0 : Real) ≤ 1 / 2 := le_of_lt (div_pos zero_lt_one h2)
  have hδhalf_1 : (1 / 2 : Real) < 1 := by
    rw [div_lt_iff h2, one_mul']; exact real_ofNat_lt (by decide)
  have hδ5_0 : (0 : Real) ≤ 1 / 5 := le_of_lt (div_pos zero_lt_one h5)
  have hδ5_1 : (1 / 5 : Real) < 1 := by
    rw [div_lt_iff h5, one_mul']; exact real_ofNat_lt (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- True side of Prop 8(i): δ = 9/10, (1 - 9/10)*1 = 1/10 ≤ 9/10 = (9/10)*(1/2)*2
    apply (prop_trigger_i pd2Real pd2SignalReal hδ9_0 hδ9_1 hDne).mpr
    intro i; rw [hG i, hv i, mul_one]
    change (1 : Real) - 9 / 10 ≤ (9 / 10) * (1 / 2) * 2
    rw [mul_assoc' (9 / 10 : Real) (1 / 2) 2, mul_div_cancel (ne_of_gt h2), mul_one]
    apply Classical.byContradiction; intro hnot
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_le hnot) h10
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h10)] at hlt
    have h1 : (10 : Real) - 9 = 1 := by
      apply add_right_cancel (c := (9 : Real)); rw [sub_add_cancel]
      change ofNat 10 = ofNat 1 + ofNat 9; rw [← ofNat_add]
    rw [h1] at hlt
    exact not_le_of_lt hlt (le_of_lt (real_ofNat_lt (by decide)))
  · -- False side of Prop 8(ii): δ = 1/10, (1 - 1/10)*1 = 9/10 > 1/10 = (1/10)*(1/2)*2
    intro hex
    have hineq := (prop_trigger_ii pd2Real pd2SignalReal hδ1_0 hδ1_1 hDne hmin).mp hex 0
    rw [hG 0, hv 0, mul_one] at hineq
    change (1 : Real) - 1 / 10 ≤ (1 / 10) * (1 / 2) * 2 at hineq
    rw [mul_assoc' (1 / 10 : Real) (1 / 2) 2, mul_div_cancel (ne_of_gt h2), mul_one] at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq (le_of_lt h10)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h10)] at hmul
    have h9 : (10 : Real) - 1 = 9 := by
      apply add_right_cancel (c := (1 : Real)); rw [sub_add_cancel]
      change ofNat 10 = ofNat 9 + ofNat 1; rw [← ofNat_add]
    rw [h9] at hmul
    exact not_le_of_lt (real_ofNat_lt (by decide)) hmul
  · -- True side of Prop 8(iii): δ = 1/2, (1 - 1/2)*1 = 1/2 ≤ 1 = (1/2)*2
    apply (grim_isSPE_iff pd2Real hδhalf_0 hδhalf_1 hDne).mpr
    intro i; rw [hG i, hv i, mul_one, mul_div_cancel (ne_of_gt h2)]
    have : (1 : Real) - 1 / 2 = 1 / 2 := by
      apply add_right_cancel (c := (1 / 2 : Real)); rw [sub_add_cancel, add_halves]
    rw [this]; exact le_of_lt hδhalf_1
  · -- False side of Prop 8(iii): δ = 1/5, (1 - 1/5)*1 = 4/5 > 2/5 = (1/5)*2
    intro hex
    have hineq := (prop_trigger_iii pd2Real hδ5_0 hδ5_1 hDne hmin).mp hex 0
    rw [hG 0, hv 0, mul_one] at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq (le_of_lt h5)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h5),
        mul_assoc' (1 / 5 : Real) 2 5, mul_comm' (2 : Real) 5, ← mul_assoc',
        mul_div_cancel (ne_of_gt h5), one_mul'] at hmul
    have h4 : (5 : Real) - 1 = 4 := by
      apply add_right_cancel (c := (1 : Real)); rw [sub_add_cancel]
      change ofNat 5 = ofNat 4 + ofNat 1; rw [← ofNat_add]
    rw [h4] at hmul
    exact not_le_of_lt (real_ofNat_lt (by decide)) hmul

/-- Concrete instantiation of the harsher-punishment theorem over `Real`. -/
theorem harsher_punishment_real :
    let G := harsherGame (R := Real)
    let sig := harsherSignal (R := Real)
    let δ : Real := 7 / 10
    0 ≤ δ ∧ δ < 1 ∧
    IsMixedNE G (pureMixed (allD 3)) ∧
    CondC4 G ∧
    (¬ ∀ i s, punishPayoff G i ≤ G.U i (update s i .D)) ∧
    (¬ IsPPE G sig δ triggerStrat) ∧
    (IsPPE G sig δ cyclicStrat ∧
     ∀ k, (fun i => cyclicStrat (R := Real) i (List.replicate k false)) = pureMixed (allC 3)) :=
  harsher_punishment_sustains_cooperation (R := Real)

/-- Concrete instantiation of the full Table 2 Tragedy Index verification over `Real`. -/
theorem table2_real :
    let ιHockey := TragedyIndex.tragedyIndex (R := Real) .Low .Low .Low .Low .Medium
    let ιPubGood := TragedyIndex.tragedyIndex (R := Real) .Medium .Low .Low .Medium .Medium
    let ιCommons := TragedyIndex.tragedyIndex (R := Real) .Medium .Medium .Medium .Medium .Medium
    let ιDebris := TragedyIndex.tragedyIndex (R := Real) .Medium .Medium .Medium .Medium .High
    let ιProd := TragedyIndex.tragedyIndex (R := Real) .High .Medium .Medium .Medium .High
    let ιAntib := TragedyIndex.tragedyIndex (R := Real) .Extreme .Medium .Medium .Medium .High
    let ιSec := TragedyIndex.tragedyIndex (R := Real) .Low .Extreme .High .Extreme .High
    let ιBank := TragedyIndex.tragedyIndex (R := Real) .Extreme .High .High .Medium .High
    let ιClim := TragedyIndex.tragedyIndex (R := Real) .High .High .Medium .Extreme .High
    let ιCurAI := TragedyIndex.tragedyIndex (R := Real) .High .High .High .High .Extreme
    let ιAI := TragedyIndex.tragedyIndex (R := Real) .High .High .Extreme .Extreme .Extreme
    ((16 : Real) - 1 / 2 ≤ ιHockey ∧ ιHockey < 16 + 1 / 2) ∧
    ((40 : Real) - 1 / 2 ≤ ιPubGood ∧ ιPubGood < 40 + 1 / 2) ∧
    (ιCommons = 100) ∧
    ((158 : Real) - 1 / 2 ≤ ιDebris ∧ ιDebris < 158 + 1 / 2) ∧
    ((251 : Real) - 1 / 2 ≤ ιProd ∧ ιProd < 251 + 1 / 2) ∧
    ((398 : Real) - 1 / 2 ≤ ιAntib ∧ ιAntib < 398 + 1 / 2) ∧
    (ιSec = 1000 ∧ ιBank = 1000 ∧ ιClim = 1000) ∧
    ((1585 : Real) - 1 / 2 ≤ ιCurAI ∧ ιCurAI < 1585 + 1 / 2) ∧
    ((3981 : Real) - 1 / 2 ≤ ιAI ∧ ιAI < 3981 + 1 / 2) ∧
    (ιHockey < ιPubGood ∧ ιPubGood < ιCommons ∧ ιCommons < ιDebris ∧
     ιDebris < ιProd ∧ ιProd < ιAntib ∧ ιAntib < ιSec ∧
     ιSec < ιCurAI ∧ ιCurAI < ιAI) :=
  TragedyIndex.table2_all_values_and_ranking (R := Real)

end RealWitnesses

/-! ### Axiom Verification for Every Top-Level Theorem -/

-- Concrete CompleteOrderedField Real
#print axioms Real.exists_lub

-- Theorem 7 (thm:main): The Tragedy Conditions and the Stage Game
#print axioms thm_main_a_allD
#print axioms thm_main_a_allC
#print axioms thm_main_b
#print axioms thm_main_c
#print axioms thm_main_d
#print axioms thm_main_d_iff

-- Supporting Stage-Game Theorems (Sections 3.2, 3.8, and 5)
#print axioms condC2Weak_implies_defectorFloor
#print axioms level1_iff
#print axioms symm_two_player_pd_iff
#print axioms poa_counterexample
#print axioms poa_mixed_certificate
#print axioms fraction_lost_eq
#print axioms symmetric_welfare_ratio
#print axioms three_player_uniform_not_C3

-- Section 3.6 & Table 2: Tragedy Index (existence of 5th roots + all arithmetic)
#print axioms TragedyIndex.exists_unique_fifth_root
#print axioms TragedyIndex.product_of_intensities
#print axioms TragedyIndex.absent_gives_zero
#print axioms TragedyIndex.index_order_iff
#print axioms TragedyIndex.table2_exact
#print axioms TragedyIndex.one_grade_up
#print axioms TragedyIndex.ai_vs_next_highest
#print axioms TragedyIndex.one_extreme_four_low
#print axioms TragedyIndex.table2_all_values_and_ranking
#print axioms table2_real

-- Proposition 8 (prop:trigger): Full Textbook PPE & SPE + Harsher Punishments + Real Witnesses
#print axioms pub_osdp
#print axioms prop_trigger_i
#print axioms prop_trigger_i_tau
#print axioms trigger_ineq_tau_iff
#print axioms prop_trigger_ii
#print axioms prop_trigger_iii
#print axioms grim_isSPE_iff
#print axioms larger_surplus_easier
#print axioms tau_below_one_not_enough
#print axioms harsher_punishment_sustains_cooperation
#print axioms harsher_punishment_real
#print axioms repeated_game_witnesses_real

-- Proposition 9 (prop:dominance) & output-cost generalization
#print axioms ProductivityModel.prop_dominance_i
#print axioms ProductivityModel.prop_dominance_ii
#print axioms ProductivityModel.prop_dominance_ii_withCost
#print axioms ProductivityModel.prop_dominance_iii
#print axioms ProductivityModel.prop_dominance_iii_withCost
#print axioms ProductivityModel.prop_dominance_iv_endpoints
#print axioms ProductivityModel.prop_dominance_iv_le_half
#print axioms ProductivityModel.prop_dominance_iv_gt_half
#print axioms ProductivityModel.productivity_minmax_ge_P

-- Example 10 (ex:two-firm), Failure of (E), and Boundary Witness
#print axioms example_two_firm
#print axioms failure_of_E_not_dominant_C
#print axioms boundary_weak_E_not_unique

-- Corollary 11 (cor:equal-productivity)
#print axioms ProductivityModel.cor_equal_productivity
#print axioms ProductivityModel.cor_equal_productivity_max

-- Section 4.2: Temptation Ratio, Convergence, & Numerical Illustrations
#print axioms ProductivityModel.temptation_ratio_identical
#print axioms ProductivityModel.temptation_ratio_properties
#print axioms temptation_ratio_converges
#print axioms numerical_illustrations

-- Proposition 12 (prop:pareto-productivity) & Section 4.3.4 monotonicity + convergence in α
#print axioms ProductivityModel.prop_pareto_productivity
#print axioms ProductivityModel.prop_pareto_firms_withCost
#print axioms ProductivityModel.restraint_gain_mono_alpha
#print axioms restraint_gain_converges_alpha

end Tragedy
