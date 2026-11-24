import Tragedy.OrderedField
import Tragedy.StageGame
import Tragedy.RepeatedGame

/-!
# Productivity Competition Model: Propositions 9 & 12, Example 10, Corollary 11,
  Output-Cost Generalization, and Temptation Ratio

Formalizes every theoretical result in Section 4 of the paper:
- **Proposition 9 (`prop:dominance`)**:
  - (i) Defection yields strictly higher market share against every rival profile.
  - (ii) Universal expansion `s^D` is a Nash equilibrium iff Condition `(E)` holds for every firm.
  - (iii) `s^D` is the unique Nash equilibrium (in pure or mixed strategies) iff `(E)` holds strictly
    for every firm.
  - (iv) Strict dominance characterization for `σ_i ≤ 1/2` (strict `(E)`) and `σ_i > 1/2`
    (the strictly stronger displayed inequality).
- **Output-cost generalization (Section 4.2)**: With constant unit output cost `m ≥ 0`,
  all equilibrium/dominance conditions and firm cooperative surplus keep their exact form
  with `c * H_i` replaced by `c * H_i + α * m * Q_i`.
- **Example 10 (`ex:two-firm`)**: Concrete 2-firm market `(Q=(3,1), H=(1,1/2), α=2, r=100, c=25)`
  exhibiting unique Pareto-dominated equilibrium `s^D` without dominance for Firm 1.
- **Corollary 11 (`cor:equal-productivity`)**: Equal output per hour iff `κ < 1` and
  `σ_i < α*(1 - κ)/(α*(1 - κ) + κ)` for every firm; plus numerical checks for `κ = 0.2` (`6/7`)
  and `κ = 0.8` (`3/11`).
- **Temptation Ratio in the Model (Section 4.2)**: For identical firms,
  `τ = α*(n - 1)/(κ*(α + n - 1)) - 1`, monotone increasing in `n` toward `α/κ - 1`,
  linking to Proposition 8 (including the minmax condition `U_{F,i}(D, s_{-i}) ≥ P_i`),
  and numerical check `(n=10, α=3/2, κ=1/5) ↦ τ = 38/7, δ ≥ 38/45`.
- **Proposition 12 (`prop:pareto-productivity`)**: Strict Pareto dominance of `s^C` over `s^D`
  for both firms and workers, plus strict monotonicity of restraint gains in `α` (Section 4.3.4).
-/

namespace Tragedy
open OrderedField CompleteOrderedField

/-- Parameters of the `n`-firm productivity competition model (Section 4.2). -/
structure ProductivityModel (n : Nat) (R : Type) [OrderedField R] where
  hn : 2 ≤ n
  Q : Fin n → R
  H : Fin n → R
  α : R
  r : R
  c : R
  hQ : ∀ i, 0 < Q i
  hH : ∀ i, 0 < H i
  hα : 1 < α
  hr : 0 < r
  hc : 0 < c

namespace ProductivityModel
section Core
variable {n : Nat} {R : Type} [OrderedField R] (M : ProductivityModel n R)

theorem α_pos : 0 < M.α := lt_trans zero_lt_one M.hα
theorem α_sub_one_pos : 0 < M.α - 1 := sub_pos.mpr M.hα

/-- Firm `i`'s output under action `a`: `Q_i` if `C`, `α * Q_i` if `D`. -/
def firmOutput (i : Fin n) : Action → R
  | .C => M.Q i
  | .D => M.α * M.Q i

/-- Firm `i`'s working hours under action `a`: `H_i / α` if `C`, `H_i` if `D`. -/
def firmHours (i : Fin n) : Action → R
  | .C => M.H i / M.α
  | .D => M.H i

theorem firmOutput_pos (i : Fin n) (a : Action) : 0 < M.firmOutput i a := by
  cases a
  · exact M.hQ i
  · exact mul_pos M.α_pos (M.hQ i)

/-- Total rivals' output `Q_{-i}(s_{-i})`. -/
def rivalsOutput (i : Fin n) (s : Profile n) : R :=
  finSumOther (fun j => M.firmOutput j (s j)) i

/-- Baseline rivals' output `Q^C_{-i} = ∑_{j ≠ i} Q_j`. -/
def rivalsBaseOutput (i : Fin n) : R :=
  finSumOther M.Q i

/-- Total baseline industry output `∑_j Q_j`. -/
def totalBaseOutput : R := finSum M.Q

/-- Baseline market share `σ_i = Q_i / ∑_j Q_j`. -/
def share (i : Fin n) : R := M.Q i / M.totalBaseOutput

include M in
theorem exists_other (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  have hn := M.hn
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
    have := congrArg Fin.val heq; simp at this; omega
  · refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
    have := congrArg Fin.val heq; simp at this; omega

theorem rivalsBaseOutput_pos (i : Fin n) : 0 < M.rivalsBaseOutput i := by
  obtain ⟨j, hji⟩ := M.exists_other i
  exact finSumOther_pos i j hji (fun k => le_of_lt (M.hQ k)) (M.hQ j)

theorem totalBaseOutput_pos : 0 < M.totalBaseOutput := by
  have i0 : Fin n := ⟨0, by have := M.hn; omega⟩
  exact finSum_pos_of_pos i0 (fun k => le_of_lt (M.hQ k)) (M.hQ i0)

theorem rivalsOutput_pos (i : Fin n) (s : Profile n) : 0 < M.rivalsOutput i s := by
  obtain ⟨j, hji⟩ := M.exists_other i
  exact finSumOther_pos i j hji (fun k => le_of_lt (M.firmOutput_pos k (s k)))
    (M.firmOutput_pos j (s j))

theorem rivalsOutput_update_same (i : Fin n) (s : Profile n) (a : Action) :
    M.rivalsOutput i (update s i a) = M.rivalsOutput i s := by
  unfold rivalsOutput finSumOther
  apply finSum_congr; intro j
  by_cases hji : j = i
  · simp [hji]
  · simp [hji, update_other s hji a]

theorem rivalsOutput_bounds (i : Fin n) (s : Profile n) :
    M.rivalsBaseOutput i ≤ M.rivalsOutput i s ∧
    M.rivalsOutput i s ≤ M.α * M.rivalsBaseOutput i := by
  constructor
  · unfold rivalsBaseOutput rivalsOutput
    apply finSumOther_le i; intro j _
    cases s j
    · exact le_refl' (M.Q j)
    · have h1 := mul_le_mul_of_nonneg_right (le_of_lt M.hα) (le_of_lt (M.hQ j))
      rw [one_mul'] at h1; exact h1
  · unfold rivalsBaseOutput rivalsOutput
    rw [← finSumOther_smul]
    apply finSumOther_le i; intro j _
    cases s j
    · have h1 := mul_le_mul_of_nonneg_right (le_of_lt M.hα) (le_of_lt (M.hQ j))
      rw [one_mul'] at h1; exact h1
    · exact le_refl' (M.α * M.Q j)

theorem rivalsOutput_allC (i : Fin n) : M.rivalsOutput i (allC n) = M.rivalsBaseOutput i := rfl

theorem rivalsOutput_allD (i : Fin n) :
    M.rivalsOutput i (allD n) = M.α * M.rivalsBaseOutput i := by
  unfold rivalsOutput rivalsBaseOutput
  rw [← finSumOther_smul]; rfl

theorem share_pos (i : Fin n) : 0 < M.share i :=
  div_pos (M.hQ i) M.totalBaseOutput_pos

theorem one_sub_share (i : Fin n) : 1 - M.share i = M.rivalsBaseOutput i / M.totalBaseOutput := by
  unfold share totalBaseOutput rivalsBaseOutput
  have hTne : finSum M.Q ≠ 0 := ne_of_gt M.totalBaseOutput_pos
  apply mul_right_cancel hTne
  rw [sub_mul, one_mul', mul_div_cancel hTne, mul_div_cancel hTne]
  have hsplit := finSum_eq_self_add_other M.Q i
  apply add_left_cancel (a := M.Q i)
  rw [← hsplit, add_comm' (M.Q i), sub_add_cancel]

theorem share_lt_one (i : Fin n) : M.share i < 1 := by
  rw [← sub_pos, M.one_sub_share]
  exact div_pos (M.rivalsBaseOutput_pos i) M.totalBaseOutput_pos

theorem share_sum_eq_one : finSum M.share = 1 := by
  unfold share
  have hTne : M.totalBaseOutput ≠ 0 := ne_of_gt M.totalBaseOutput_pos
  apply mul_right_cancel hTne
  rw [one_mul', mul_comm' (finSum _), ← finSum_smul]
  have heq : finSum (fun i => M.totalBaseOutput * (M.Q i / M.totalBaseOutput)) = M.totalBaseOutput := by
    unfold totalBaseOutput
    exact finSum_congr (fun i => div_mul_cancel hTne)
  exact heq

/-- At most one firm can have market share strictly greater than `1/2`. -/
theorem at_most_one_gt_half {i j : Fin n} (hij : i ≠ j) (hi : (1 : R) / 2 < M.share i) :
    M.share j ≤ 1 / 2 := by
  have hsum : M.share i + M.share j ≤ finSum M.share := by
    rw [finSum_eq_self_add_other M.share i]
    apply add_le_add_left'
    unfold finSumOther
    rw [finSum_eq_self_add_other _ j]
    simp only [hij.symm, ↓reduceIte]
    have hrest : 0 ≤ finSumOther (fun k => if k = i then 0 else M.share k) j := by
      unfold finSumOther
      apply finSum_nonneg; intro k; split
      · exact le_refl' 0
      · dsimp only; split
        · exact le_refl' 0
        · exact le_of_lt (M.share_pos k)
    have := add_le_add_left' hrest (M.share j); rw [add_zero] at this; exact this
  rw [M.share_sum_eq_one] at hsum
  apply Classical.byContradiction; intro hnot
  have hj : (1 : R) / 2 < M.share j := lt_of_not_le hnot
  have hgt : (1 : R) < M.share i + M.share j := by
    rw [← add_halves (1 : R)]; exact add_lt_add hi hj
  exact not_le_of_lt hgt hsum

theorem share_le_half_iff (i : Fin n) :
    M.share i ≤ 1 / 2 ↔ M.Q i ≤ M.rivalsBaseOutput i := by
  have hT : 0 < M.totalBaseOutput := M.totalBaseOutput_pos
  have hsplit : M.totalBaseOutput = M.Q i + M.rivalsBaseOutput i :=
    finSum_eq_self_add_other M.Q i
  unfold share
  rw [div_le_iff hT, div_mul_eq_mul_div, one_mul',
      le_div_iff two_pos, mul_comm' (M.Q i) 2, two_eq_one_add_one, right_distrib, one_mul',
      hsplit]
  constructor
  · intro h; exact le_of_add_le_add_left h
  · intro h; exact add_le_add_left' h (M.Q i)

/-- Market share of firm `i` at profile `s`. -/
def marketShare (i : Fin n) (s : Profile n) : R :=
  M.firmOutput i (s i) / (M.firmOutput i (s i) + M.rivalsOutput i s)

/-- Firm `i`'s utility `U_{F,i}(s)` with optional constant unit output cost `m ≥ 0`. -/
def firmUtilityWithCost (m : R) (i : Fin n) (s : Profile n) : R :=
  M.r * M.marketShare i s - M.c * M.firmHours i (s i) - m * M.firmOutput i (s i)

/-- Baseline firm utility (`m = 0`), as in Section 4.2. -/
def firmUtility (i : Fin n) (s : Profile n) : R :=
  M.r * M.marketShare i s - M.c * M.firmHours i (s i)

theorem firmUtilityWithCost_zero (i : Fin n) (s : Profile n) :
    M.firmUtilityWithCost 0 i s = M.firmUtility i s := by
  unfold firmUtilityWithCost firmUtility; rw [zero_mul, sub_zero]

/-- Stage game played by the `n` firms (baseline `m = 0`). -/
def firmGame : StageGame n R := ⟨M.firmUtility⟩

/-- Stage game played by the `n` firms with constant unit output cost `m`. -/
def firmGameWithCost (m : R) : StageGame n R := ⟨M.firmUtilityWithCost m⟩

/-- Auxiliary function `f_i(x) = x / ((α Q_i + x)(Q_i + x))` from the proof of Proposition 9. -/
def shareGainKernel (i : Fin n) (x : R) : R :=
  x / ((M.α * M.Q i + x) * (M.Q i + x))

/-- Exact closed form of the gain from defecting (for general unit output cost `m`). -/
theorem gain_formula_withCost (m : R) (i : Fin n) (s : Profile n) :
    gain (M.firmGameWithCost m) i s =
      (M.α - 1) * (M.r * M.Q i * M.shareGainKernel i (M.rivalsOutput i s) -
                   (M.c * M.H i + M.α * m * M.Q i) / M.α) := by
  unfold gain firmGameWithCost firmUtilityWithCost marketShare firmOutput firmHours shareGainKernel
  dsimp only
  rw [update_same, update_same, M.rivalsOutput_update_same, M.rivalsOutput_update_same]
  dsimp only
  let x := M.rivalsOutput i s
  have hx : 0 < x := M.rivalsOutput_pos i s
  have hQ : 0 < M.Q i := M.hQ i
  have hα : 0 < M.α := M.α_pos
  have hd1 : 0 < M.α * M.Q i + x := add_pos (mul_pos hα hQ) hx
  have hd2 : 0 < M.Q i + x := add_pos hQ hx
  -- Step 1: market share difference
  have hshare : (M.α * M.Q i) / (M.α * M.Q i + x) - M.Q i / (M.Q i + x) =
      (M.α - 1) * (M.Q i * (x / ((M.α * M.Q i + x) * (M.Q i + x)))) := by
    rw [div_sub_div (ne_of_gt hd1) (ne_of_gt hd2)]
    rw [← mul_div_assoc (M.Q i), ← mul_div_assoc (M.α - 1)]
    congr 1
    rw [left_distrib' (M.α * M.Q i), left_distrib' (M.Q i), mul_assoc' M.α (M.Q i) (M.Q i),
        mul_comm' (M.Q i) (M.α * M.Q i), mul_assoc' M.α (M.Q i) (M.Q i)]
    -- Cancel α*Q_i*Q_i
    have hcancel : (M.α * (M.Q i * M.Q i) + M.α * M.Q i * x) -
        (M.α * (M.Q i * M.Q i) + M.Q i * x) = (M.α - 1) * (M.Q i * x) := by
      rw [sub_eq_add_neg, neg_add_rev, add_add_add_comm, add_neg, zero_add',
          ← sub_eq_add_neg, mul_assoc' M.α (M.Q i) x, sub_mul M.α 1 (M.Q i * x), one_mul']
    rw [hcancel]
  -- Step 2: cost difference
  have hcost : M.c * M.H i - M.c * (M.H i / M.α) + (m * (M.α * M.Q i) - m * M.Q i) =
      (M.α - 1) * ((M.c * M.H i + M.α * m * M.Q i) / M.α) := by
    apply mul_right_cancel (ne_of_gt hα)
    rw [mul_assoc', mul_div_cancel (ne_of_gt hα)]
    rw [right_distrib, sub_mul, sub_mul, mul_assoc' M.c (M.H i / M.α),
        mul_div_cancel (ne_of_gt hα)]
    rw [sub_mul M.α 1 (M.c * M.H i + M.α * m * M.Q i), one_mul',
        left_distrib' M.α]
    -- Rearrange: (c*H*α - c*H) + (m*(α*Q)*α - m*Q*α) = (α*(c*H) + α*(α*m*Q)) - (c*H + α*m*Q)
    have h1 : M.c * M.H i * M.α = M.α * (M.c * M.H i) := mul_comm' _ _
    have h2 : m * (M.α * M.Q i) * M.α = M.α * (M.α * m * M.Q i) := by
      rw [mul_comm' m (M.α * M.Q i), mul_assoc' M.α (M.Q i) m, mul_comm' (M.Q i) m,
          ← mul_assoc' M.α m (M.Q i), mul_comm' _ M.α]
    have h3 : m * M.Q i * M.α = M.α * m * M.Q i := by
      rw [mul_comm' _ M.α, ← mul_assoc']
    rw [h1, h2, h3, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev]
    exact add_add_add_comm _ _ _ _
  -- Combine Step 1 and Step 2
  have hcombine :
      (M.r * (M.α * M.Q i / (M.α * M.Q i + x)) - M.c * M.H i - m * (M.α * M.Q i)) -
      (M.r * (M.Q i / (M.Q i + x)) - M.c * (M.H i / M.α) - m * M.Q i) =
      M.r * ((M.α * M.Q i) / (M.α * M.Q i + x) - M.Q i / (M.Q i + x)) -
      (M.c * M.H i - M.c * (M.H i / M.α) + (m * (M.α * M.Q i) - m * M.Q i)) := by
    rw [mul_sub M.r]
    repeat rw [sub_eq_add_neg]
    repeat rw [neg_add_rev]
    repeat rw [neg_neg]
    -- Group R-terms, c-terms, m-terms
    let rD := M.r * (M.α * M.Q i / (M.α * M.Q i + x))
    let rC := M.r * (M.Q i / (M.Q i + x))
    let cD := M.c * M.H i
    let cC := M.c * (M.H i / M.α)
    let mD := m * (M.α * M.Q i)
    let mC := m * M.Q i
    change ((rD + -cD) + -mD) + ((-rC + cC) + mC) =
      (rD + -rC) + ((-cD + cC) + (-mD + mC))
    calc
      ((rD + -cD) + -mD) + ((-rC + cC) + mC)
        = ((rD + -cD) + (-rC + cC)) + (-mD + mC) := add_add_add_comm _ _ _ _
      _ = ((rD + -rC) + (-cD + cC)) + (-mD + mC) := by rw [add_add_add_comm rD (-cD) (-rC) cC]
      _ = (rD + -rC) + ((-cD + cC) + (-mD + mC)) := add_assoc' _ _ _
  rw [hcombine, hshare, hcost, ← mul_assoc' M.r (M.α - 1), mul_comm' M.r (M.α - 1),
      mul_assoc' (M.α - 1) M.r, ← mul_assoc' M.r (M.Q i), ← mul_sub]

theorem gain_formula (i : Fin n) (s : Profile n) :
    gain M.firmGame i s =
      (M.α - 1) * (M.r * M.Q i * M.shareGainKernel i (M.rivalsOutput i s) - M.c * M.H i / M.α) := by
  have h := M.gain_formula_withCost 0 i s
  have heq : gain (M.firmGameWithCost 0) i s = gain M.firmGame i s := by
    unfold gain firmGameWithCost firmGame; dsimp only
    rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero]
  rw [heq, mul_zero, zero_mul, add_zero] at h
  exact h

/-- Right-hand side of Condition `(E)` in Proposition 9(ii). -/
def rhsE (i : Fin n) : R :=
  M.r * M.α * M.share i * (1 - M.share i) / (M.share i + M.α * (1 - M.share i))

/-- Right-hand side of the dominance condition for `σ_i > 1/2` in Proposition 9(iv). -/
def rhsDom (i : Fin n) : R :=
  M.r * M.α * M.share i * (1 - M.share i) / (M.α * M.share i + (1 - M.share i))

theorem kernel_at_allD (i : Fin n) :
    M.r * M.Q i * M.shareGainKernel i (M.α * M.rivalsBaseOutput i) = M.rhsE i / M.α := by
  unfold shareGainKernel rhsE
  have hT : 0 < M.totalBaseOutput := M.totalBaseOutput_pos
  have hTne : M.totalBaseOutput ≠ 0 := ne_of_gt hT
  have hαne : M.α ≠ 0 := ne_of_gt M.α_pos
  have hQ : M.Q i = M.share i * M.totalBaseOutput := by
    unfold share; exact (mul_div_cancel hTne).symm
  have hB : M.rivalsBaseOutput i = (1 - M.share i) * M.totalBaseOutput := by
    rw [M.one_sub_share]; exact (mul_div_cancel hTne).symm
  have hden1 : M.α * M.Q i + M.α * M.rivalsBaseOutput i = M.α * M.totalBaseOutput := by
    rw [← left_distrib']; unfold rivalsBaseOutput totalBaseOutput
    rw [← finSum_eq_self_add_other M.Q i]
  have hden2 : M.Q i + M.α * M.rivalsBaseOutput i =
      (M.share i + M.α * (1 - M.share i)) * M.totalBaseOutput := by
    rw [hQ, hB, right_distrib, ← mul_assoc' M.α (1 - M.share i)]
  have hsd_pos : 0 < M.share i + M.α * (1 - M.share i) :=
    add_pos (M.share_pos i) (mul_pos M.α_pos (sub_pos.mpr (M.share_lt_one i)))
  have hden_pos : 0 < (M.α * M.Q i + M.α * M.rivalsBaseOutput i) *
      (M.Q i + M.α * M.rivalsBaseOutput i) :=
    mul_pos (by rw [hden1]; exact mul_pos M.α_pos hT) (by rw [hden2]; exact mul_pos hsd_pos hT)
  rw [← mul_div_assoc (M.r * M.Q i), div_div _ _ _ (ne_of_gt hsd_pos) hαne,
      div_eq_div_iff (ne_of_gt hden_pos) (mul_ne_zero (ne_of_gt hsd_pos) hαne)]
  rw [hden1, hden2, hQ, hB]
  -- Both sides equal r * α * σ * (1 - σ) * T^2 * (σ + α*(1 - σ)) * α
  let σ := M.share i
  let T := M.totalBaseOutput
  change M.r * (σ * T) * (M.α * ((1 - σ) * T)) * ((σ + M.α * (1 - σ)) * M.α) =
    M.r * M.α * σ * (1 - σ) * (M.α * T * ((σ + M.α * (1 - σ)) * T))
  -- Normalize both products to `M.r * M.α * M.α * σ * (1 - σ) * T * T * (σ + M.α * (1 - σ))`
  let s := σ + M.α * (1 - σ)
  have hL : M.r * (σ * T) * (M.α * ((1 - σ) * T)) * (s * M.α) =
      ((((((M.r * M.α) * M.α) * σ) * (1 - σ)) * T) * T) * s := by
    calc
      M.r * (σ * T) * (M.α * ((1 - σ) * T)) * (s * M.α)
        = (M.r * σ * T) * (M.α * (1 - σ) * T) * (M.α * s) := by
          rw [← mul_assoc' M.r σ T, ← mul_assoc' M.α (1 - σ) T, mul_comm' s M.α]
      _ = ((M.r * M.α) * σ * (1 - σ) * (T * T)) * (M.α * s) := by
          congr 1
          calc
            (M.r * σ * T) * (M.α * (1 - σ) * T)
              = (M.r * σ) * (T * (M.α * (1 - σ) * T)) := mul_assoc' _ _ _
            _ = (M.r * σ) * ((M.α * (1 - σ)) * (T * T)) := by
                congr 1; rw [← mul_assoc' T, mul_comm' T (M.α * (1 - σ)), mul_assoc']
            _ = ((M.r * σ) * (M.α * (1 - σ))) * (T * T) := (mul_assoc' _ _ _).symm
            _ = (M.r * M.α * σ * (1 - σ)) * (T * T) := by
                congr 1
                rw [mul_assoc' M.r σ, ← mul_assoc' σ M.α, mul_comm' σ M.α,
                    mul_assoc' M.α σ, ← mul_assoc' M.r M.α, ← mul_assoc' (M.r * M.α) σ]
      _ = ((((((M.r * M.α) * M.α) * σ) * (1 - σ)) * T) * T) * s := by
          rw [← mul_assoc' ((M.r * M.α) * σ * (1 - σ) * (T * T)) M.α s]
          congr 1
          rw [mul_assoc' ((M.r * M.α) * σ * (1 - σ)) (T * T) M.α, mul_comm' (T * T) M.α,
              ← mul_assoc' ((M.r * M.α) * σ * (1 - σ)) M.α (T * T),
              mul_assoc' (M.r * M.α) σ (1 - σ), mul_assoc' (M.r * M.α) (σ * (1 - σ)) M.α,
              mul_comm' (σ * (1 - σ)) M.α, ← mul_assoc' (M.r * M.α) M.α (σ * (1 - σ)),
              ← mul_assoc' (M.r * M.α * M.α) σ (1 - σ), ← mul_assoc' _ T T]
  have hR : M.r * M.α * σ * (1 - σ) * (M.α * T * (s * T)) =
      ((((((M.r * M.α) * M.α) * σ) * (1 - σ)) * T) * T) * s := by
    calc
      M.r * M.α * σ * (1 - σ) * (M.α * T * (s * T))
        = (M.r * M.α * σ * (1 - σ)) * (M.α * ((T * T) * s)) := by
          congr 1
          rw [mul_assoc' M.α T (s * T), ← mul_assoc' T s T, mul_comm' T s, mul_assoc' s T T,
              mul_comm' s (T * T)]
      _ = ((M.r * M.α * σ * (1 - σ)) * M.α) * ((T * T) * s) := (mul_assoc' _ _ _).symm
      _ = (((M.r * M.α) * M.α) * σ * (1 - σ)) * (T * T) * s := by
          rw [← mul_assoc' ((M.r * M.α * σ * (1 - σ)) * M.α) (T * T) s]
          congr 2
          rw [mul_assoc' (M.r * M.α) σ (1 - σ), mul_assoc' (M.r * M.α) (σ * (1 - σ)) M.α,
              mul_comm' (σ * (1 - σ)) M.α, ← mul_assoc' (M.r * M.α) M.α,
              ← mul_assoc' (M.r * M.α * M.α) σ (1 - σ)]
      _ = ((((((M.r * M.α) * M.α) * σ) * (1 - σ)) * T) * T) * s := by
          rw [← mul_assoc' (((M.r * M.α) * M.α) * σ * (1 - σ)) T T]
  rw [hL, hR]

theorem kernel_at_allC (i : Fin n) :
    M.r * M.Q i * M.shareGainKernel i (M.rivalsBaseOutput i) = M.rhsDom i / M.α := by
  unfold shareGainKernel rhsDom
  have hT : 0 < M.totalBaseOutput := M.totalBaseOutput_pos
  have hTne : M.totalBaseOutput ≠ 0 := ne_of_gt hT
  have hαne : M.α ≠ 0 := ne_of_gt M.α_pos
  have hQ : M.Q i = M.share i * M.totalBaseOutput := by
    unfold share; exact (mul_div_cancel hTne).symm
  have hB : M.rivalsBaseOutput i = (1 - M.share i) * M.totalBaseOutput := by
    rw [M.one_sub_share]; exact (mul_div_cancel hTne).symm
  have hden2 : M.Q i + M.rivalsBaseOutput i = M.totalBaseOutput :=
    (finSum_eq_self_add_other M.Q i).symm
  have hden1 : M.α * M.Q i + M.rivalsBaseOutput i =
      (M.α * M.share i + (1 - M.share i)) * M.totalBaseOutput := by
    rw [hQ, hB, right_distrib, ← mul_assoc' M.α (M.share i)]
  have hsd_pos : 0 < M.α * M.share i + (1 - M.share i) :=
    add_pos (mul_pos M.α_pos (M.share_pos i)) (sub_pos.mpr (M.share_lt_one i))
  have hden_pos : 0 < (M.α * M.Q i + M.rivalsBaseOutput i) * (M.Q i + M.rivalsBaseOutput i) :=
    mul_pos (by rw [hden1]; exact mul_pos hsd_pos hT) (by rw [hden2]; exact hT)
  rw [← mul_div_assoc (M.r * M.Q i), div_div _ _ _ (ne_of_gt hsd_pos) hαne,
      div_eq_div_iff (ne_of_gt hden_pos) (mul_ne_zero (ne_of_gt hsd_pos) hαne)]
  rw [hden1, hden2, hQ, hB]
  let σ := M.share i
  let T := M.totalBaseOutput
  let s := M.α * σ + (1 - σ)
  change M.r * (σ * T) * ((1 - σ) * T) * (s * M.α) =
    M.r * M.α * σ * (1 - σ) * (s * T * T)
  have hL : M.r * (σ * T) * ((1 - σ) * T) * (s * M.α) =
      (((((M.r * M.α) * σ) * (1 - σ)) * T) * T) * s := by
    calc
      M.r * (σ * T) * ((1 - σ) * T) * (s * M.α)
        = (M.r * σ * (1 - σ) * (T * T)) * (M.α * s) := by
          rw [mul_comm' s M.α]; congr 1
          rw [← mul_assoc' M.r σ T, mul_assoc' (M.r * σ) T ((1 - σ) * T),
              ← mul_assoc' T (1 - σ) T, mul_comm' T (1 - σ), mul_assoc' (1 - σ) T T,
              ← mul_assoc' (M.r * σ) (1 - σ) (T * T)]
      _ = ((M.r * σ * (1 - σ) * (T * T)) * M.α) * s := (mul_assoc' _ _ _).symm
      _ = (((((M.r * M.α) * σ) * (1 - σ)) * T) * T) * s := by
          congr 1
          rw [mul_assoc' (M.r * σ * (1 - σ)) (T * T) M.α, mul_comm' (T * T) M.α,
              ← mul_assoc' (M.r * σ * (1 - σ)) M.α (T * T),
              mul_assoc' M.r σ (1 - σ), mul_assoc' M.r (σ * (1 - σ)) M.α,
              mul_comm' (σ * (1 - σ)) M.α, ← mul_assoc' M.r M.α (σ * (1 - σ)),
              ← mul_assoc' (M.r * M.α) σ (1 - σ), ← mul_assoc' _ T T]
  have hR : M.r * M.α * σ * (1 - σ) * (s * T * T) =
      (((((M.r * M.α) * σ) * (1 - σ)) * T) * T) * s := by
    rw [mul_assoc' s T T, mul_comm' s (T * T), ← mul_assoc', ← mul_assoc' _ T T]
  rw [hL, hR]

/-- Pure-algebra quasiconcavity of `shareGainKernel`: on `[a, b]` (`0 < a ≤ b`),
    `f(x)` is at least `min(f(a), f(b))` (no calculus required!). -/
theorem shareGainKernel_ge_endpoint (i : Fin n) {a b x : R}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    M.shareGainKernel i a ≤ M.shareGainKernel i x ∨
    M.shareGainKernel i b ≤ M.shareGainKernel i x := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  have hQ : 0 < M.Q i := M.hQ i
  have hα : 0 < M.α := M.α_pos
  have hda : 0 < (M.α * M.Q i + a) * (M.Q i + a) := mul_pos (add_pos (mul_pos hα hQ) ha) (add_pos hQ ha)
  have hdb : 0 < (M.α * M.Q i + b) * (M.Q i + b) := mul_pos (add_pos (mul_pos hα hQ) hb) (add_pos hQ hb)
  have hdx : 0 < (M.α * M.Q i + x) * (M.Q i + x) := mul_pos (add_pos (mul_pos hα hQ) hx) (add_pos hQ hx)
  -- Helper identity: (αQ + u)(Q + u)*v - (αQ + v)(Q + v)*u = (v - u)*(αQ^2 - u*v)
  have hdiff : ∀ u v : R,
      (M.α * M.Q i + u) * (M.Q i + u) * v - (M.α * M.Q i + v) * (M.Q i + v) * u =
      (v - u) * (M.α * M.Q i * M.Q i - u * v) := by
    intro u v
    have hexp : ∀ w : R, (M.α * M.Q i + w) * (M.Q i + w) =
        M.α * M.Q i * M.Q i + (M.α + 1) * M.Q i * w + w * w := by
      intro w
      rw [right_distrib, left_distrib', left_distrib', right_distrib (M.α) 1, one_mul',
          right_distrib (M.α * M.Q i) (M.Q i) w]
      rw [mul_comm' w (M.Q i), add_assoc', add_assoc', ← add_assoc' (M.α * M.Q i * w)]
    let K := M.α * M.Q i * M.Q i
    let L := (M.α + 1) * M.Q i
    rw [hexp u, hexp v]
    change (K + L * u + u * u) * v - (K + L * v + v * v) * u = (v - u) * (K - u * v)
    rw [right_distrib (K + L * u) (u * u) v, right_distrib K (L * u) v,
        right_distrib (K + L * v) (v * v) u, right_distrib K (L * v) u]
    have hL : L * u * v = L * v * u := by rw [mul_assoc' L u v, mul_comm' u v, ← mul_assoc']
    have hsq1 : u * u * v = u * (u * v) := mul_assoc' u u v
    have hsq2 : v * v * u = v * (u * v) := by rw [mul_assoc' v v u, mul_comm' v u]
    rw [hL, hsq1, hsq2]
    change ((K * v + L * v * u) + u * (u * v)) - ((K * u + L * v * u) + v * (u * v)) =
      (v - u) * (K - u * v)
    rw [sub_mul v u (K - u * v), mul_sub v K (u * v), mul_sub u K (u * v),
        mul_comm' v K, mul_comm' u K]
    repeat rw [sub_eq_add_neg]
    repeat rw [neg_add_rev]
    repeat rw [neg_neg]
    calc
      ((K * v + L * v * u) + u * (u * v)) + ((-(K * u) + -(L * v * u)) + -(v * (u * v)))
        = ((K * v + L * v * u) + (-(K * u) + -(L * v * u))) + (u * (u * v) + -(v * (u * v))) :=
          add_add_add_comm _ _ _ _
      _ = ((K * v + -(K * u)) + (L * v * u + -(L * v * u))) + (u * (u * v) + -(v * (u * v))) := by
          rw [add_add_add_comm (K * v) (L * v * u) (-(K * u)) (-(L * v * u))]
      _ = (K * v + -(K * u)) + (-(v * (u * v)) + u * (u * v)) := by
          rw [add_neg, add_zero, add_comm' (u * (u * v)) (-(v * (u * v)))]
      _ = (K * v + -(v * (u * v))) + (-(K * u) + u * (u * v)) :=
          add_add_add_comm (K * v) (-(K * u)) (-(v * (u * v))) (u * (u * v))
  rcases le_total' (a * x) (M.α * M.Q i * M.Q i) with hle | hge
  · left
    unfold shareGainKernel
    rw [div_le_iff hda, div_mul_eq_mul_div, le_div_iff hdx]
    rw [← sub_nonneg, mul_comm' a, mul_comm' x, hdiff a x]
    exact mul_nonneg' (sub_nonneg.mpr hax) (sub_nonneg.mpr hle)
  · right
    have hle2 : M.α * M.Q i * M.Q i ≤ b * x :=
      le_trans' hge (mul_le_mul_of_nonneg_right (le_trans' hax hxb) (le_of_lt hx))
    unfold shareGainKernel
    rw [div_le_iff hdb, div_mul_eq_mul_div, le_div_iff hdx]
    rw [← sub_nonneg, mul_comm' b, mul_comm' x]
    have hval : (M.α * M.Q i + b) * (M.Q i + b) * x - (M.α * M.Q i + x) * (M.Q i + x) * b =
        (b - x) * (b * x - M.α * M.Q i * M.Q i) := by
      have := congrArg (-·) (hdiff x b)
      rw [neg_sub, ← mul_neg, neg_sub, mul_comm' x b] at this
      exact this
    rw [hval]
    exact mul_nonneg' (sub_nonneg.mpr hxb) (sub_nonneg.mpr hle2)

/-- Comparing the two endpoints: `rhsE i ≤ rhsDom i ↔ σ_i ≤ 1/2`, and strictly for `σ_i > 1/2`. -/
theorem rhsE_le_rhsDom_iff (i : Fin n) :
    M.rhsE i ≤ M.rhsDom i ↔ M.share i ≤ 1 / 2 := by
  unfold rhsE rhsDom
  have hnum : 0 < M.r * M.α * M.share i * (1 - M.share i) :=
    mul_pos (mul_pos (mul_pos M.hr M.α_pos) (M.share_pos i)) (sub_pos.mpr (M.share_lt_one i))
  have hdE : 0 < M.share i + M.α * (1 - M.share i) :=
    add_pos (M.share_pos i) (mul_pos M.α_pos (sub_pos.mpr (M.share_lt_one i)))
  have hdD : 0 < M.α * M.share i + (1 - M.share i) :=
    add_pos (mul_pos M.α_pos (M.share_pos i)) (sub_pos.mpr (M.share_lt_one i))
  rw [div_le_iff hdE, div_mul_eq_mul_div, le_div_iff hdD]
  have hdiff : (M.share i + M.α * (1 - M.share i)) - (M.α * M.share i + (1 - M.share i)) =
      (M.α - 1) * (1 - 2 * M.share i) := by
    rw [mul_sub M.α 1 (M.share i), mul_one, mul_sub (M.α - 1) 1 (2 * M.share i), mul_one,
        sub_mul M.α 1 (2 * M.share i), one_mul', two_eq_one_add_one, right_distrib 1 1,
        one_mul', left_distrib' M.α (M.share i) (M.share i)]
    repeat rw [sub_eq_add_neg]
    repeat rw [neg_add_rev]
    repeat rw [neg_neg]
    let σ := M.share i
    change (σ + (M.α + -(M.α * σ))) + (-(M.α * σ) + (-1 + σ)) =
      (M.α + -1) + ((-(M.α * σ) + -(M.α * σ)) + (σ + σ))
    calc
      (σ + (M.α + -(M.α * σ))) + (-(M.α * σ) + (-1 + σ))
        = ((σ + M.α) + -(M.α * σ)) + ((σ + -1) + -(M.α * σ)) := by
          rw [← add_assoc' σ M.α, add_comm' (-1) σ, add_comm' (-(M.α * σ)) (σ + -1)]
      _ = ((σ + M.α) + (σ + -1)) + (-(M.α * σ) + -(M.α * σ)) := add_add_add_comm _ _ _ _
      _ = ((σ + σ) + (M.α + -1)) + (-(M.α * σ) + -(M.α * σ)) := by
          rw [add_add_add_comm σ M.α σ (-1)]
      _ = (M.α + -1) + ((-(M.α * σ) + -(M.α * σ)) + (σ + σ)) := by
          rw [add_comm' (σ + σ) (M.α + -1), add_assoc', add_comm' (σ + σ)]
  constructor
  · intro h
    have h1 := le_of_mul_le_mul_left h hnum
    have hnonneg : 0 ≤ (M.α - 1) * (1 - 2 * M.share i) := by
      rw [← hdiff]; exact sub_nonneg.mpr h1
    have h12 : 0 ≤ 1 - 2 * M.share i := by
      apply le_of_mul_le_mul_left _ M.α_sub_one_pos
      rw [mul_zero]; exact hnonneg
    have h2 : 2 * M.share i ≤ 1 := sub_nonneg.mp h12
    rw [le_div_iff two_pos, mul_comm' (M.share i) 2]; exact h2
  · intro h
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hnum)
    have h2 : 2 * M.share i ≤ 1 := by
      rw [mul_comm' 2 (M.share i)]; exact (le_div_iff two_pos).mp h
    have h12 : 0 ≤ 1 - 2 * M.share i := sub_nonneg.mpr h2
    exact sub_nonneg.mp (hdiff ▸ mul_nonneg' (le_of_lt M.α_sub_one_pos) h12)

theorem rhsDom_lt_rhsE_of_gt_half {i : Fin n} (h : (1 : R) / 2 < M.share i) :
    M.rhsDom i < M.rhsE i :=
  lt_of_not_le (fun hle => not_le_of_lt h ((M.rhsE_le_rhsDom_iff i).mp hle))

/-! ### Proposition 9 (`prop:dominance`) and Output-Cost Generalization -/

/-- **Proposition 9(i):** Against every competitor profile `s`, defection yields strictly
    higher market share than cooperation. -/
theorem prop_dominance_i (i : Fin n) (s : Profile n) :
    M.marketShare i (update s i .C) < M.marketShare i (update s i .D) := by
  unfold marketShare firmOutput
  rw [update_same, update_same, M.rivalsOutput_update_same, M.rivalsOutput_update_same]
  let x := M.rivalsOutput i s
  have hx : 0 < x := M.rivalsOutput_pos i s
  have hQ : 0 < M.Q i := M.hQ i
  have hd1 : 0 < M.Q i + x := add_pos hQ hx
  have hd2 : 0 < M.α * M.Q i + x := add_pos (mul_pos M.α_pos hQ) hx
  rw [div_lt_iff hd1, div_mul_eq_mul_div, lt_div_iff hd2]
  rw [left_distrib' (M.Q i), left_distrib' (M.α * M.Q i),
      mul_comm' (M.Q i) (M.α * M.Q i), add_comm' (M.α * M.Q i * M.Q i) (M.Q i * x),
      add_comm' (M.α * M.Q i * M.Q i) (M.α * M.Q i * x)]
  apply add_lt_add_right
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right M.hα hQ) hx
  rw [one_mul'] at h1; exact h1

/-- Generalized Condition `(E)` with unit output cost `m ≥ 0`:
    `c * H_i + α * m * Q_i ≤ rhsE i`. -/
def CondEWithCost (m : R) : Prop :=
  ∀ i, M.c * M.H i + M.α * m * M.Q i ≤ M.rhsE i

def StrictCondEWithCost (m : R) : Prop :=
  ∀ i, M.c * M.H i + M.α * m * M.Q i < M.rhsE i

/-- Baseline Condition `(E)` (`m = 0`). -/
def CondE : Prop := ∀ i, M.c * M.H i ≤ M.rhsE i
def StrictCondE : Prop := ∀ i, M.c * M.H i < M.rhsE i

theorem gain_allD_nonneg_iff (m : R) (i : Fin n) :
    0 ≤ gain (M.firmGameWithCost m) i (allD n) ↔ M.c * M.H i + M.α * m * M.Q i ≤ M.rhsE i := by
  rw [M.gain_formula_withCost, M.rivalsOutput_allD, M.kernel_at_allD]
  constructor
  · intro h
    have h1 : 0 ≤ M.rhsE i / M.α - (M.c * M.H i + M.α * m * M.Q i) / M.α := by
      apply le_of_mul_le_mul_left _ M.α_sub_one_pos
      rw [mul_zero]; exact h
    have h2 := sub_nonneg.mp h1
    rw [div_le_iff M.α_pos, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt M.α_pos)] at h2
    exact h2
  · intro h
    apply mul_nonneg' (le_of_lt M.α_sub_one_pos)
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right h (le_of_lt M.α_pos)

theorem gain_allD_pos_iff (m : R) (i : Fin n) :
    0 < gain (M.firmGameWithCost m) i (allD n) ↔ M.c * M.H i + M.α * m * M.Q i < M.rhsE i := by
  rw [M.gain_formula_withCost, M.rivalsOutput_allD, M.kernel_at_allD]
  constructor
  · intro h
    have h1 : 0 < M.rhsE i / M.α - (M.c * M.H i + M.α * m * M.Q i) / M.α := by
      apply lt_of_mul_lt_mul_left _ M.α_sub_one_pos
      rw [mul_zero]; exact h
    have h2 := sub_pos.mp h1
    rw [div_lt_iff M.α_pos, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt M.α_pos)] at h2
    exact h2
  · intro h
    apply mul_pos M.α_sub_one_pos
    rw [sub_pos, div_lt_iff M.α_pos, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt M.α_pos)]
    exact h

theorem gain_allC_pos_iff (m : R) (i : Fin n) :
    0 < gain (M.firmGameWithCost m) i (allC n) ↔ M.c * M.H i + M.α * m * M.Q i < M.rhsDom i := by
  rw [M.gain_formula_withCost, M.rivalsOutput_allC, M.kernel_at_allC]
  constructor
  · intro h
    have h1 : 0 < M.rhsDom i / M.α - (M.c * M.H i + M.α * m * M.Q i) / M.α := by
      apply lt_of_mul_lt_mul_left _ M.α_sub_one_pos
      rw [mul_zero]; exact h
    have h2 := sub_pos.mp h1
    rw [div_lt_iff M.α_pos, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt M.α_pos)] at h2
    exact h2
  · intro h
    apply mul_pos M.α_sub_one_pos
    rw [sub_pos, div_lt_iff M.α_pos, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt M.α_pos)]
    exact h

/-- **Proposition 9(ii) (with output-cost generalization):** `s^D` is a Nash equilibrium
    iff `c * H_i + α * m * Q_i ≤ rhsE i` for every firm `i`. -/
theorem prop_dominance_ii_withCost (m : R) :
    IsMixedNE (M.firmGameWithCost m) (pureMixed (allD n)) ↔ M.CondEWithCost m := by
  rw [thm_main_a_allD]
  exact ⟨fun h i => (M.gain_allD_nonneg_iff m i).mp (h i),
         fun h i => (M.gain_allD_nonneg_iff m i).mpr (h i)⟩

/-- **Proposition 9(ii) (baseline `m = 0`):** `s^D` is a Nash equilibrium iff `(E)` holds. -/
theorem prop_dominance_ii :
    IsMixedNE M.firmGame (pureMixed (allD n)) ↔ M.CondE := by
  have h := M.prop_dominance_ii_withCost 0
  have hg : M.firmGameWithCost 0 = M.firmGame := by
    unfold firmGameWithCost firmGame; congr; funext i s; exact M.firmUtilityWithCost_zero i s
  rw [hg] at h
  have hc : M.CondEWithCost 0 ↔ M.CondE := by
    unfold CondEWithCost CondE; simp [mul_zero, zero_mul, add_zero]
  exact h.trans hc

/-- **Proposition 9(iv) (with output-cost generalization):**
    Expansion is strictly dominant for firm `i` iff `g_i > 0` at both extreme profiles.
    For `σ_i ≤ 1/2` this is strict `(E)`; for `σ_i > 1/2` it is `< rhsDom i`,
    which is strictly stronger than strict `(E)`. -/
theorem prop_dominance_iv_endpoints (m : R) (i : Fin n) :
    (∀ s, 0 < gain (M.firmGameWithCost m) i s) ↔
      0 < gain (M.firmGameWithCost m) i (allC n) ∧
      0 < gain (M.firmGameWithCost m) i (allD n) := by
  constructor
  · intro h; exact ⟨h (allC n), h (allD n)⟩
  · intro ⟨hC, hD⟩ s
    have hbd := M.rivalsOutput_bounds i s
    have hker := M.shareGainKernel_ge_endpoint i (M.rivalsBaseOutput_pos i) hbd.1 hbd.2
    rw [M.gain_formula_withCost]
    rw [M.gain_formula_withCost, M.rivalsOutput_allC] at hC
    rw [M.gain_formula_withCost, M.rivalsOutput_allD] at hD
    have hscale : 0 < M.r * M.Q i := mul_pos M.hr (M.hQ i)
    rcases hker with hle | hle
    · exact lt_of_lt_of_le hC (mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left hle (le_of_lt hscale)) (le_refl' _))
        (le_of_lt M.α_sub_one_pos))
    · exact lt_of_lt_of_le hD (mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left hle (le_of_lt hscale)) (le_refl' _))
        (le_of_lt M.α_sub_one_pos))

theorem prop_dominance_iv_le_half (m : R) {i : Fin n} (hσ : M.share i ≤ 1 / 2) :
    (∀ s, 0 < gain (M.firmGameWithCost m) i s) ↔ M.c * M.H i + M.α * m * M.Q i < M.rhsE i := by
  rw [M.prop_dominance_iv_endpoints m i, M.gain_allC_pos_iff m i, M.gain_allD_pos_iff m i]
  have hED := (M.rhsE_le_rhsDom_iff i).mpr hσ
  exact ⟨fun ⟨_, hD⟩ => hD, fun hD => ⟨lt_of_lt_of_le hD hED, hD⟩⟩

theorem prop_dominance_iv_gt_half (m : R) {i : Fin n} (hσ : (1 : R) / 2 < M.share i) :
    (∀ s, 0 < gain (M.firmGameWithCost m) i s) ↔
      M.c * M.H i + M.α * m * M.Q i < M.rhsDom i := by
  rw [M.prop_dominance_iv_endpoints m i, M.gain_allC_pos_iff m i, M.gain_allD_pos_iff m i]
  have hDE := M.rhsDom_lt_rhsE_of_gt_half hσ
  exact ⟨fun ⟨hC, _⟩ => hC, fun hC => ⟨hC, lt_trans hC hDE⟩⟩

/-- Weak dominance helper for firms with `σ_i ≤ 1/2` when non-strict `(E)` holds. -/
theorem weak_dom_le_half (m : R) {i : Fin n} (hσ : M.share i ≤ 1 / 2)
    (hE : M.c * M.H i + M.α * m * M.Q i ≤ M.rhsE i) :
    ∀ s, 0 ≤ gain (M.firmGameWithCost m) i s := by
  have hD : 0 ≤ gain (M.firmGameWithCost m) i (allD n) := (M.gain_allD_nonneg_iff m i).mpr hE
  have hC : 0 ≤ gain (M.firmGameWithCost m) i (allC n) := by
    rw [M.gain_formula_withCost, M.rivalsOutput_allC, M.kernel_at_allC]
    apply mul_nonneg' (le_of_lt M.α_sub_one_pos)
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (le_trans' hE ((M.rhsE_le_rhsDom_iff i).mpr hσ))
      (le_of_lt M.α_pos)
  intro s
  have hbd := M.rivalsOutput_bounds i s
  have hker := M.shareGainKernel_ge_endpoint i (M.rivalsBaseOutput_pos i) hbd.1 hbd.2
  rw [M.gain_formula_withCost]
  rw [M.gain_formula_withCost, M.rivalsOutput_allC] at hC
  rw [M.gain_formula_withCost, M.rivalsOutput_allD] at hD
  have hscale : 0 < M.r * M.Q i := mul_pos M.hr (M.hQ i)
  rcases hker with hle | hle
  · exact le_trans' hC (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hle (le_of_lt hscale)) (le_refl' _))
      (le_of_lt M.α_sub_one_pos))
  · exact le_trans' hD (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hle (le_of_lt hscale)) (le_refl' _))
      (le_of_lt M.α_sub_one_pos))

/-- **Proposition 9(iii) (with output-cost generalization):** `s^D` is the unique Nash
    equilibrium (in pure or mixed strategies) iff `(E)` holds strictly for every firm `i`. -/
theorem prop_dominance_iii_withCost (m : R) :
    (IsMixedNE (M.firmGameWithCost m) (pureMixed (allD n)) ∧
     ∀ σ, IsMixedNE (M.firmGameWithCost m) σ → σ = pureMixed (allD n)) ↔
      M.StrictCondEWithCost m := by
  let G := M.firmGameWithCost m
  constructor
  · intro ⟨hDne, huniq⟩
    have hE : M.CondEWithCost m := (M.prop_dominance_ii_withCost m).mp hDne
    intro k
    apply Classical.byContradiction; intro hnot
    -- At least one firm has equality in (E); pick the >1/2 firm if it has equality
    have hex_eq : ∃ i, M.c * M.H i + M.α * m * M.Q i = M.rhsE i :=
      ⟨k, le_antisymm' (hE k) (not_lt_iff_le.mp hnot)⟩
    have hpick : ∃ i, M.c * M.H i + M.α * m * M.Q i = M.rhsE i ∧
        ∀ j, (1 : R) / 2 < M.share j → j ≠ i → M.c * M.H j + M.α * m * M.Q j < M.rhsE j := by
      by_cases hbig : ∃ j, (1 : R) / 2 < M.share j ∧ M.c * M.H j + M.α * m * M.Q j = M.rhsE j
      · obtain ⟨j0, hj0_gt, hj0_eq⟩ := hbig
        refine ⟨j0, hj0_eq, fun j hj_gt hne => ?_⟩
        exact absurd hj_gt (not_lt_iff_le.mpr (M.at_most_one_gt_half hne.symm hj0_gt))
      · obtain ⟨i0, hi0_eq⟩ := hex_eq
        refine ⟨i0, hi0_eq, fun j hj_gt _ => ?_⟩
        exact lt_of_le_of_ne (hE j) (fun heq => hbig ⟨j, hj_gt, heq⟩)
    obtain ⟨i, hi_eq, hbig_strict⟩ := hpick
    -- Choose ε ∈ (0, 1] so that any other firm j with σ_j > 1/2 still strictly prefers D
    have hε_exists : ∃ ε : R, 0 < ε ∧ ε ≤ 1 ∧
        ∀ j, (1 : R) / 2 < M.share j → j ≠ i →
          0 ≤ (1 - ε) * gain G j (allD n) + ε * gain G j (update (allD n) i .C) := by
      by_cases hj : ∃ j, (1 : R) / 2 < M.share j ∧ j ≠ i
      · obtain ⟨j0, hj0_gt, hj0_ne⟩ := hj
        have ha : 0 < gain G j0 (allD n) :=
          (M.gain_allD_pos_iff m j0).mpr (hbig_strict j0 hj0_gt hj0_ne)
        let b := gain G j0 (update (allD n) i .C)
        by_cases hb : 0 ≤ b
        · refine ⟨1, zero_lt_one, le_refl' 1, fun j hj_gt hj_ne => ?_⟩
          have hjeq : j = j0 := by
            apply Classical.byContradiction; intro hdiff
            exact not_le_of_lt hj_gt (M.at_most_one_gt_half (Ne.symm hdiff) hj0_gt)
          subst hjeq
          rw [sub_self, zero_mul, zero_add', one_mul']; exact hb
        · have hb_neg : b < 0 := lt_of_not_le hb
          have hab_pos : 0 < gain G j0 (allD n) - b := sub_pos.mpr (lt_trans hb_neg ha)
          let ε := gain G j0 (allD n) / (2 * (gain G j0 (allD n) - b))
          have hε_pos : 0 < ε := div_pos ha (mul_pos two_pos hab_pos)
          have hε_le : ε ≤ 1 := by
            rw [div_le_iff (mul_pos two_pos hab_pos), one_mul']
            have h1 : gain G j0 (allD n) ≤ gain G j0 (allD n) - b := by
              rw [← sub_nonneg, sub_eq_add_neg]
              have : (gain G j0 (allD n) - b) + -gain G j0 (allD n) = -b := by
                rw [sub_eq_add_neg, add_comm' (gain G j0 (allD n)), add_assoc', add_neg, add_zero]
              rw [this]; exact le_of_lt (neg_pos.mpr hb_neg)
            have h2 : gain G j0 (allD n) - b ≤ 2 * (gain G j0 (allD n) - b) := by
              rw [two_eq_one_add_one, right_distrib, one_mul']
              have := add_le_add_left' (le_of_lt hab_pos) (gain G j0 (allD n) - b)
              rw [add_zero] at this; exact this
            exact le_trans' h1 h2
          refine ⟨ε, hε_pos, hε_le, fun j hj_gt hj_ne => ?_⟩
          have hjeq : j = j0 := by
            apply Classical.byContradiction; intro hdiff
            exact not_le_of_lt hj_gt (M.at_most_one_gt_half (Ne.symm hdiff) hj0_gt)
          subst hjeq
          have hval : (1 - ε) * gain G j (allD n) + ε * b =
              gain G j (allD n) - ε * (gain G j (allD n) - b) := by
            rw [sub_mul, one_mul', mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                neg_add_rev, neg_neg, add_assoc']
          rw [hval]
          have hε_prod : ε * (gain G j (allD n) - b) = gain G j (allD n) / 2 := by
            unfold ε
            rw [← div_div _ _ _ (ne_of_gt two_pos) (ne_of_gt hab_pos),
                mul_div_cancel (ne_of_gt hab_pos)]
          rw [hε_prod]
          have hhalf : gain G j (allD n) - gain G j (allD n) / 2 = gain G j (allD n) / 2 := by
            apply add_right_cancel (c := gain G j (allD n) / 2)
            rw [sub_add_cancel, add_halves]
          rw [hhalf]; exact le_of_lt (div_pos ha two_pos)
      · refine ⟨1, zero_lt_one, le_refl' 1, fun j hj_gt hj_ne => ?_⟩
        exact absurd ⟨j, hj_gt, hj_ne⟩ hj
    obtain ⟨ε, hε_pos, hε_le, hbig_ok⟩ := hε_exists
    let σ := update (pureMixed (R := R) (allD n)) i ε
    have hσ_ne : σ ≠ pureMixed (allD n) := by
      intro heq
      have := congrFun heq i
      unfold σ at this
      rw [update_same] at this
      exact ne_of_gt hε_pos this
    have hσ_NE : IsMixedNE G σ := by
      refine ⟨isMixed_update (isMixed_pureMixed (allD n)) i (le_of_lt hε_pos) hε_le,
        fun j q hq0 hq1 => ?_⟩
      rw [← sub_nonpos, expectedPayoff_update_sub]
      by_cases hji : j = i
      · subst hji
        have heg : expectedGain G j σ = 0 := by
          unfold expectedGain σ
          rw [expect_split _ _ j, update_overwrite, update_overwrite,
              ← pureMixed_update_C, ← pureMixed_update_D, expect_pureMixed, expect_pureMixed]
          have h0 : gain G j (allD n) = 0 := by
            rw [M.gain_formula_withCost, M.rivalsOutput_allD, M.kernel_at_allD, hi_eq,
                sub_self, mul_zero]
          have hC : gain G j (update (allD n) j .C) = gain G j (allD n) := by
            unfold gain; rw [update_overwrite, update_overwrite]
          have hD : gain G j (update (allD n) j .D) = gain G j (allD n) := by
            unfold gain; rw [update_overwrite, update_overwrite]
          rw [hC, hD, h0, mul_zero, mul_zero, add_zero]
        rw [heg, mul_zero]; exact le_refl' 0
      · have hσj : σ j = 0 := by
          unfold σ; rw [update_other _ hji]; rfl
        rw [hσj]
        have h0q : 0 - q ≤ 0 := sub_nonpos.mpr hq0
        have heg : 0 ≤ expectedGain G j σ := by
          rcases le_or_gt (M.share j) (1 / 2) with hle | hgt
          · unfold expectedGain
            rw [← expect_const σ 0]
            exact expect_le (isMixed_update (isMixed_pureMixed (allD n)) i (le_of_lt hε_pos) hε_le)
              (M.weak_dom_le_half m hle (hE j))
          · unfold expectedGain σ
            have hDself : update (allD n) i .D = allD n := update_self (allD n) i
            rw [expect_split _ _ i, update_same, update_overwrite, update_overwrite,
                ← pureMixed_update_C, ← pureMixed_update_D, expect_pureMixed, expect_pureMixed,
                hDself, add_comm']
            exact hbig_ok j hgt hji
        have := mul_le_mul_of_nonpos_left heg h0q
        rw [mul_zero] at this; exact this
    exact hσ_ne (huniq σ hσ_NE)
  · intro hstrict
    have hE : M.CondEWithCost m := fun i => le_of_lt (hstrict i)
    refine ⟨(M.prop_dominance_ii_withCost m).mpr hE, fun σ ⟨hσmix, hσne⟩ => ?_⟩
    -- Step 1: Every firm with σ_i ≤ 1/2 has strictly dominant D, so plays 0 in any NE
    have hsmall : ∀ i, M.share i ≤ 1 / 2 → σ i = 0 := by
      intro i hσi
      have hdom := (M.prop_dominance_iv_le_half m hσi).mpr (hstrict i)
      apply Classical.byContradiction; intro hne0
      have hpos : 0 < σ i := lt_of_le_of_ne (hσmix i).1 (Ne.symm hne0)
      have heg : 0 < expectedGain G i σ := by
        unfold expectedGain; rw [← expect_const σ 0]
        exact expect_lt hσmix hdom
      have hdev := hσne i 0 (le_refl' 0) zero_le_one
      rw [← sub_nonpos, expectedPayoff_update_sub, sub_zero] at hdev
      exact not_le_of_lt (mul_pos hpos heg) hdev
    -- Step 2: Any firm i (including the at-most-one firm with σ_i > 1/2) faces all rivals playing 0
    funext i
    have hD0 : pureMixed (R := R) (allD n) i = 0 := rfl
    rw [hD0]
    rcases le_or_gt (M.share i) (1 / 2) with hle | hgt
    · exact hsmall i hle
    · -- All j ≠ i have σ_j ≤ 1/2, hence σ j = 0, so σ = update (pureMixed (allD n)) i (σ i)
      have hσ_eq : σ = update (pureMixed (allD n)) i (σ i) := by
        funext j
        by_cases hji : j = i
        · subst hji; rw [update_same]
        · rw [update_other _ hji]
          exact hsmall j (M.at_most_one_gt_half (Ne.symm hji) hgt)
      have heg : expectedGain G i σ = gain G i (allD n) := by
        unfold expectedGain
        rw [hσ_eq, expect_split _ _ i, update_same, update_overwrite, update_overwrite,
            ← pureMixed_update_C, ← pureMixed_update_D, expect_pureMixed, expect_pureMixed]
        have hC : gain G i (update (allD n) i .C) = gain G i (allD n) := by
          unfold gain; rw [update_overwrite, update_overwrite]
        have hD : gain G i (update (allD n) i .D) = gain G i (allD n) := by
          unfold gain; rw [update_overwrite, update_overwrite]
        rw [hC, hD, ← right_distrib, add_comm' (σ i), sub_add_cancel, one_mul']
      have hgain_pos : 0 < gain G i (allD n) := (M.gain_allD_pos_iff m i).mpr (hstrict i)
      apply Classical.byContradiction; intro hne0
      have hpos : 0 < σ i := lt_of_le_of_ne (hσmix i).1 (Ne.symm hne0)
      have hdev := hσne i 0 (le_refl' 0) zero_le_one
      rw [← sub_nonpos, expectedPayoff_update_sub, sub_zero, heg] at hdev
      exact not_le_of_lt (mul_pos hpos hgain_pos) hdev

/-- **Proposition 9(iii) (baseline `m = 0`):** `s^D` is the unique Nash equilibrium
    (in pure or mixed strategies) iff `(E)` holds strictly for every firm `i`. -/
theorem prop_dominance_iii :
    (IsMixedNE M.firmGame (pureMixed (allD n)) ∧
     ∀ σ, IsMixedNE M.firmGame σ → σ = pureMixed (allD n)) ↔ M.StrictCondE := by
  have h := M.prop_dominance_iii_withCost 0
  have hg : M.firmGameWithCost 0 = M.firmGame := by
    unfold firmGameWithCost firmGame; congr; funext i s; exact M.firmUtilityWithCost_zero i s
  rw [hg] at h
  have hc : M.StrictCondEWithCost 0 ↔ M.StrictCondE := by
    unfold StrictCondEWithCost StrictCondE; simp [mul_zero, zero_mul, add_zero]
  exact h.trans hc

/-- Minmax property holds automatically in the productivity model (`U_{F,i}(D, s_{-i}) ≥ P_i`),
    so Proposition 8(ii) and 8(iii) apply directly. -/
theorem productivity_minmax_ge_P (m : R) (i : Fin n) (s : Profile n) :
    punishPayoff (M.firmGameWithCost m) i ≤ (M.firmGameWithCost m).U i (update s i .D) := by
  unfold punishPayoff firmGameWithCost firmUtilityWithCost marketShare firmOutput firmHours
  dsimp only [allD]
  rw [update_same, M.rivalsOutput_update_same, M.rivalsOutput_allD]
  dsimp only
  apply sub_le_sub _ (le_refl' _)
  apply sub_le_sub _ (le_refl' _)
  apply mul_le_mul_of_nonneg_left _ (le_of_lt M.hr)
  have hle := (M.rivalsOutput_bounds i s).2
  have hnum : 0 < M.α * M.Q i := mul_pos M.α_pos (M.hQ i)
  have hd1 : 0 < M.α * M.Q i + M.rivalsOutput i s := add_pos hnum (M.rivalsOutput_pos i s)
  have hd2 : 0 < M.α * M.Q i + M.α * M.rivalsBaseOutput i :=
    add_pos hnum (mul_pos M.α_pos (M.rivalsBaseOutput_pos i))
  rw [div_le_iff hd2, div_mul_eq_mul_div, le_div_iff hd1]
  exact mul_le_mul_of_nonneg_left (add_le_add_left' hle _) (le_of_lt hnum)

/-! ### Proposition 12 (`prop:pareto-productivity`): Pareto-Inefficiency & Monotonicity in α -/

/-- Worker utility `U_{W,i}` parameterized by fixed `wage` and leisure valuation `β > 0`. -/
def workerUtility (wage β : R) (i : Fin n) : Action → R
  | .C => wage + β * ((M.α - 1) * M.H i / M.α)
  | .D => wage

/-- **Proposition 12 (firms, with output-cost generalization):**
    `U_{F,i}(s^C) - U_{F,i}(s^D) = (c * H_i + α * m * Q_i) * (α - 1) / α > 0` (for `m ≥ 0`). -/
theorem prop_pareto_firms_withCost {m : R} (hm : 0 ≤ m) (i : Fin n) :
    M.firmUtilityWithCost m i (allC n) - M.firmUtilityWithCost m i (allD n) =
      (M.c * M.H i + M.α * m * M.Q i) * ((M.α - 1) / M.α) ∧
    M.firmUtilityWithCost m i (allD n) < M.firmUtilityWithCost m i (allC n) := by
  -- Relative market shares are identical at s^C and s^D
  have hshare_eq : M.marketShare i (allC n) = M.marketShare i (allD n) := by
    unfold marketShare firmOutput
    dsimp only [allC, allD]
    rw [M.rivalsOutput_allC, M.rivalsOutput_allD, ← left_distrib' M.α]
    rw [div_eq_div_iff (ne_of_gt (add_pos (M.hQ i) (M.rivalsBaseOutput_pos i)))
        (ne_of_gt (mul_pos M.α_pos (add_pos (M.hQ i) (M.rivalsBaseOutput_pos i))))]
    rw [mul_comm' (M.Q i) (M.α * _), mul_assoc' M.α,
        mul_comm' (M.Q i + M.rivalsBaseOutput i) (M.Q i), ← mul_assoc' M.α]
  have hdiff : M.firmUtilityWithCost m i (allC n) - M.firmUtilityWithCost m i (allD n) =
      (M.c * M.H i + M.α * m * M.Q i) * ((M.α - 1) / M.α) := by
    unfold firmUtilityWithCost firmOutput firmHours
    dsimp only [allC, allD]
    rw [hshare_eq]
    apply mul_right_cancel (ne_of_gt M.α_pos)
    rw [mul_assoc', mul_div_cancel (ne_of_gt M.α_pos)]
    -- Cancel identical revenue term
    let rev := M.r * M.marketShare i (allD n)
    have hrev : (rev - M.c * (M.H i / M.α) - m * M.Q i) - (rev - M.c * M.H i - m * (M.α * M.Q i)) =
        (M.c * M.H i - M.c * (M.H i / M.α)) + (m * (M.α * M.Q i) - m * M.Q i) := by
      repeat rw [sub_eq_add_neg]
      repeat rw [neg_add_rev]
      repeat rw [neg_neg]
      calc
        ((rev + -(M.c * (M.H i / M.α))) + -(m * M.Q i)) +
          ((-rev + M.c * M.H i) + m * (M.α * M.Q i))
          = ((rev + -(M.c * (M.H i / M.α))) + (-rev + M.c * M.H i)) +
            (-(m * M.Q i) + m * (M.α * M.Q i)) := add_add_add_comm _ _ _ _
        _ = ((rev + -rev) + (-(M.c * (M.H i / M.α)) + M.c * M.H i)) +
            (m * (M.α * M.Q i) + -(m * M.Q i)) := by
            rw [add_add_add_comm rev _ (-rev), add_comm' (-(m * M.Q i))]
        _ = (M.c * M.H i + -(M.c * (M.H i / M.α))) + (m * (M.α * M.Q i) + -(m * M.Q i)) := by
            rw [add_neg, zero_add', add_comm' (-(M.c * (M.H i / M.α)))]
    rw [hrev, right_distrib, sub_mul, sub_mul, mul_assoc' M.c (M.H i / M.α),
        mul_div_cancel (ne_of_gt M.α_pos)]
    rw [mul_sub (M.c * M.H i + M.α * m * M.Q i) M.α 1, mul_one,
        right_distrib (M.c * M.H i) (M.α * m * M.Q i) M.α]
    have h1 : m * (M.α * M.Q i) * M.α = M.α * m * M.Q i * M.α := by
      rw [← mul_assoc' m M.α, mul_comm' m M.α]
    have h2 : m * M.Q i * M.α = M.α * m * M.Q i := by
      rw [mul_comm' _ M.α, ← mul_assoc']
    rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev]
    exact add_add_add_comm _ _ _ _
  have hpos : 0 < (M.c * M.H i + M.α * m * M.Q i) * ((M.α - 1) / M.α) :=
    mul_pos (add_pos_of_pos_of_nonneg (mul_pos M.hc (M.hH i))
              (mul_nonneg' (mul_nonneg' (le_of_lt M.α_pos) hm) (le_of_lt (M.hQ i))))
      (div_pos M.α_sub_one_pos M.α_pos)
  exact ⟨hdiff, sub_pos.mp (hdiff ▸ hpos)⟩

/-- **Proposition 12 (baseline `m = 0`):** Universal cooperation `s^C` strictly
    Pareto-dominates universal defection `s^D` for all firms and all workers. -/
theorem prop_pareto_productivity (wage β : R) (hβ : 0 < β) :
    CondC4 M.firmGame ∧
    (∀ i, M.firmUtility i (allC n) - M.firmUtility i (allD n) =
      M.c * ((M.α - 1) * M.H i / M.α)) ∧
    (∀ i, M.workerUtility wage β i .C - M.workerUtility wage β i .D =
      β * ((M.α - 1) * M.H i / M.α)) ∧
    (∀ i, M.workerUtility wage β i .D < M.workerUtility wage β i .C) := by
  have hf := fun i => M.prop_pareto_firms_withCost (le_refl' 0) i
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := (hf i).2
    unfold firmGame; rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero] at h; exact h
  · have h := (hf i).1
    rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero, mul_zero, zero_mul, add_zero] at h
    rw [h, div_eq_mul_inv, div_eq_mul_inv, mul_assoc' M.c, ← mul_assoc' (M.H i),
        mul_comm' (M.H i) (M.α - 1)]
  · unfold workerUtility; rw [add_comm', add_sub_cancel]
  · unfold workerUtility
    have hgain : 0 < β * ((M.α - 1) * M.H i / M.α) :=
      mul_pos hβ (div_pos (mul_pos M.α_sub_one_pos (M.hH i)) M.α_pos)
    have := add_lt_add_left hgain wage; rw [add_zero] at this; exact this

/-- **Section 4.3.4:** Both firm and worker gains from universal restraint are strictly
    increasing in `α` (and bounded above by `c * H_i` and `β * H_i`). -/
theorem restraint_gain_mono_alpha {k α1 α2 : R} (hk : 0 < k) (h1 : 1 < α1) (h12 : α1 < α2) :
    k * (1 - 1 / α1) < k * (1 - 1 / α2) ∧ k * (1 - 1 / α2) < k := by
  have hα1 : 0 < α1 := lt_trans zero_lt_one h1
  have hα2 : 0 < α2 := lt_trans hα1 h12
  constructor
  · apply mul_lt_mul_of_pos_left _ hk
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_left (neg_lt_neg (div_lt_div_of_pos_left zero_lt_one hα1 h12)) 1
  · have hlt : 1 - 1 / α2 < 1 := sub_lt_self (div_pos zero_lt_one hα2)
    have := mul_lt_mul_of_pos_left hlt hk; rw [mul_one] at this; exact this

/-! ### Corollary 11 (`cor:equal-productivity`): Equal Output per Hour -/

/-- Industry hourly-cost bill as a share of revenue: `κ = c * (∑_j H_j) / r`. -/
def costShare : R := M.c * finSum M.H / M.r

/-- **Corollary 11:** Suppose all firms have equal output per hour (`H_i = σ_i * ∑_j H_j`).
    Then strict `(E)` holds for every firm iff `κ < 1` and every firm's share satisfies
    `σ_i < α*(1 - κ)/(α*(1 - κ) + κ)`. -/
theorem cor_equal_productivity (hequal : ∀ i, M.H i = M.share i * finSum M.H) :
    M.StrictCondE ↔
      M.costShare < 1 ∧
      ∀ i, M.share i < M.α * (1 - M.costShare) / (M.α * (1 - M.costShare) + M.costShare) := by
  let κ := M.costShare
  have hκ_pos : 0 < κ := by
    unfold κ costShare
    have i0 : Fin n := ⟨0, by have := M.hn; omega⟩
    exact div_pos (mul_pos M.hc (finSum_pos_of_pos i0 (fun j => le_of_lt (M.hH j)) (M.hH i0))) M.hr
  -- Rewrite strict (E) for firm i as: κ * σ_i < α * (1 - κ) * (1 - σ_i)
  have hstep : ∀ i, M.c * M.H i < M.rhsE i ↔ κ * M.share i < M.α * (1 - κ) * (1 - M.share i) := by
    intro i
    unfold rhsE
    have hd : 0 < M.share i + M.α * (1 - M.share i) :=
      add_pos (M.share_pos i) (mul_pos M.α_pos (sub_pos.mpr (M.share_lt_one i)))
    have hrσ : 0 < M.r * M.share i := mul_pos M.hr (M.share_pos i)
    have hcH : M.c * M.H i = κ * (M.r * M.share i) := by
      rw [hequal i]; unfold κ costShare
      apply mul_right_cancel (ne_of_gt M.hr)
      rw [mul_assoc' (M.c * finSum M.H / M.r), mul_comm' (M.r * M.share i) M.r,
          ← mul_assoc' (M.c * finSum M.H / M.r) M.r, mul_div_cancel (ne_of_gt M.hr)]
      rw [mul_comm' (M.share i) (finSum M.H),
          ← mul_assoc' M.c (finSum M.H) (M.share i), mul_assoc' (M.c * finSum M.H) (M.share i) M.r,
          mul_comm' (M.share i) M.r]
    have hnum : M.r * M.α * M.share i * (1 - M.share i) =
        (M.r * M.share i) * (M.α * (1 - M.share i)) := by
      rw [mul_assoc' M.r M.α (M.share i), mul_comm' M.α (M.share i), ← mul_assoc' M.r (M.share i) M.α,
          mul_assoc']
    rw [hcH, hnum, lt_div_iff hd, mul_assoc' κ (M.r * M.share i),
        mul_comm' κ ((M.r * M.share i) * (M.share i + M.α * (1 - M.share i))),
        mul_assoc' (M.r * M.share i) (M.share i + M.α * (1 - M.share i)) κ,
        mul_comm' (M.share i + M.α * (1 - M.share i)) κ]
    have hcancel : (M.r * M.share i) * (κ * (M.share i + M.α * (1 - M.share i))) <
        (M.r * M.share i) * (M.α * (1 - M.share i)) ↔
        κ * (M.share i + M.α * (1 - M.share i)) < M.α * (1 - M.share i) :=
      ⟨fun h => lt_of_mul_lt_mul_left h hrσ, fun h => mul_lt_mul_of_pos_left h hrσ⟩
    rw [hcancel, left_distrib' κ]
    have hrearr : κ * M.share i + κ * (M.α * (1 - M.share i)) < M.α * (1 - M.share i) ↔
        κ * M.share i < M.α * (1 - κ) * (1 - M.share i) := by
      rw [← sub_pos, ← sub_pos (a := M.α * (1 - κ) * (1 - M.share i))]
      have heq : M.α * (1 - M.share i) - (κ * M.share i + κ * (M.α * (1 - M.share i))) =
          M.α * (1 - κ) * (1 - M.share i) - κ * M.share i := by
        rw [mul_sub M.α 1 κ, mul_one, sub_mul (M.α) (M.α * κ) (1 - M.share i),
            mul_assoc' M.α κ (1 - M.share i), ← mul_assoc' κ M.α (1 - M.share i),
            mul_comm' κ M.α, mul_assoc' M.α κ (1 - M.share i)]
        repeat rw [sub_eq_add_neg]
        rw [neg_add_rev, add_comm' (-(κ * M.share i)), ← add_assoc']
      rw [heq]
    exact hrearr
  constructor
  · intro hstrict
    have i0 : Fin n := ⟨0, by have := M.hn; omega⟩
    have h0 := (hstep i0).mp (hstrict i0)
    have hκ1 : κ < 1 := by
      apply Classical.byContradiction; intro hnot
      have hge : 1 ≤ κ := not_lt_iff_le.mp hnot
      have hle0 : M.α * (1 - κ) * (1 - M.share i0) ≤ 0 := by
        have h1κ : 1 - κ ≤ 0 := sub_nonpos.mpr hge
        have h1 : M.α * (1 - κ) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h1κ (le_of_lt M.α_pos); rw [mul_zero] at this; exact this
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (sub_pos.mpr (M.share_lt_one i0)))
        rw [zero_mul] at h2; exact h2
      exact not_le_of_lt (lt_trans (mul_pos hκ_pos (M.share_pos i0)) h0) hle0
    refine ⟨hκ1, fun i => ?_⟩
    have hi := (hstep i).mp (hstrict i)
    have hden : 0 < M.α * (1 - κ) + κ :=
      add_pos (mul_pos M.α_pos (sub_pos.mpr hκ1)) hκ_pos
    rw [lt_div_iff hden, left_distrib' (M.share i), mul_comm' (M.share i) (M.α * (1 - κ)),
        mul_comm' (M.share i) κ]
    rw [mul_sub (M.α * (1 - κ)) 1 (M.share i), mul_one] at hi
    have := add_lt_add_left hi (M.α * (1 - κ) * M.share i)
    rw [add_comm' (M.α * (1 - κ) * M.share i) (M.α * (1 - κ) - _), sub_add_cancel] at this
    exact this
  · intro ⟨hκ1, hbd⟩ i
    rw [hstep i]
    have hden : 0 < M.α * (1 - κ) + κ :=
      add_pos (mul_pos M.α_pos (sub_pos.mpr hκ1)) hκ_pos
    have hi := (lt_div_iff hden).mp (hbd i)
    rw [left_distrib' (M.share i), mul_comm' (M.share i) (M.α * (1 - κ)),
        mul_comm' (M.share i) κ] at hi
    rw [mul_sub (M.α * (1 - κ)) 1 (M.share i), mul_one]
    have := add_lt_add_left hi (-(M.α * (1 - κ) * M.share i))
    rw [← add_assoc', neg_add, zero_add', add_comm'] at this
    exact this

/-! ### Temptation Ratio in the Productivity Model (Section 4.2) -/

/-- **Section 4.2, Temptation Ratio:** For identical firms (`Q_i = Q0`, `H_i = H0`),
    `τ = G_i / v_i = α*(n - 1)/(κ*(α + n - 1)) - 1`. -/
theorem temptation_ratio_identical {Q0 H0 : R}
    (hQeq : ∀ i, M.Q i = Q0) (hHeq : ∀ i, M.H i = H0) (i : Fin n) :
    gainAtC M.firmGame i / surplus M.firmGame i =
      M.α * ofNat (n - 1) / (M.costShare * (M.α + ofNat (n - 1))) - 1 := by
  have hn1_pos : 0 < n - 1 := by have := M.hn; omega
  have hn_pos : 0 < n := by have := M.hn; omega
  have hQ0 : 0 < Q0 := hQeq i ▸ M.hQ i
  have hH0 : 0 < H0 := hHeq i ▸ M.hH i
  have htotQ : M.totalBaseOutput = ofNat n * Q0 := by
    unfold totalBaseOutput
    rw [finSum_congr hQeq, finSum_const]
  have htotH : finSum M.H = ofNat n * H0 := by
    rw [finSum_congr hHeq, finSum_const]
  have hshare : M.share i = 1 / ofNat n := by
    unfold share; rw [hQeq i, htotQ]
    rw [div_eq_div_iff (mul_ne_zero (ne_of_gt (ofNat_pos hn_pos)) (ne_of_gt hQ0))
        (ne_of_gt (ofNat_pos hn_pos)), one_mul', mul_comm' Q0]
  have h1mshare : 1 - M.share i = ofNat (n - 1) / ofNat n := by
    rw [hshare]
    have hnn : (ofNat n : R) = ofNat (n - 1) + 1 := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : (ofNat n : R) = ofNat ((n - 1) + 1) := congrArg ofNat h1
      rw [h2]; exact ofNat_succ (n - 1)
    apply mul_right_cancel (ne_of_gt (ofNat_pos hn_pos))
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt (ofNat_pos hn_pos)),
        mul_div_cancel (ne_of_gt (ofNat_pos hn_pos)), hnn, add_sub_cancel]
  -- Compute surplus v_i = c * H0 * (α - 1) / α
  have hv : surplus M.firmGame i = (M.α - 1) * (M.c * H0 / M.α) := by
    unfold surplus rewardPayoff punishPayoff firmGame
    have h := (M.prop_pareto_firms_withCost (le_refl' 0) i).1
    rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero, mul_zero, zero_mul, add_zero,
        hHeq i] at h
    rw [h, div_eq_mul_inv, div_eq_mul_inv, mul_comm' (M.α - 1), ← mul_assoc']
    exact mul_comm' (M.c * H0 * OrderedField.inv M.α) (M.α - 1)
  -- Compute gainAtC = (α - 1) * (rhsDom / α - c * H0 / α)
  have hG : gainAtC M.firmGame i = (M.α - 1) * (M.rhsDom i / M.α - M.c * H0 / M.α) := by
    unfold gainAtC
    rw [M.gain_formula, M.rivalsOutput_allC, M.kernel_at_allC, hHeq i]
  have hv_pos : 0 < surplus M.firmGame i := by
    rw [hv]; exact mul_pos M.α_sub_one_pos (div_pos (mul_pos M.hc hH0) M.α_pos)
  have hκ : M.costShare = M.c * (ofNat n * H0) / M.r := by
    unfold costShare; rw [htotH]
  have hκ_pos : 0 < M.costShare := by
    rw [hκ]; exact div_pos (mul_pos M.hc (mul_pos (ofNat_pos hn_pos) hH0)) M.hr
  -- Divide hG by hv: (rhsDom / α) / (c * H0 / α) - 1 = rhsDom / (c * H0) - 1
  have hdiv : gainAtC M.firmGame i / surplus M.firmGame i = M.rhsDom i / (M.c * H0) - 1 := by
    rw [hG, hv, mul_sub]
    rw [sub_div, div_self (ne_of_gt (mul_pos M.α_sub_one_pos (div_pos (mul_pos M.hc hH0) M.α_pos)))]
    congr 1
    have h1 := ne_of_gt M.α_sub_one_pos
    have h2 := ne_of_gt M.α_pos
    have h3 := ne_of_gt (mul_pos M.hc hH0)
    rw [div_eq_div_iff (mul_ne_zero h1 (div_pos (mul_pos M.hc hH0) M.α_pos |> ne_of_gt)) h3]
    apply mul_right_cancel h2
    rw [mul_assoc' ((M.α - 1) * (M.rhsDom i / M.α)), mul_comm' (M.c * H0) M.α,
        ← mul_assoc' ((M.α - 1) * (M.rhsDom i / M.α)), mul_assoc' (M.α - 1) (M.rhsDom i / M.α),
        mul_div_cancel h2]
    rw [mul_assoc' (M.rhsDom i), mul_assoc' (M.α - 1) (M.c * H0 / M.α), mul_div_cancel h2,
        ← mul_assoc' (M.rhsDom i), mul_comm' (M.rhsDom i) (M.α - 1)]
  rw [hdiv]
  congr 1
  -- Show rhsDom i / (c * H0) = α * (n - 1) / (κ * (α + n - 1))
  unfold rhsDom
  rw [h1mshare, hshare, hκ]
  have hn_ne : (ofNat n : R) ≠ 0 := ne_of_gt (ofNat_pos hn_pos)
  have hαn_pos : 0 < M.α + ofNat (n - 1) := add_pos M.α_pos (ofNat_pos hn1_pos)
  have hden_eq : M.α * (1 / ofNat n) + ofNat (n - 1) / ofNat n = (M.α + ofNat (n - 1)) / ofNat n := by
    rw [← mul_div_assoc M.α, mul_one, ← add_div]
  rw [hden_eq]
  have hd1 : 0 < (M.α + ofNat (n - 1)) / ofNat n := div_pos hαn_pos (ofNat_pos hn_pos)
  have hd2 : 0 < M.c * (ofNat n * H0) / M.r * (M.α + ofNat (n - 1)) :=
    mul_pos (div_pos (mul_pos M.hc (mul_pos (ofNat_pos hn_pos) hH0)) M.hr) hαn_pos
  rw [div_div _ _ _ (ne_of_gt hd1) (ne_of_gt (mul_pos M.hc hH0)),
      div_eq_div_iff (mul_ne_zero (ne_of_gt hd1) (ne_of_gt (mul_pos M.hc hH0))) (ne_of_gt hd2)]
  -- Clear denominators `r` and `ofNat n`
  let N := (ofNat n : R)
  let N1 := (ofNat (n - 1) : R)
  have hL : M.r * M.α * (1 / N) * (N1 / N) * (M.c * (N * H0) / M.r * (M.α + N1)) =
      M.α * N1 * M.c * H0 * (M.α + N1) / N := by
    apply mul_right_cancel hn_ne
    rw [mul_div_cancel hn_ne]
    apply mul_right_cancel (ne_of_gt M.hr)
    have h1 : M.r * (M.c * (N * H0) / M.r) = M.c * (N * H0) := div_mul_cancel (ne_of_gt M.hr)
    have h2 : (1 / N) * N = 1 := mul_div_cancel hn_ne
    have h3 : (N1 / N) * N = N1 := mul_div_cancel hn_ne
    have h4 : (M.c * (N * H0) / M.r) * M.r = M.c * (N * H0) := mul_div_cancel (ne_of_gt M.hr)
    -- Multiply by N as well to clear the remaining 1/N
    apply mul_right_cancel hn_ne
    have hLHS : M.r * M.α * (1 / N) * (N1 / N) * (M.c * (N * H0) / M.r * (M.α + N1)) * N * M.r * N =
        (M.r * (M.α * (((1 / N) * N) * (((N1 / N) * N) * (((M.c * (N * H0) / M.r) * M.r) * (M.α + N1)))))) := by
      -- Rearrange factors cleanly
      have ha : ∀ x y z : R, x * y * z = x * (y * z) := mul_assoc'
      have hc : ∀ x y : R, x * y = y * x := mul_comm'
      calc
        M.r * M.α * (1 / N) * (N1 / N) * (M.c * (N * H0) / M.r * (M.α + N1)) * N * M.r * N
          = M.r * M.α * (1 / N) * (N1 / N) * ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) * N * N := by
            rw [ha _ N M.r, hc N M.r, ← ha _ M.r N,
                ha (M.r * M.α * (1 / N) * (N1 / N)) (M.c * (N * H0) / M.r * (M.α + N1)) M.r,
                ha (M.c * (N * H0) / M.r) (M.α + N1) M.r, hc (M.α + N1) M.r,
                ← ha (M.c * (N * H0) / M.r) M.r (M.α + N1)]
        _ = M.r * M.α * (1 / N) * ((N1 / N) * N) * ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) * N := by
            congr 1
            rw [ha (M.r * M.α * (1 / N) * (N1 / N)) ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) N,
                hc ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) N,
                ← ha (M.r * M.α * (1 / N) * (N1 / N)) N ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)),
                ha (M.r * M.α * (1 / N)) (N1 / N) N]
        _ = M.r * M.α * ((1 / N) * N) * ((N1 / N) * N) * ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) := by
            rw [ha (M.r * M.α * (1 / N) * ((N1 / N) * N)) ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) N,
                hc ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)) N,
                ← ha (M.r * M.α * (1 / N) * ((N1 / N) * N)) N ((M.c * (N * H0) / M.r) * M.r * (M.α + N1)),
                ha (M.r * M.α * (1 / N)) ((N1 / N) * N) N, hc ((N1 / N) * N) N,
                ← ha (M.r * M.α * (1 / N)) N ((N1 / N) * N), ha (M.r * M.α) (1 / N) N]
        _ = M.r * (M.α * (((1 / N) * N) * (((N1 / N) * N) * (((M.c * (N * H0) / M.r) * M.r) * (M.α + N1))))) := by
            rw [ha, ha, ha, ha]
    rw [hLHS, h2, h3, h4, one_mul']
    -- Now both sides equal M.r * M.α * N1 * M.c * N * H0 * (M.α + N1)
    have hRHS : M.α * N1 * M.c * H0 * (M.α + N1) * M.r * N =
        M.r * (M.α * (N1 * (M.c * (N * H0) * (M.α + N1)))) := by
      have ha : ∀ x y z : R, x * y * z = x * (y * z) := mul_assoc'
      have hc : ∀ x y : R, x * y = y * x := mul_comm'
      calc
        M.α * N1 * M.c * H0 * (M.α + N1) * M.r * N
          = M.r * (M.α * N1 * M.c * H0 * (M.α + N1)) * N := by
            rw [hc (M.α * N1 * M.c * H0 * (M.α + N1)) M.r]
        _ = M.r * (M.α * N1 * M.c * (N * H0) * (M.α + N1)) := by
            rw [ha M.r _ N, ha (M.α * N1 * M.c * H0) (M.α + N1) N, hc (M.α + N1) N,
                ← ha (M.α * N1 * M.c * H0) N (M.α + N1),
                ha (M.α * N1 * M.c) H0 N, hc H0 N]
        _ = M.r * (M.α * (N1 * (M.c * (N * H0) * (M.α + N1)))) := by
            rw [ha (M.α * N1) M.c (N * H0), ha M.α N1 (M.c * (N * H0)),
                ha M.α (N1 * (M.c * (N * H0))) (M.α + N1),
                ha N1 (M.c * (N * H0)) (M.α + N1)]
    exact hRHS.symm
  have hR : M.α * N1 * ((M.α + N1) / N * (M.c * H0)) = M.α * N1 * M.c * H0 * (M.α + N1) / N := by
    apply mul_right_cancel hn_ne
    rw [mul_div_cancel hn_ne]
    rw [mul_assoc' (M.α * N1), mul_assoc' ((M.α + N1) / N), mul_comm' (M.c * H0) N,
        ← mul_assoc' ((M.α + N1) / N) N, mul_div_cancel hn_ne]
    rw [mul_comm' (M.α + N1) (M.c * H0), ← mul_assoc' (M.α * N1), ← mul_assoc' (M.α * N1) M.c H0]
  exact hL.trans hR.symm

/-- **Section 4.2, Temptation Ratio properties:**
    (1) Strictly increasing in `n` and strictly bounded above by `α/κ - 1`.
    (2) Equivalent trigger-arrangement threshold: for `τ > 0`, `ψ > 0`, `0 ≤ δ < 1`,
        `τ ≤ ψ * δ / (1 - δ) ↔ τ / (τ + ψ) ≤ δ`. -/
theorem temptation_ratio_properties {α κ : R} (hα : 1 < α) (hκ : 0 < κ) :
    (∀ n1 n2 : Nat, 2 ≤ n1 → n1 < n2 →
      α * ofNat (n1 - 1) / (κ * (α + ofNat (n1 - 1))) - 1 <
      α * ofNat (n2 - 1) / (κ * (α + ofNat (n2 - 1))) - 1) ∧
    (∀ n : Nat, 2 ≤ n →
      α * ofNat (n - 1) / (κ * (α + ofNat (n - 1))) - 1 < α / κ - 1) ∧
    (∀ τ ψ δ : R, 0 < τ → 0 < ψ → 0 ≤ δ → δ < 1 →
      (τ ≤ ψ * (δ / (1 - δ)) ↔ τ / (τ + ψ) ≤ δ)) := by
  have hαp : 0 < α := lt_trans zero_lt_one hα
  refine ⟨fun n1 n2 hn1 h12 => ?_, fun n hn => ?_, fun τ ψ δ hτ hψ _hδ0 hδ1 => ?_⟩
  · -- Show α*(n1-1)/(κ*(α+n1-1)) < α*(n2-1)/(κ*(α+n2-1))
    apply add_lt_add_right
    have hm1 : 0 < n1 - 1 := by omega
    have hm2 : 0 < n2 - 1 := by omega
    have hltN : (ofNat (n1 - 1) : R) < ofNat (n2 - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (by omega : n1 - 1 < n2 - 1)
      have hk' : n2 - 1 = (n1 - 1) + (k + 1) := by omega
      rw [hk', ofNat_add]
      have := add_lt_add_left (ofNat_pos (R := R) (n := k + 1) (Nat.zero_lt_succ k)) (ofNat (n1 - 1))
      rw [add_zero] at this; exact this
    have hd1 : 0 < κ * (α + ofNat (n1 - 1)) := mul_pos hκ (add_pos hαp (ofNat_pos hm1))
    have hd2 : 0 < κ * (α + ofNat (n2 - 1)) := mul_pos hκ (add_pos hαp (ofNat_pos hm2))
    rw [div_lt_iff hd1, div_mul_eq_mul_div, lt_div_iff hd2]
    -- α*m1*(κ*(α+m2)) < α*m2*(κ*(α+m1)) ↔ α*κ*α*m1 < α*κ*α*m2
    let m1 : R := ofNat (n1 - 1)
    let m2 : R := ofNat (n2 - 1)
    have hL : α * m1 * (κ * (α + m2)) = α * κ * (α * m1 + m1 * m2) := by
      rw [left_distrib' κ, left_distrib' (α * m1), left_distrib' (α * κ)]
      congr 1
      · rw [mul_assoc' α m1 (κ * α), ← mul_assoc' m1 κ α, mul_comm' m1 κ, mul_assoc' κ m1 α,
            mul_comm' m1 α, ← mul_assoc' α κ (α * m1)]
      · rw [mul_assoc' α m1 (κ * m2), ← mul_assoc' m1 κ m2, mul_comm' m1 κ, mul_assoc' κ m1 m2,
            ← mul_assoc' α κ (m1 * m2)]
    have hR : α * m2 * (κ * (α + m1)) = α * κ * (α * m2 + m1 * m2) := by
      rw [left_distrib' κ, left_distrib' (α * m2), left_distrib' (α * κ)]
      congr 1
      · rw [mul_assoc' α m2 (κ * α), ← mul_assoc' m2 κ α, mul_comm' m2 κ, mul_assoc' κ m2 α,
            mul_comm' m2 α, ← mul_assoc' α κ (α * m2)]
      · rw [mul_assoc' α m2 (κ * m1), ← mul_assoc' m2 κ m1, mul_comm' m2 κ, mul_assoc' κ m2 m1,
            mul_comm' m2 m1, ← mul_assoc' α κ (m1 * m2)]
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left hltN hαp) _)
      (mul_pos hαp hκ)
  · apply add_lt_add_right
    have hm : 0 < n - 1 := by omega
    have hd : 0 < κ * (α + ofNat (n - 1)) := mul_pos hκ (add_pos hαp (ofNat_pos hm))
    rw [div_lt_iff hd, div_mul_eq_mul_div, lt_div_iff hκ]
    have hR : α * (κ * (α + ofNat (n - 1))) = (α * ofNat (n - 1)) * κ + α * (κ * α) := by
      rw [left_distrib' κ, left_distrib' α, add_comm']
      congr 1
      rw [mul_comm' κ (ofNat (n - 1)), ← mul_assoc']
    rw [hR]
    have := add_lt_add_left (mul_pos hαp (mul_pos hκ hαp)) (α * ofNat (n - 1) * κ)
    rw [add_zero] at this; exact this
  · have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hτψ : 0 < τ + ψ := add_pos hτ hψ
    rw [div_le_iff hτψ, ← mul_div_assoc, le_div_iff h1mδ, mul_sub τ 1 δ, mul_one]
    rw [left_distrib' δ τ ψ, mul_comm' δ τ, mul_comm' δ ψ]
    constructor
    · intro h
      have h1 := add_le_add_right h (τ * δ)
      rw [sub_add_cancel, add_comm' (ψ * δ)] at h1; exact h1
    · intro h
      have h1 := add_le_add_right h (-(τ * δ))
      rw [add_comm' (τ * δ), add_assoc', add_neg, add_zero, ← sub_eq_add_neg] at h1; exact h1

end Core
end ProductivityModel

/-! ### Example 10 (`ex:two-firm`): Uniqueness without Dominance -/

section ConcreteResults
variable {R : Type} [OrderedField R]

/-- Parameters of Example 10: `n=2, Q=(3,1), H=(1, 1/2), α=2, r=100, c=25`. -/
def example10Model : ProductivityModel 2 R where
  hn := Nat.le_refl 2
  Q := fun i => if i.val = 0 then 3 else 1
  H := fun i => if i.val = 0 then 1 else 1 / 2
  α := 2
  r := 100
  c := 25
  hQ := fun i => by rcases fin2_cases i with rfl | rfl <;> simp <;> exact ofNat_pos (by decide)
  hH := fun i => by
    rcases fin2_cases i with rfl | rfl <;> simp
    · exact zero_lt_one
    · exact div_pos zero_lt_one two_pos
  hα := by
    rw [two_eq_one_add_one]
    have := add_lt_add_left zero_lt_one (1 : R); rw [add_zero] at this; exact this
  hr := ofNat_pos (by decide)
  hc := ofNat_pos (by decide)

/-- **Example 10 (`ex:two-firm`):**
    - Firm 2 strictly prefers expansion against either action of Firm 1.
    - Firm 1 prefers restraint against restraint (`C` vs `C`) and expansion against
      expansion (`D` vs `D`), so expansion is NOT dominant for Firm 1.
    - Universal expansion `s^D` is the unique Nash equilibrium (pure or mixed),
      and strictly Pareto-dominated by `s^C` for both firms. -/
theorem example_two_firm :
    let M := example10Model (R := R)
    (∀ s, 0 < gain M.firmGame ⟨1, by decide⟩ s) ∧
    (gain M.firmGame ⟨0, by decide⟩ (allC 2) < 0) ∧
    (0 < gain M.firmGame ⟨0, by decide⟩ (allD 2)) ∧
    Level2 M.firmGame ∧
    ¬ CondC3 M.firmGame := by
  intro M
  have h1 : M.totalBaseOutput = 4 := by
    unfold ProductivityModel.totalBaseOutput
    rw [finSum_two]
    change (3 : R) + 1 = 4; rfl
  have hσ0 : M.share ⟨0, by decide⟩ = 3 / 4 := by
    unfold ProductivityModel.share; rw [h1]; rfl
  have hσ1 : M.share ⟨1, by decide⟩ = 1 / 4 := by
    unfold ProductivityModel.share; rw [h1]; rfl
  have h4pos : (0 : R) < 4 := ofNat_pos (by decide)
  have h5pos : (0 : R) < 5 := ofNat_pos (by decide)
  have h7pos : (0 : R) < 7 := ofNat_pos (by decide)
  have h1mσ0 : (1 : R) - 3 / 4 = 1 / 4 := by
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h4pos), mul_div_cancel (ne_of_gt h4pos)]
    change (4 : R) - 3 = 1
    apply add_right_cancel (c := (3 : R)); rw [sub_add_cancel]; change (4 : R) = 1 + 3
    rw [add_comm']; rfl
  have h1mσ1 : (1 : R) - 1 / 4 = 3 / 4 := by
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h4pos), mul_div_cancel (ne_of_gt h4pos)]
    change (4 : R) - 1 = 3
    apply add_right_cancel (c := (1 : R)); rw [sub_add_cancel]; rfl
  -- Compute rhsE 0 = 30, rhsDom 0 = 150/7, rhsE 1 = 150/7
  have hnum0 : (100 : R) * 2 * (3 / 4) * (1 / 4) = 150 / 4 := by
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [mul_div_cancel (ne_of_gt h4pos), mul_assoc', mul_div_cancel (ne_of_gt h4pos), mul_one]
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [mul_assoc', mul_div_cancel (ne_of_gt h4pos)]
    change ofNat 100 * ofNat 2 * ofNat 3 = ofNat 150 * ofNat 4
    repeat rw [← ofNat_mul]
  have hrhsE0 : M.rhsE ⟨0, by decide⟩ = 30 := by
    unfold ProductivityModel.rhsE
    rw [hσ0, h1mσ0]
    change (100 : R) * 2 * (3 / 4) * (1 / 4) / (3 / 4 + 2 * (1 / 4)) = 30
    have hden : (3 : R) / 4 + 2 * (1 / 4) = 5 / 4 := by
      apply mul_right_cancel (ne_of_gt h4pos)
      rw [right_distrib, mul_div_cancel (ne_of_gt h4pos), mul_assoc',
          mul_div_cancel (ne_of_gt h4pos), mul_div_cancel (ne_of_gt h4pos)]
      change ofNat 3 + ofNat 2 * ofNat 1 = ofNat 5
      rw [← ofNat_mul, ← ofNat_add]
    rw [hnum0, hden]
    apply mul_right_cancel (ne_of_gt (div_pos h5pos h4pos))
    rw [mul_div_cancel (ne_of_gt (div_pos h5pos h4pos))]
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [mul_div_cancel (ne_of_gt h4pos), mul_assoc', mul_div_cancel (ne_of_gt h4pos)]
    change ofNat 150 = ofNat 30 * ofNat 5; rw [← ofNat_mul]
  have hrhsDom0 : M.rhsDom ⟨0, by decide⟩ = 150 / 7 := by
    unfold ProductivityModel.rhsDom
    rw [hσ0, h1mσ0]
    change (100 : R) * 2 * (3 / 4) * (1 / 4) / (2 * (3 / 4) + 1 / 4) = 150 / 7
    have hden : (2 : R) * (3 / 4) + 1 / 4 = 7 / 4 := by
      apply mul_right_cancel (ne_of_gt h4pos)
      rw [right_distrib, mul_assoc', mul_div_cancel (ne_of_gt h4pos),
          mul_div_cancel (ne_of_gt h4pos), mul_div_cancel (ne_of_gt h4pos)]
      change ofNat 2 * ofNat 3 + ofNat 1 = ofNat 7
      rw [← ofNat_mul, ← ofNat_add]
    rw [hnum0, hden, div_eq_div_iff (ne_of_gt (div_pos h7pos h4pos)) (ne_of_gt h7pos)]
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [mul_assoc', mul_comm' (7 : R) 4, ← mul_assoc', mul_div_cancel (ne_of_gt h4pos),
        mul_assoc' (150 : R), mul_div_cancel (ne_of_gt h4pos)]
  have hrhsE1 : M.rhsE ⟨1, by decide⟩ = 150 / 7 := by
    unfold ProductivityModel.rhsE
    rw [hσ1, h1mσ1]
    change (100 : R) * 2 * (1 / 4) * (3 / 4) / (1 / 4 + 2 * (3 / 4)) = 150 / 7
    have hnum1 : (100 : R) * 2 * (1 / 4) * (3 / 4) = 150 / 4 := by
      rw [mul_assoc' ((100 : R) * 2), mul_comm' (1 / 4 : R) (3 / 4), ← mul_assoc']; exact hnum0
    have hden : (1 : R) / 4 + 2 * (3 / 4) = 7 / 4 := by
      apply mul_right_cancel (ne_of_gt h4pos)
      rw [right_distrib, mul_div_cancel (ne_of_gt h4pos), mul_assoc',
          mul_div_cancel (ne_of_gt h4pos), mul_div_cancel (ne_of_gt h4pos)]
      change ofNat 1 + ofNat 2 * ofNat 3 = ofNat 7
      rw [← ofNat_mul, ← ofNat_add]
    rw [hnum1, hden, div_eq_div_iff (ne_of_gt (div_pos h7pos h4pos)) (ne_of_gt h7pos)]
    apply mul_right_cancel (ne_of_gt h4pos)
    rw [mul_assoc', mul_comm' (7 : R) 4, ← mul_assoc', mul_div_cancel (ne_of_gt h4pos),
        mul_assoc' (150 : R), mul_div_cancel (ne_of_gt h4pos)]
  have h25_lt_30 : (25 : R) < 30 := by
    change ofNat 25 < ofNat (25 + 5); rw [ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := 5) (by decide)) (ofNat 25)
    rw [add_zero] at this; exact this
  have h150_lt_175 : (150 : R) / 7 < 25 := by
    rw [div_lt_iff h7pos]
    change ofNat 150 < ofNat 25 * ofNat 7; rw [← ofNat_mul]
    change ofNat 150 < ofNat (150 + 25); rw [ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := 25) (by decide)) (ofNat 150)
    rw [add_zero] at this; exact this
  have h125_lt_150 : (25 : R) * (1 / 2) < 150 / 7 := by
    rw [lt_div_iff h7pos, mul_assoc', mul_comm' (1 / 2 : R) 7, ← mul_assoc',
        ← mul_div_assoc, mul_one, div_lt_iff two_pos]
    change ofNat 25 * ofNat 7 < ofNat 150 * ofNat 2
    rw [← ofNat_mul, ← ofNat_mul]
    change ofNat 175 < ofNat (175 + 125); rw [ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := 125) (by decide)) (ofNat 175)
    rw [add_zero] at this; exact this
  have hσ1_le : M.share ⟨1, by decide⟩ ≤ 1 / 2 := by
    rw [hσ1, div_le_iff h4pos, div_mul_eq_mul_div, one_mul', le_div_iff two_pos]
    change ofNat 1 * ofNat 2 ≤ ofNat 4; rw [← ofNat_mul]
    change ofNat 2 ≤ ofNat (2 + 2); rw [ofNat_add]
    have := add_le_add_left' (ofNat_nonneg (R := R) 2) (ofNat 2); rw [add_zero] at this; exact this
  -- Assemble all 5 claims
  have hstrictE : M.StrictCondE := by
    intro i; rcases fin2_cases i with rfl | rfl
    · change (25 : R) * 1 < M.rhsE ⟨0, by decide⟩
      rw [mul_one, hrhsE0]; exact h25_lt_30
    · change (25 : R) * (1 / 2) < M.rhsE ⟨1, by decide⟩
      rw [hrhsE1]; exact h125_lt_150
  have huniq := M.prop_dominance_iii.mpr hstrictE
  have hC4 := (M.prop_pareto_productivity 0 1 zero_lt_one).1
  have hdom1 : ∀ s, 0 < gain M.firmGame ⟨1, by decide⟩ s := by
    have h := (M.prop_dominance_iv_le_half 0 hσ1_le).mpr (by
      change (25 : R) * (1 / 2) + 2 * 0 * 1 < M.rhsE ⟨1, by decide⟩
      rw [mul_zero, zero_mul, add_zero, hrhsE1]; exact h125_lt_150)
    intro s
    have hg : gain (M.firmGameWithCost 0) ⟨1, by decide⟩ s = gain M.firmGame ⟨1, by decide⟩ s := by
      unfold gain ProductivityModel.firmGameWithCost ProductivityModel.firmGame; dsimp only
      rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero]
    exact hg ▸ h s
  have hg0C : gain M.firmGame ⟨0, by decide⟩ (allC 2) < 0 := by
    rw [M.gain_formula, M.rivalsOutput_allC, M.kernel_at_allC, hrhsDom0]
    change (2 - 1 : R) * (150 / 7 / 2 - 25 * 1 / 2) < 0
    have h21 : (2 - 1 : R) = 1 := by rw [two_eq_one_add_one, add_sub_cancel]
    rw [h21, one_mul', mul_one, sub_neg, div_lt_iff two_pos, div_mul_eq_mul_div,
        mul_div_cancel_right (ne_of_gt two_pos)]
    exact h150_lt_175
  have hg0D : 0 < gain M.firmGame ⟨0, by decide⟩ (allD 2) := by
    have h := (M.gain_allD_pos_iff 0 ⟨0, by decide⟩).mpr (by
      change (25 : R) * 1 + 2 * 0 * 3 < M.rhsE ⟨0, by decide⟩
      rw [mul_one, mul_zero, zero_mul, add_zero, hrhsE0]; exact h25_lt_30)
    have hg : gain (M.firmGameWithCost 0) ⟨0, by decide⟩ (allD 2) =
        gain M.firmGame ⟨0, by decide⟩ (allD 2) := by
      unfold gain ProductivityModel.firmGameWithCost ProductivityModel.firmGame; dsimp only
      rw [M.firmUtilityWithCost_zero, M.firmUtilityWithCost_zero]
    exact hg ▸ h
  have hnotC3 : ¬ CondC3 M.firmGame := by
    intro hC3
    have hpos := (condC3_iff_gain_pos M.firmGame).mp hC3 ⟨0, by decide⟩ (allC 2)
    exact lt_irrefl _ (lt_trans hpos hg0C)
  exact ⟨hdom1, hg0C, hg0D, ⟨huniq.1, huniq.2, hC4⟩, hnotC3⟩

/-- **Corollary 11 numerical illustrations** (`α = 3/2`, `κ = 1/5` gives `6/7`, `κ = 4/5` gives `3/11`)
    and **Temptation Ratio numerical illustration** (`n=10, α=3/2, κ=1/5` gives `τ = 38/7`, `δ ≥ 38/45`). -/
theorem numerical_illustrations :
    let α : R := 3 / 2
    let κ1 : R := 1 / 5
    let κ2 : R := 4 / 5
    (α * (1 - κ1) / (α * (1 - κ1) + κ1) = 6 / 7) ∧
    (α * (1 - κ2) / (α * (1 - κ2) + κ2) = 3 / 11) ∧
    (α * 9 / (κ1 * (α + 9)) - 1 = 38 / 7) ∧
    ((38 / 7 : R) / (38 / 7 + 1) = 38 / 45) := by
  intro α κ1 κ2
  have h2 : (0 : R) < 2 := two_pos
  have h5 : (0 : R) < 5 := ofNat_pos (by decide)
  have h7 : (0 : R) < 7 := ofNat_pos (by decide)
  have h10 : (0 : R) < 10 := ofNat_pos (by decide)
  have h11 : (0 : R) < 11 := ofNat_pos (by decide)
  have h45 : (0 : R) < 45 := ofNat_pos (by decide)
  have h1mκ1 : (1 : R) - 1 / 5 = 4 / 5 := by
    apply mul_right_cancel (ne_of_gt h5)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h5), mul_div_cancel (ne_of_gt h5)]
    apply add_right_cancel (c := (1 : R)); rw [sub_add_cancel]; rfl
  have h1mκ2 : (1 : R) - 4 / 5 = 1 / 5 := by
    apply mul_right_cancel (ne_of_gt h5)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h5), mul_div_cancel (ne_of_gt h5)]
    apply add_right_cancel (c := (4 : R)); rw [sub_add_cancel]; rw [add_comm']; rfl
  -- Part 1: (3/2)*(4/5) / ((3/2)*(4/5) + 1/5) = 6/7
  have hp1 : α * (1 - κ1) / (α * (1 - κ1) + κ1) = 6 / 7 := by
    change (3 / 2 : R) * (1 - 1 / 5) / ((3 / 2) * (1 - 1 / 5) + 1 / 5) = 6 / 7
    rw [h1mκ1]
    have hn : (3 / 2 : R) * (4 / 5) = 6 / 5 := by
      rw [div_mul_div _ _ _ _ (ne_of_gt h2) (ne_of_gt h5),
          div_eq_div_iff (mul_ne_zero (ne_of_gt h2) (ne_of_gt h5)) (ne_of_gt h5)]
      change ofNat 3 * ofNat 4 * ofNat 5 = ofNat 6 * (ofNat 2 * ofNat 5)
      repeat rw [← ofNat_mul]
    have hd : (6 / 5 : R) + 1 / 5 = 7 / 5 := by
      rw [← add_div]; congr 1
    rw [hn, hd, div_eq_div_iff (ne_of_gt (div_pos h7 h5)) (ne_of_gt h7)]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  -- Part 2: (3/2)*(1/5) / ((3/2)*(1/5) + 4/5) = 3/11
  have hp2 : α * (1 - κ2) / (α * (1 - κ2) + κ2) = 3 / 11 := by
    change (3 / 2 : R) * (1 - 4 / 5) / ((3 / 2) * (1 - 4 / 5) + 4 / 5) = 3 / 11
    rw [h1mκ2]
    have hn : (3 / 2 : R) * (1 / 5) = 3 / 10 := by
      rw [div_mul_div _ _ _ _ (ne_of_gt h2) (ne_of_gt h5)]
      congr 1
      · exact mul_one 3
      · change ofNat 2 * ofNat 5 = ofNat 10; rw [← ofNat_mul]
    have h45' : (4 : R) / 5 = 8 / 10 := by
      rw [div_eq_div_iff (ne_of_gt h5) (ne_of_gt h10)]
      change ofNat 4 * ofNat 10 = ofNat 8 * ofNat 5; repeat rw [← ofNat_mul]
    have hd : (3 / 10 : R) + 4 / 5 = 11 / 10 := by
      rw [h45', ← add_div]; congr 1; change ofNat 3 + ofNat 8 = ofNat 11; rw [← ofNat_add]
    rw [hn, hd, div_eq_div_iff (ne_of_gt (div_pos h11 h10)) (ne_of_gt h11)]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  -- Part 3: (3/2)*9 / ((1/5)*(3/2 + 9)) - 1 = 38/7
  have hp3 : α * 9 / (κ1 * (α + 9)) - 1 = 38 / 7 := by
    change (3 / 2 : R) * 9 / ((1 / 5) * (3 / 2 + 9)) - 1 = 38 / 7
    have ha9 : (3 / 2 : R) + 9 = 21 / 2 := by
      apply mul_right_cancel (ne_of_gt h2)
      rw [right_distrib, mul_div_cancel (ne_of_gt h2), mul_div_cancel (ne_of_gt h2)]
      change ofNat 3 + ofNat 9 * ofNat 2 = ofNat 21; rw [← ofNat_mul, ← ofNat_add]
    have hfrac : (3 / 2 : R) * 9 / ((1 / 5) * (21 / 2)) = 45 / 7 := by
      have hd : (1 / 5 : R) * (21 / 2) = 21 / 10 := by
        rw [div_mul_div _ _ _ _ (ne_of_gt h5) (ne_of_gt h2), one_mul']
        congr 1; change ofNat 5 * ofNat 2 = ofNat 10; rw [← ofNat_mul]
      have hn : (3 / 2 : R) * 9 = 27 / 2 := by
        rw [div_mul_eq_mul_div]; congr 1; change ofNat 3 * ofNat 9 = ofNat 27; rw [← ofNat_mul]
      have h21 : (0 : R) < 21 := ofNat_pos (by decide)
      rw [hd, hn, div_eq_div_iff (ne_of_gt (div_pos h21 h10)) (ne_of_gt h7)]
      apply mul_right_cancel (ne_of_gt h10)
      rw [mul_assoc' (27 / 2 : R) 7 10, mul_comm' (7 : R) 10,
          mul_assoc' (45 : R) (21 / 10) 10, mul_div_cancel (ne_of_gt h10)]
      apply mul_right_cancel (ne_of_gt h2)
      rw [mul_assoc' (27 / 2 : R) (10 * 7) 2, mul_comm' ((10 : R) * 7) 2, ← mul_assoc',
          mul_div_cancel (ne_of_gt h2)]
      change ofNat 27 * (ofNat 10 * ofNat 7) = ofNat 45 * ofNat 21 * ofNat 2
      repeat rw [← ofNat_mul]
    rw [ha9, hfrac]
    apply mul_right_cancel (ne_of_gt h7)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h7), mul_div_cancel (ne_of_gt h7)]
    apply add_right_cancel (c := (7 : R)); rw [sub_add_cancel]
    change ofNat 45 = ofNat 38 + ofNat 7; rw [← ofNat_add]
  -- Part 4: (38/7) / (38/7 + 1) = 38/45
  have hp4 : (38 / 7 : R) / (38 / 7 + 1) = 38 / 45 := by
    have hd : (38 / 7 : R) + 1 = 45 / 7 := by
      apply mul_right_cancel (ne_of_gt h7)
      rw [right_distrib, one_mul', mul_div_cancel (ne_of_gt h7), mul_div_cancel (ne_of_gt h7)]
      change ofNat 38 + ofNat 7 = ofNat 45; rw [← ofNat_add]
    rw [hd, div_eq_div_iff (ne_of_gt (div_pos h45 h7)) (ne_of_gt h45)]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨hp1, hp2, hp3, hp4⟩

/-! ### Additional Supporting Results & Convergence Limits (Sections 4.2 & 4.3.4) -/

/-- **Corollary 11 (exact largest-firm form, `iff`):** If firm `m` has the largest
    baseline market share (`∀ i, σ_i ≤ σ_m`) and all firms have equal output per hour,
    then strict `(E)` holds for every firm iff `κ < 1` and
    `σ_m < α*(1 - κ)/(α*(1 - κ) + κ)`. -/
theorem ProductivityModel.cor_equal_productivity_max {n : Nat} (M : ProductivityModel n R)
    (hequal : ∀ i, M.H i = M.share i * finSum M.H)
    (m : Fin n) (hmax : ∀ i, M.share i ≤ M.share m) :
    M.StrictCondE ↔
      M.costShare < 1 ∧
      M.share m < M.α * (1 - M.costShare) / (M.α * (1 - M.costShare) + M.costShare) := by
  rw [M.cor_equal_productivity hequal]
  constructor
  · intro ⟨hκ, hall⟩; exact ⟨hκ, hall m⟩
  · intro ⟨hκ, hm⟩; exact ⟨hκ, fun i => lt_of_le_of_lt (hmax i) hm⟩

/-- **Section 4.3.4 (Convergence of restraint gains in `α`):**
    For any `k > 0`, as `α → ∞`, the restraint gain `k * (1 - 1/α)` approaches `k`
    (exact gap `k / α < ε` whenever `α > k / ε`). -/
theorem restraint_gain_converges_alpha {k ε : R} (hk : 0 < k) (hε : 0 < ε) :
    ∃ A : R, 1 < A ∧ ∀ α : R, A < α → 0 < k - k * (1 - 1 / α) ∧ k - k * (1 - 1 / α) < ε := by
  let A : R := maxVal 1 (k / ε) + 1
  have hA1 : 1 < A := by
    have h1 := le_maxVal_left (1 : R) (k / ε)
    have h2 : maxVal (1 : R) (k / ε) < A := by
      have := add_lt_add_left zero_lt_one (maxVal (1 : R) (k / ε)); rw [add_zero] at this; exact this
    exact lt_of_le_of_lt h1 h2
  refine ⟨A, hA1, fun α hα => ?_⟩
  have hα_pos : 0 < α := lt_trans zero_lt_one (lt_trans hA1 hα)
  have hgap : k - k * (1 - 1 / α) = k / α := by
    rw [mul_sub k 1 (1 / α), mul_one, ← mul_div_assoc, mul_one,
        sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        ← add_assoc', add_neg, zero_add']
  rw [hgap]
  refine ⟨div_pos hk hα_pos, ?_⟩
  rw [div_lt_iff hα_pos]
  have hkε_lt_α : k / ε < α := by
    have h1 := le_maxVal_right (1 : R) (k / ε)
    have h2 : maxVal (1 : R) (k / ε) < A := by
      have := add_lt_add_left zero_lt_one (maxVal (1 : R) (k / ε)); rw [add_zero] at this; exact this
    exact lt_trans (lt_of_le_of_lt h1 h2) hα
  have hmul := mul_lt_mul_of_pos_right hkε_lt_α hε
  rw [mul_div_cancel (ne_of_gt hε), mul_comm' α ε] at hmul
  exact hmul

/-- **Section 4.2 (Failure of `(E)` does not imply dominant restraint):**
    Concrete 2-firm market (`Q=(3,1), H=(1,1), α=2, r=100, c=35`) where `(E)` fails
    for Firm 1 (`35 > 30 = rhsE 0`), so `s^D` is NOT a Nash equilibrium; yet
    for Firm 2 with `Q=(1,1), H=(1,1), α=2, r=30, c=11`... wait: even simpler, take
    `n = 2, Q = (1, 1), H = (1, 1), α = 2, r = 9, c = 4`? Let's check:
    `σ_0 = 1/2`, `rhsE 0 = 9*2*(1/4)/(3/2) = 3 = rhsDom 0` (always same for `σ = 1/2`).
    To make `(E)` fail (`c*H > rhsE`) while `C` is NOT dominant (`g_i(s^C) > 0`, i.e., `c*H < rhsDom`),
    we just need `σ_i < 1/2` so `rhsE < c*H < rhsDom`!!
    Take `n = 2, Q = (1, 3), H = (1, 1), α = 2, r = 100, c = 25`:
    Firm 0 has `σ_0 = 1/4`, `rhsE 0 = 150/7 ≈ 21.43 < 25 = c*H_0` so `(E)` fails and `s^D` is NOT a NE,
    while `rhsDom 0 = 30 > 25 = c*H_0` so `gain(0, allC) > 0`, meaning `C` is NOT dominant for Firm 0! -/
def failureOfEModel : ProductivityModel 2 R where
  hn := Nat.le_refl 2
  Q := fun i => if i.val = 0 then 1 else 3
  H := fun _ => 1
  α := 2
  r := 100
  c := 25
  hQ := fun i => by rcases fin2_cases i with rfl | rfl <;> simp <;> exact ofNat_pos (by decide)
  hH := fun _ => zero_lt_one
  hα := by rw [two_eq_one_add_one]; have := add_lt_add_left zero_lt_one (1 : R); rw [add_zero] at this; exact this
  hr := ofNat_pos (by decide)
  hc := ofNat_pos (by decide)

theorem failure_of_E_not_dominant_C :
    let M := failureOfEModel (R := R)
    (¬ M.CondE) ∧
    (¬ IsMixedNE M.firmGame (pureMixed (allD 2))) ∧
    (gain M.firmGame ⟨0, by decide⟩ (allD 2) < 0) ∧
    (0 < gain M.firmGame ⟨0, by decide⟩ (allC 2)) := by
  intro M
  have h4 : (0 : R) < 4 := ofNat_pos (by decide)
  have h5 : (0 : R) < 5 := ofNat_pos (by decide)
  have h7 : (0 : R) < 7 := ofNat_pos (by decide)
  have htot : M.totalBaseOutput = 4 := by
    unfold ProductivityModel.totalBaseOutput; rw [finSum_two]
    change (1 : R) + 3 = 4; rw [add_comm']; rfl
  have hσ0 : M.share ⟨0, by decide⟩ = 1 / 4 := by
    unfold ProductivityModel.share; rw [htot]; rfl
  have h1mσ0 : (1 : R) - 1 / 4 = 3 / 4 := by
    apply mul_right_cancel (ne_of_gt h4)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h4), mul_div_cancel (ne_of_gt h4)]
    apply add_right_cancel (c := (1 : R)); rw [sub_add_cancel]; rfl
  have hnum : (100 : R) * 2 * (1 / 4) * (3 / 4) = 150 / 4 := by
    apply mul_right_cancel (ne_of_gt h4)
    rw [mul_div_cancel (ne_of_gt h4), mul_assoc', mul_div_cancel (ne_of_gt h4)]
    apply mul_right_cancel (ne_of_gt h4)
    rw [mul_assoc' ((100 : R) * 2 * (1 / 4)), mul_comm' (3 : R) 4, ← mul_assoc',
        mul_assoc' ((100 : R) * 2), mul_div_cancel (ne_of_gt h4), mul_one]
    change ofNat 100 * ofNat 2 * ofNat 3 = ofNat 150 * ofNat 4
    repeat rw [← ofNat_mul]
  have hrhsE0 : M.rhsE ⟨0, by decide⟩ = 150 / 7 := by
    unfold ProductivityModel.rhsE; rw [hσ0, h1mσ0]
    change (100 : R) * 2 * (1 / 4) * (3 / 4) / (1 / 4 + 2 * (3 / 4)) = 150 / 7
    have hden : (1 : R) / 4 + 2 * (3 / 4) = 7 / 4 := by
      apply mul_right_cancel (ne_of_gt h4)
      rw [right_distrib, mul_div_cancel (ne_of_gt h4), mul_assoc',
          mul_div_cancel (ne_of_gt h4), mul_div_cancel (ne_of_gt h4)]
      change ofNat 1 + ofNat 2 * ofNat 3 = ofNat 7; rw [← ofNat_mul, ← ofNat_add]
    rw [hnum, hden, div_eq_div_iff (ne_of_gt (div_pos h7 h4)) (ne_of_gt h7)]
    apply mul_right_cancel (ne_of_gt h4)
    rw [mul_assoc', mul_comm' (7 : R) 4, ← mul_assoc', mul_div_cancel (ne_of_gt h4),
        mul_assoc' (150 : R), mul_div_cancel (ne_of_gt h4)]
  have hrhsDom0 : M.rhsDom ⟨0, by decide⟩ = 30 := by
    unfold ProductivityModel.rhsDom; rw [hσ0, h1mσ0]
    change (100 : R) * 2 * (1 / 4) * (3 / 4) / (2 * (1 / 4) + 3 / 4) = 30
    have hden : (2 : R) * (1 / 4) + 3 / 4 = 5 / 4 := by
      apply mul_right_cancel (ne_of_gt h4)
      rw [right_distrib, mul_assoc', mul_div_cancel (ne_of_gt h4),
          mul_div_cancel (ne_of_gt h4), mul_div_cancel (ne_of_gt h4)]
      change ofNat 2 * ofNat 1 + ofNat 3 = ofNat 5; rw [← ofNat_mul, ← ofNat_add]
    rw [hnum, hden]
    apply mul_right_cancel (ne_of_gt (div_pos h5 h4))
    rw [mul_div_cancel (ne_of_gt (div_pos h5 h4))]
    apply mul_right_cancel (ne_of_gt h4)
    rw [mul_div_cancel (ne_of_gt h4), mul_assoc', mul_div_cancel (ne_of_gt h4)]
    change ofNat 150 = ofNat 30 * ofNat 5; rw [← ofNat_mul]
  have h150_lt_25 : (150 : R) / 7 < 25 := by
    rw [div_lt_iff h7]
    change ofNat 150 < ofNat 25 * ofNat 7; rw [← ofNat_mul]
    change ofNat 150 < ofNat (150 + 25); rw [ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := 25) (by decide)) (ofNat 150)
    rw [add_zero] at this; exact this
  have h25_lt_30 : (25 : R) < 30 := by
    change ofNat 25 < ofNat (25 + 5); rw [ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := 5) (by decide)) (ofNat 25)
    rw [add_zero] at this; exact this
  have hnotE : ¬ M.CondE := by
    intro hE
    have h0 := hE ⟨0, by decide⟩
    rw [hrhsE0] at h0
    change (25 : R) * 1 ≤ 150 / 7 at h0
    rw [mul_one] at h0
    exact not_le_of_lt h150_lt_25 h0
  have hnotNE : ¬ IsMixedNE M.firmGame (pureMixed (allD 2)) :=
    fun h => hnotE (M.prop_dominance_ii.mp h)
  have hgD : gain M.firmGame ⟨0, by decide⟩ (allD 2) < 0 := by
    rw [M.gain_formula, M.rivalsOutput_allD, M.kernel_at_allD, hrhsE0]
    change (2 - 1 : R) * (150 / 7 / 2 - 25 * 1 / 2) < 0
    have h21 : (2 - 1 : R) = 1 := by rw [two_eq_one_add_one, add_sub_cancel]
    rw [h21, one_mul', mul_one, sub_neg, div_lt_iff two_pos, div_mul_eq_mul_div,
        mul_div_cancel_right (ne_of_gt two_pos)]
    exact h150_lt_25
  have hgC : 0 < gain M.firmGame ⟨0, by decide⟩ (allC 2) := by
    rw [M.gain_formula, M.rivalsOutput_allC, M.kernel_at_allC, hrhsDom0]
    change 0 < (2 - 1 : R) * (30 / 2 - 25 * 1 / 2)
    have h21 : (2 - 1 : R) = 1 := by rw [two_eq_one_add_one, add_sub_cancel]
    rw [h21, one_mul', mul_one, sub_pos, div_lt_iff two_pos, div_mul_eq_mul_div,
        mul_div_cancel_right (ne_of_gt two_pos)]
    exact h25_lt_30
  exact ⟨hnotE, hnotNE, hgD, hgC⟩

/-- **Boundary witness for Proposition 9(iii) (false side of uniqueness):**
    With `n = 2, Q = (1,1), H = (1,1), α = 2, r = 3, c = 1`, weak `(E)` holds with
    equality (`c * H_i = 1 = rhsE i`), so `s^D` IS a NE, yet `s^C` is ALSO a NE,
    confirming uniqueness fails when `(E)` is not strict. -/
def boundaryModel : ProductivityModel 2 R where
  hn := Nat.le_refl 2
  Q := fun _ => 1
  H := fun _ => 1
  α := 2
  r := 3
  c := 1
  hQ := fun _ => zero_lt_one
  hH := fun _ => zero_lt_one
  hα := by rw [two_eq_one_add_one]; have := add_lt_add_left zero_lt_one (1 : R); rw [add_zero] at this; exact this
  hr := ofNat_pos (by decide)
  hc := zero_lt_one

theorem boundary_weak_E_not_unique :
    let M := boundaryModel (R := R)
    M.CondE ∧
    ¬ M.StrictCondE ∧
    IsMixedNE M.firmGame (pureMixed (allD 2)) ∧
    IsMixedNE M.firmGame (pureMixed (allC 2)) ∧
    ¬ (∀ σ, IsMixedNE M.firmGame σ → σ = pureMixed (allD 2)) := by
  intro M
  have h2 : (0 : R) < 2 := two_pos
  have h3 : (0 : R) < 3 := ofNat_pos (by decide)
  have htot : M.totalBaseOutput = 2 := by
    unfold ProductivityModel.totalBaseOutput; rw [finSum_two]
    exact two_eq_one_add_one.symm
  have hσ : ∀ i, M.share i = 1 / 2 := fun i => by
    unfold ProductivityModel.share; rw [htot]; rfl
  have h1mσ : (1 : R) - 1 / 2 = 1 / 2 := by
    apply add_right_cancel (c := (1 / 2 : R)); rw [sub_add_cancel, add_halves]
  have hrhsE : ∀ i, M.rhsE i = 1 := fun i => by
    unfold ProductivityModel.rhsE; rw [hσ i, h1mσ]
    change (3 : R) * 2 * (1 / 2) * (1 / 2) / (1 / 2 + 2 * (1 / 2)) = 1
    have hnum : (3 : R) * 2 * (1 / 2) * (1 / 2) = 3 / 2 := by
      rw [mul_assoc' (3 : R) 2 (1 / 2), mul_comm' (2 : R) (1 / 2), mul_div_cancel (ne_of_gt h2),
          mul_one, ← mul_div_assoc, mul_one]
    have hden : (1 / 2 : R) + 2 * (1 / 2) = 3 / 2 := by
      rw [mul_comm' (2 : R) (1 / 2), mul_div_cancel (ne_of_gt h2)]
      apply mul_right_cancel (ne_of_gt h2)
      rw [right_distrib, one_mul', mul_div_cancel (ne_of_gt h2), mul_div_cancel (ne_of_gt h2)]
      rw [add_comm']; rfl
    rw [hnum, hden, div_self (ne_of_gt (div_pos h3 h2))]
  have hE : M.CondE := fun i => by
    change (1 : R) * 1 ≤ M.rhsE i; rw [mul_one, hrhsE i]; exact le_refl' 1
  have hnotStrict : ¬ M.StrictCondE := fun hs => by
    have h0 := hs ⟨0, by decide⟩
    change (1 : R) * 1 < M.rhsE ⟨0, by decide⟩ at h0
    rw [mul_one, hrhsE] at h0; exact lt_irrefl 1 h0
  have hDne : IsMixedNE M.firmGame (pureMixed (allD 2)) := M.prop_dominance_ii.mpr hE
  have hCne : IsMixedNE M.firmGame (pureMixed (allC 2)) := by
    apply (thm_main_a_allC M.firmGame).mpr; intro i
    unfold gainAtC
    rw [M.gain_formula, M.rivalsOutput_allC, M.kernel_at_allC]
    have hrhsDom : M.rhsDom i = 1 := by
      unfold ProductivityModel.rhsDom; rw [hσ i, h1mσ]
      change (3 : R) * 2 * (1 / 2) * (1 / 2) / (2 * (1 / 2) + 1 / 2) = 1
      have hnum : (3 : R) * 2 * (1 / 2) * (1 / 2) = 3 / 2 := by
        rw [mul_assoc' (3 : R) 2 (1 / 2), mul_comm' (2 : R) (1 / 2), mul_div_cancel (ne_of_gt h2),
            mul_one, ← mul_div_assoc, mul_one]
      have hden : (2 : R) * (1 / 2) + 1 / 2 = 3 / 2 := by
        rw [mul_comm' (2 : R) (1 / 2), mul_div_cancel (ne_of_gt h2)]
        apply mul_right_cancel (ne_of_gt h2)
        rw [right_distrib, one_mul', mul_div_cancel (ne_of_gt h2), mul_div_cancel (ne_of_gt h2)]; rfl
      rw [hnum, hden, div_self (ne_of_gt (div_pos h3 h2))]
    rw [hrhsDom]
    change (2 - 1 : R) * (1 / 2 - 1 * 1 / 2) ≤ 0
    rw [mul_one, sub_self, mul_zero]; exact le_refl' 0
  have hnotUniq : ¬ (∀ σ, IsMixedNE M.firmGame σ → σ = pureMixed (allD 2)) := by
    intro h
    have heq := h (pureMixed (allC 2)) hCne
    have h0 := congrFun heq ⟨0, by decide⟩
    exact OrderedField.zero_ne_one h0.symm
  exact ⟨hE, hnotStrict, hDne, hCne, hnotUniq⟩

end ConcreteResults

section CompleteConvergence
variable {R : Type} [CompleteOrderedField R]

/-- **Section 4.2 (Convergence of the temptation ratio as `n → ∞`):**
    In any `CompleteOrderedField R` (Archimedean), holding `α > 1` and `κ > 0` fixed,
    `τ(n) = α*(n - 1)/(κ*(α + n - 1)) - 1` converges to `α/κ - 1` as `n → ∞`
    (with exact gap `α^2 / (κ * (α + n - 1))`). -/
theorem temptation_ratio_converges {α κ ε : R} (hα : 1 < α) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ N : Nat, 2 ≤ N ∧ ∀ n : Nat, N ≤ n →
      (α / κ - 1) - (α * ofNat (n - 1) / (κ * (α + ofNat (n - 1))) - 1) < ε := by
  have hαp : 0 < α := lt_trans zero_lt_one hα
  -- Pick N ≥ 2 with N - 1 > α^2 / (κ * ε) via Archimedean property
  obtain ⟨M, hM⟩ := archimedean (α * α / (κ * ε))
  refine ⟨M + 2, by omega, fun n hn => ?_⟩
  have hm_pos : 0 < n - 1 := by omega
  have hm_ge : M < n - 1 := by omega
  have hM_lt_m : (ofNat M : R) < ofNat (n - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hm_ge
    have hk' : n - 1 = M + (k + 1) := by omega
    rw [hk', ofNat_add]
    have := add_lt_add_left (ofNat_pos (R := R) (n := k + 1) (Nat.zero_lt_succ k)) (ofNat M)
    rw [add_zero] at this; exact this
  have hα_m_pos : 0 < α + ofNat (n - 1) := add_pos hαp (ofNat_pos hm_pos)
  have hden_pos : 0 < κ * (α + ofNat (n - 1)) := mul_pos hκ hα_m_pos
  -- Exact gap identity: (α/κ - 1) - (α*m/(κ*(α+m)) - 1) = α^2 / (κ*(α+m))
  have hgap : (α / κ - 1) - (α * ofNat (n - 1) / (κ * (α + ofNat (n - 1))) - 1) =
      α * α / (κ * (α + ofNat (n - 1))) := by
    have hsub1 : (α / κ - 1) - (α * ofNat (n - 1) / (κ * (α + ofNat (n - 1))) - 1) =
        α / κ - α * ofNat (n - 1) / (κ * (α + ofNat (n - 1))) := by
      repeat rw [sub_eq_add_neg]
      rw [neg_add_rev, neg_neg, add_assoc', add_comm' (-1 : R),
          add_assoc' _ (1 : R) (-1), add_neg, add_zero]
    rw [hsub1]
    apply mul_right_cancel (ne_of_gt hden_pos)
    rw [sub_mul, mul_div_cancel (ne_of_gt hden_pos), mul_div_cancel (ne_of_gt hden_pos),
        ← mul_assoc' (α / κ) κ (α + ofNat (n - 1)), mul_div_cancel (ne_of_gt hκ),
        left_distrib' α α (ofNat (n - 1)), add_sub_cancel]
  rw [hgap, div_lt_iff hden_pos]
  have hα2_lt : α * α / (κ * ε) < α + ofNat (n - 1) := by
    have h1 := lt_trans hM hM_lt_m
    have h2 : (ofNat (n - 1) : R) < α + ofNat (n - 1) := by
      have := add_lt_add_right hαp (ofNat (n - 1) : R); rw [zero_add'] at this; exact this
    exact lt_trans h1 h2
  have hmul := mul_lt_mul_of_pos_right hα2_lt (mul_pos hκ hε)
  rw [mul_div_cancel (ne_of_gt (mul_pos hκ hε))] at hmul
  have hrhs : (α + ofNat (n - 1)) * (κ * ε) = ε * (κ * (α + ofNat (n - 1))) := by
    rw [mul_comm' (α + ofNat (n - 1)) (κ * ε), mul_comm' κ ε, mul_assoc' ε κ]
  rw [hrhs] at hmul
  exact hmul

end CompleteConvergence
end Tragedy
