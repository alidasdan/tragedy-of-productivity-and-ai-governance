# Lean 4 formalization

This directory contains a self-contained Lean 4 formalization and machine-checked verification of all key results, supporting propositions, numerical illustrations, Table 2 Tragedy Index values, convergence limits, and bidirectional (`if and only if`) equivalences in the paper (see [`../doc/`](../doc/)). It has **zero external dependencies** (no Mathlib required), **zero `sorry`**, and **zero custom axioms**.

## Build & Verification

Toolchain pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`); `lake` comes with [elan](https://github.com/leanprover/elan), which fetches that version. Build and check with:

```bash
./verify.sh            # build, then check the axioms; a few seconds
./verify.sh --clean    # delete earlier build results first and rebuild everything
```

The script uses `lake` from the `PATH`, or the executable named by `LAKE=/path/to/lake`. It exits with status 0 only if all four of its checks pass:

1. **Build.** `lake build` completes with **0 errors** and **0 warnings**. Lean warns about any proof that contains `sorry`, so this also rules out `sorry` anywhere in the library.
2. **Axioms.** Each of the 59 theorems listed with `#print axioms` in [`Tragedy.lean`](Tragedy.lean) depends exclusively on standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`) — no `sorryAx` and no custom axioms.
3. **No axiom declarations.** No source file declares an axiom.
4. **Control.** The check of step 2, given a file with a planted `sorry` and a planted false axiom, names both.

Expected output: `Build completed successfully (16 jobs)`, `59 of 59 theorems: only standard axioms`, and `4 passed, 0 failed`. The output of each step is kept in `logs/`. Running `lake build` alone also builds the library and prints the axioms of each theorem, without checking them.

## Key Architectural Guarantees

1. **Concrete Dedekind-Complete Real Numbers ([`Tragedy/Real.lean`](Tragedy/Real.lean)):** Constructs `Real` from Cauchy sequences of rationals (`QWrap`) modulo equivalence and proves `CompleteOrderedField Real` (including Dedekind completeness via bisection, `Real.exists_lub`) without a single custom axiom. Every repeated-game, Tragedy Index, and convergence theorem is instantiated concretely over `Real` — ruling out vacuous satisfaction of `CompleteOrderedField R`.
2. **Full Textbook Private-History PPE ([`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean)):** `IsPPE` quantifies over arbitrary mixed behavioral deviations `PrivStrat R := PrivHist → R` conditioning on both own past actions and the full public signal history (`PrivHist := List (Action × Bool)`). `pub_osdp` proves the One-Shot Deviation Principle against all private-history strategies from continuity at infinity.
3. **Complete Table 2 & Fifth-Root Existence ([`Tragedy/TragedyIndex.lean`](Tragedy/TragedyIndex.lean)):** Proves existence and uniqueness of positive 5th roots in any `CompleteOrderedField R` (`exists_unique_fifth_root`), verifies every printed Table 2 Index value (exact `100` and `1,000`, nearest-integer rounding for all remaining entries, `10^(1/5) ∈ (1.58, 1.59)`, `10^(3/5) ∈ (3.98, 3.99)`), and proves the strict ranking and `Absent = 0` property.
4. **Harsher Punishment Without the Defector Floor ([`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean)):** Proves `harsher_punishment_sustains_cooperation` (and `harsher_punishment_real`): a 3-player game satisfying `IsMixedNE (allD)` and `(C4)` where the defector floor fails, `triggerStrat` is *not* a PPE at `δ = 7/10, ψ = 1/5`, yet a cyclic public strategy *is* a full textbook PPE sustaining permanent `s^C` on path.

## Module Overview

Total: 9,014 lines of pure Lean 4 across 7 source files (plus [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain) and the script [`verify.sh`](verify.sh)):

- [`Tragedy/OrderedField.lean`](Tragedy/OrderedField.lean) (1,545 lines): Ordered field and Dedekind-complete ordered field typeclasses, Archimedean property, geometric convergence $\delta^k \to 0$, genuine $\varepsilon$-$N$ infinite discounted averages (`discAvg`) with Bellman recursion, linearity, monotonicity, finite sums (`finSum`, `finSumOther`), and `OrderedField Rat`.
- [`Tragedy/Real.lean`](Tragedy/Real.lean) (1,024 lines): Axiom-free Cauchy-sequence construction of `Real` with `OrderedField Real` and `CompleteOrderedField Real` (`Real.exists_lub`).
- [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) (1,258 lines): $n$-player binary-action stage games, independent mixed-strategy expectations, Conditions `(C1)`–`(C4)`, Levels 1–2 (`level1_iff`), `condC2Weak_implies_defectorFloor`, Theorem 7(a)–(d), symmetric 2-player Prisoner's Dilemma ordering, Price of Anarchy counterexample + mixed-strategy certificate + welfare ratios, and the 3-player uniform-gain counterexample (`three_player_uniform_not_C3`).
- [`Tragedy/TragedyIndex.lean`](Tragedy/TragedyIndex.lean) (705 lines): Existence and uniqueness of positive 5th roots (`exists_unique_fifth_root`), Tragedy Index definition and properties (`product_of_intensities`, `absent_gives_zero`, `index_order_iff`), and full Table 2 arithmetic & strict ranking (`table2_exact`, `one_grade_up`, `ai_vs_next_highest`, `one_extreme_four_low`, `table2_all_values_and_ranking`).
- [`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean) (2,300 lines): Infinite-horizon discounted repeated games under both binary public-signal monitoring (full textbook private-history PPE) and perfect monitoring (SPE), One-Shot Deviation Principles (`pub_osdp`, `perf_osdp`), minmax bounds (`pub_minmax_ge_P`, `perf_minmax_ge_P`), Proposition 8(i)–(iii) (including $\tau$-form `prop_trigger_i_tau`, `grim_isSPE_iff`, `larger_surplus_easier`, `tau_below_one_not_enough`), and the 3-player cyclic harsher-punishment PPE theorem (`harsher_punishment_sustains_cooperation`).
- [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) (1,901 lines): $n$-firm productivity competition model with optional unit output cost $m \ge 0$, pure-algebra quasiconcavity of the market-share gain kernel, Proposition 9(i)–(iv), `productivity_minmax_ge_P`, Example 10 (`example_two_firm`), failure-of-`(E)` & boundary witnesses (`failure_of_E_not_dominant_C`, `boundary_weak_E_not_unique`), Corollary 11 (`cor_equal_productivity`, `cor_equal_productivity_max`), temptation ratio $\tau$ & $\varepsilon$-$N$ limit (`temptation_ratio_converges`), numerical illustrations, Proposition 12, and monotonicity + $\varepsilon$-$A$ limit in $\alpha$ (`restraint_gain_mono_alpha`, `restraint_gain_converges_alpha`).
- [`Tragedy.lean`](Tragedy.lean) (281 lines): Root library importing all 6 modules, concrete `Real` witnesses (`repeated_game_witnesses_real`, `harsher_punishment_real`, `table2_real`), and `#print axioms` verification for all 59 top-level theorems.

## Mapping from the Paper to Verified Lean Theorems

| Paper Result | Verified Lean Theorem(s) | File |
| :--- | :--- | :--- |
| **Dedekind completeness** (non-vacuity of `CompleteOrderedField`) | `Real.exists_lub` | [`Tragedy/Real.lean`](Tragedy/Real.lean) |
| **Theorem 7(a)**: Stage-game NE characterization of $s^D$ and $s^C$ | `thm_main_a_allD`, `thm_main_a_allC` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Theorem 7(b)**: `(C3) ∧ (C4) ⇒ Level 2` (unique NE in pure & mixed strategies) | `thm_main_b` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Theorem 7(c)**: Strict hierarchy — `(C1),(C2),(C4)` & Level 2 without `(C3)` | `thm_main_c` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Theorem 7(d)**: Symmetric anonymous games (`n ≥ 2`): `Level 2 ↔ (C3) ∧ (C4)` | `thm_main_d`, `thm_main_d_iff` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Section 3.2**: Negative externalities (`CondC2Weak`) ⇒ defector floor $U_i(D, s_{-i}) \ge P_i$ | `condC2Weak_implies_defectorFloor` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Section 3.7**: 2-player PD ($T > R > P > S$), PoA counterexample + mixed certificate, fraction lost, symmetric welfare ratio, 3-player counterexample | `symm_two_player_pd_iff`, `poa_counterexample`, `poa_mixed_certificate`, `fraction_lost_eq`, `symmetric_welfare_ratio`, `three_player_uniform_not_C3` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Section 5**: Level 1 characterization ($s^D$ is NE ∧ `(C4)`) | `level1_iff` | [`Tragedy/StageGame.lean`](Tragedy/StageGame.lean) |
| **Section 3.6 & Table 2**: Positive 5th roots, Tragedy Index formula, `Absent = 0`, order equivalence, all Table 2 rounded/exact values & strict ranking | `exists_unique_fifth_root`, `product_of_intensities`, `absent_gives_zero`, `index_order_iff`, `table2_exact`, `one_grade_up`, `ai_vs_next_highest`, `one_extreme_four_low`, `table2_all_values_and_ranking`, `table2_real` | [`Tragedy/TragedyIndex.lean`](Tragedy/TragedyIndex.lean) |
| **Proposition 8(i)**: Trigger PPE (against all private-history deviations) iff $(1-\delta)G_i \le \delta\psi_i v_i$ (equiv. $\tau_i \le \psi_i \frac{\delta}{1-\delta}$) | `pub_osdp`, `prop_trigger_i`, `prop_trigger_i_tau`, `trigger_ineq_tau_iff` | [`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean) |
| **Proposition 8(ii)**: Existence of cooperative PPE under $U_i(D, s_{-i}) \ge P_i$ | `prop_trigger_ii`, `repeated_game_witnesses_real` | [`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean) |
| **Proposition 8(iii)**: Existence of cooperative SPE & grim-trigger SPE under perfect monitoring | `prop_trigger_iii`, `grim_isSPE_iff`, `repeated_game_witnesses_real` | [`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean) |
| **After Prop 8**: Larger surplus eases cooperation; $\tau < 1$ alone is insufficient; harsher cyclic PPE sustains cooperation when trigger fails without defector floor | `larger_surplus_easier`, `tau_below_one_not_enough`, `harsher_punishment_sustains_cooperation`, `harsher_punishment_real` | [`Tragedy/RepeatedGame.lean`](Tragedy/RepeatedGame.lean) |
| **Proposition 9(i)**: Defection strictly raises market share | `prop_dominance_i` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Proposition 9(ii)** (+ output-cost $m \ge 0$): $s^D$ is NE iff Condition `(E)` | `prop_dominance_ii`, `prop_dominance_ii_withCost` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Proposition 9(iii)** (+ output-cost $m \ge 0$): $s^D$ is unique NE (pure/mixed) iff strict `(E)` | `prop_dominance_iii`, `prop_dominance_iii_withCost`, `boundary_weak_E_not_unique` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Proposition 9(iv)** (+ output-cost $m \ge 0$): Strict dominance for $\sigma_i \le 1/2$ and $\sigma_i > 1/2$ | `prop_dominance_iv_endpoints`, `prop_dominance_iv_le_half`, `prop_dominance_iv_gt_half` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Minmax applicability** (Section 4.2): $U_{F,i}(D, s_{-i}) \ge P_i$ holds automatically | `productivity_minmax_ge_P` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Example 10** & failure of `(E)` | `example_two_firm`, `failure_of_E_not_dominant_C` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Corollary 11**: Equal output per hour threshold (all firms & largest-firm form) | `cor_equal_productivity`, `cor_equal_productivity_max` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Section 4.2 Temptation ratio**, limit $\tau(n) \to \alpha/\kappa - 1$, & numerical illustrations | `temptation_ratio_identical`, `temptation_ratio_properties`, `temptation_ratio_converges`, `numerical_illustrations` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |
| **Proposition 12** & **Section 4.3.4**: Firm/worker Pareto dominance + output-cost $m \ge 0$ + monotonicity & limit in $\alpha$ | `prop_pareto_productivity`, `prop_pareto_firms_withCost`, `restraint_gain_mono_alpha`, `restraint_gain_converges_alpha` | [`Tragedy/Productivity.lean`](Tragedy/Productivity.lean) |

## Bidirectional (`if and only if`) Direction-by-Direction Audit

Every `if and only if` (`↔`) statement in the paper is proved in **both** directions (`→` and `←`) in Lean. The final column lists actual proved theorems that instantiate the equivalences (true/false witnesses for Theorem 7(a)/(d), Level 1, Proposition 8(i)–(iii) over `Real`, and Proposition 9(ii)–(iv), plus true-side / strict-ranking / numerical instantiations for the remaining rows):

| Paper Claim | Lean Theorem (`↔`) | Forward (`→`) | Converse (`←`) | Concrete Witnesses / Instantiations |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 7(a) — $s^D$ NE** | `thm_main_a_allD` | `IsMixedNE G (allD) → ∀ i, g_i(s^D) ≥ 0` | `(∀ i, g_i(s^D) ≥ 0) → IsMixedNE G (allD)` | True: `example_two_firm`, `boundary_weak_E_not_unique`, `harsher_punishment_real`; False: `failure_of_E_not_dominant_C` |
| **Theorem 7(a) — $s^C$ NE** | `thm_main_a_allC` | `IsMixedNE G (allC) → ∀ i, G_i ≤ 0` | `(∀ i, G_i ≤ 0) → IsMixedNE G (allC)` | True: `boundary_weak_E_not_unique`; False (`0 < gain` at `s^C`): `failure_of_E_not_dominant_C` |
| **Theorem 7(d) — Identical-player Level 2 equivalence** | `thm_main_d_iff` (+ `thm_main_d`: unique pure `s^D` NE → `CondC3`) | `Level2 G → CondC3 G ∧ CondC4 G` (symmetric anonymous games, `n ≥ 2`) | `CondC3 G ∧ CondC4 G → Level2 G` | True (`CondC3 ∧ CondC4` on symmetric 2-player game): `poa_counterexample`; False (`¬ CondC3`): `three_player_uniform_not_C3` |
| **Section 3.7 — 2-player PD ordering** | `symm_two_player_pd_iff` | `CondC3 ∧ CondC4 → T > R > P > S` | `T > R > P > S → CondC3 ∧ CondC4` | True: `poa_counterexample` (`T = 10 > R = 3 > P = 1 > S = 0`) |
| **Section 5 — Level 1** | `level1_iff` | `Level1 G → (∀ i, g_i(s^D) ≥ 0) ∧ CondC4 G` | `((∀ i, g_i(s^D) ≥ 0) ∧ CondC4 G) → Level1 G` | True: `thm_main_c`, `example_two_firm`, `harsher_punishment_real`; False: `failure_of_E_not_dominant_C` |
| **Section 3.6 — Tragedy Index order** | `TragedyIndex.index_order_iff` | `S1 < S2 → indexOfSum S1 < indexOfSum S2` | `indexOfSum S1 < indexOfSum S2 → S1 < S2` | Concrete strict chain in `table2_all_values_and_ranking` / `table2_real` |
| **Proposition 8(i) — Trigger PPE (raw & $\tau$ forms)** | `prop_trigger_i`, `prop_trigger_i_tau`, `trigger_ineq_tau_iff` | `IsPPE triggerStrat → ∀ i, (1-δ)G_i ≤ δψ_i v_i` (equiv. `τ_i ≤ ψ_i δ/(1-δ)`) | `(∀ i, (1-δ)G_i ≤ δψ_i v_i) → IsPPE triggerStrat` (against all `PrivStrat`) | Over `Real`: True at `δ = 9/10`, False at `δ = 1/10` (`repeated_game_witnesses_real`), False in `harsher_punishment_real` |
| **Proposition 8(ii) — Cooperative PPE existence** | `prop_trigger_ii` | `(∃ PPE with s^C on path) → ∀ i, (1-δ)G_i ≤ δψ_i v_i` (under floor) | `(∀ i, (1-δ)G_i ≤ δψ_i v_i) → ∃ PPE with s^C on path` | Over `Real`: True at `δ = 9/10`, False at `δ = 1/10` (`repeated_game_witnesses_real`); floor necessity shown by `harsher_punishment_real` |
| **Proposition 8(iii) — Cooperative SPE & Grim SPE** | `prop_trigger_iii`, `grim_isSPE_iff` | `(∃ SPE with s^C on path) → ∀ i, (1-δ)G_i ≤ δ v_i` (and `IsSPE grimStrat → ...`) | `(∀ i, (1-δ)G_i ≤ δ v_i) → ∃ SPE with s^C on path` (`grimStrat`) | Over `Real`: True at `δ = 1/2`, False at `δ = 1/5` (`repeated_game_witnesses_real`) |
| **Proposition 9(ii) — Productivity $s^D$ NE (+ cost $m \ge 0$)** | `prop_dominance_ii`, `prop_dominance_ii_withCost` | `IsMixedNE (allD) → CondE` | `CondE → IsMixedNE (allD)` | True: `example_two_firm`, `boundary_weak_E_not_unique`; False: `failure_of_E_not_dominant_C` |
| **Proposition 9(iii) — Productivity unique NE (+ cost $m \ge 0$)** | `prop_dominance_iii`, `prop_dominance_iii_withCost` | `(s^D is unique pure/mixed NE) → StrictCondE` | `StrictCondE → (s^D is unique pure/mixed NE)` | True: `example_two_firm`; False (weak `(E)` boundary): `boundary_weak_E_not_unique` |
| **Proposition 9(iv) — Productivity strict dominance** | `prop_dominance_iv_le_half`, `prop_dominance_iv_gt_half` | `(∀ s, 0 < gain_i s) → cH_i + αmQ_i < rhsE i` ($\sigma_i \le 1/2$) / `cH_i + αmQ_i < rhsDom i` ($\sigma_i > 1/2$) | Converse for both regimes (any $m \ge 0$, including $m = 0$) | True/False split between Firm 0 ($\sigma_0 = 3/4$) and Firm 1 ($\sigma_1 = 1/4$) in `example_two_firm` |
| **Corollary 11 — Equal productivity threshold** | `cor_equal_productivity`, `cor_equal_productivity_max` | `StrictCondE → κ < 1 ∧ ∀ i, σ_i < α(1-κ)/(α(1-κ)+κ)` (and largest-firm `σ_m` form) | Converse for both all-firm and largest-firm forms | Instantiated in `numerical_illustrations` (`6/7`, `3/11`) |
| **Section 4.2 — Trigger $\delta$ threshold** | `temptation_ratio_properties` | `τ ≤ ψ · δ/(1-δ) ↔ τ/(τ+ψ) ≤ δ` (for `τ > 0, ψ > 0, 0 ≤ δ < 1`) | Both directions proved directly | Instantiated at `ψ = 1` in `numerical_illustrations` (`τ = 38/7`, `δ ≥ 38/45`) |

## Axiom Verification Output

Every one of the 59 theorems checked in [`Tragedy.lean`](Tragedy.lean) depends exclusively on standard Lean 4 axioms:

- `symm_two_player_pd_iff`, `poa_counterexample`, `larger_surplus_easier`: `[propext]` (3 theorems)
- `three_player_uniform_not_C3`: `[propext, Quot.sound]` (1 theorem)
- All remaining 55 top-level theorems (including `Real.exists_lub`, `pub_osdp`, `prop_trigger_i`–`iii`, `harsher_punishment_real`, `repeated_game_witnesses_real`, `table2_real`, `prop_dominance_i`–`iv`, `cor_equal_productivity_max`, `temptation_ratio_converges`, `restraint_gain_converges_alpha`): `[propext, Classical.choice, Quot.sound]`

## Numbering and the Dafny development

Result and section numbers are those of the paper in [`../doc/`](../doc/). An
independent Dafny development of the same results is in
[`../dafny/`](../dafny/).
