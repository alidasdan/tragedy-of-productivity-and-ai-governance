# The Tragedy of Productivity and AI Governance: machine-checked proofs

Formal proofs of the theoretical results of the paper

> Ali Dasdan, *The Tragedy of Productivity: A Unified Framework for Diagnosing
> Coordination Failures in Labor Markets and AI Governance*,
> [arXiv:2512.05995](https://arxiv.org/abs/2512.05995).

Every numbered result of the paper is proved twice, in two independent
developments: once in [Dafny](https://dafny.org) and once in
[Lean 4](https://lean-lang.org). Every "if and only if" is proved in both
directions.

| Directory | Contents |
|---|---|
| [`dafny/`](dafny/) | Dafny proofs, a script that runs them, and negative controls |
| [`lean/`](lean/) | Lean 4 formalization, with no external dependencies |
| [`doc/`](doc/) | The paper (PDF) |

## Which version of the paper

The proofs follow the statements and the numbering of the version of the
paper in `doc/`. Earlier arXiv versions (v1 to v3) state the main theorem
differently and number the results differently; the paper's Remark
(Correction) explains the change.

## What is proved

| Result in the paper | Dafny (`dafny/`) | Lean (`lean/V5Lean/`) |
|---|---|---|
| Theorem 7(a): when universal defection, and when universal cooperation, is a Nash equilibrium | `Games.dfy`: `Thm7a_AllDefect`, `Thm7a_AllCooperate` | `StageGame.lean`: `thm_main_a_allD`, `thm_main_a_allC` |
| Theorem 7(b): dominance and Pareto-inefficiency give a unique equilibrium, in pure or mixed strategies, that is strict and Pareto-dominated | `Games.dfy`: `Thm7b` | `StageGame.lean`: `thm_main_b` |
| Theorem 7(c): the converse of (b) fails in general | `Theorem7cd.dfy`: `Thm7c` | `StageGame.lean`: `thm_main_c` |
| Theorem 7(d): for identical players the two conditions are also necessary | `Theorem7cd.dfy`: `Thm7d`, `Thm7d_Iff` | `StageGame.lean`: `thm_main_d`, `thm_main_d_iff` |
| Proposition 8(i): the trigger arrangement is a perfect public equilibrium exactly when the stated inequality holds | `PublicMonitoring.dfy`: `Prop8_i`, `Prop8_i_TauForm` | `RepeatedGame.lean`: `prop_trigger_i`, `prop_trigger_i_tau` |
| Proposition 8(ii): permanent cooperation in some perfect public equilibrium | `PublicMonitoring.dfy`: `Prop8_ii` | `RepeatedGame.lean`: `prop_trigger_ii` |
| Proposition 8(iii): permanent cooperation in some subgame-perfect equilibrium when actions are observed | `PerfectMonitoring.dfy`: `Prop8_iii` | `RepeatedGame.lean`: `prop_trigger_iii`, `grim_isSPE_iff` |
| Proposition 9(i) to (iv): the productivity model; condition (E), uniqueness, dominance | `ProductivityModel.dfy`: `Prop9_i`, `Prop9_ii`, `Prop9_iii`, `Prop9_iv` | `Productivity.lean`: `prop_dominance_i`, `prop_dominance_ii`, `prop_dominance_iii`, `prop_dominance_iv_le_half`, `prop_dominance_iv_gt_half` |
| Example 10: uniqueness without dominance | `ProductivityExample.dfy`: `Example10` | `Productivity.lean`: `example_two_firm` |
| Corollary 11: equal output per hour | `ProductivityCorollary.dfy`: `Corollary11` | `Productivity.lean`: `cor_equal_productivity`, `cor_equal_productivity_max` |
| Proposition 12: universal restraint Pareto-dominates universal expansion for firms and workers | `ProductivityModel.dfy`: `Prop12` | `Productivity.lean`: `prop_pareto_productivity` |
| Tragedy Index (Section 3.6, Table 2): the formula and every printed value | `Measures.dfy`: `Table2_Exact`, `Table2_Rounded`, `Table2_Ranking` | `TragedyIndex.lean`: `table2_all_values_and_ranking` |
| Game-theoretic measures (Section 3.7) and the numerical illustrations of Section 4.2 | `Measures.dfy`, `Theorem7cd.dfy`, `ProductivityCorollary.dfy` | `StageGame.lean`, `Productivity.lean` |

The README of each directory gives the complete list, including the
statements made in the text between the numbered results.

## Running the proofs

**Dafny** (checked with Dafny 4.11.0, which ships with the Z3 solver it needs;
see the [Dafny releases](https://github.com/dafny-lang/dafny/releases)):

```sh
cd dafny
./verify.sh            # every proof file, then the negative controls; about a minute
./verify.sh --strict   # also checks every assertion in isolation; a few minutes
```

The script uses `dafny` from the `PATH`, or the executable named by
`DAFNY=/path/to/dafny`. It exits with status 0 only if every proof file
verifies without an error, warning or time-out and every negative control is
rejected. Expected: 660 checks verified, 0 errors, across 12 files, and 16 of
16 negative controls rejected.

**Lean** (toolchain pinned to Lean 4.36.0 in `lean/lean-toolchain`; install
[elan](https://github.com/leanprover/elan) and it fetches that version):

```sh
cd lean
lake build
```

Expected: `Build completed successfully`, with no error or warning. The build
also prints the axioms that each of the 59 listed theorems depends on: only
Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What "machine-checked" does and does not mean here

- **The two developments are independent.** They were written separately,
  with different definitions, and neither uses the other. They agree on every
  result that both contain.
- **The Lean development is complete from first principles.** It constructs
  the real numbers and proves that they are complete, so nothing about them is
  assumed. It contains no `sorry` and no added axiom.
- **The Dafny development has one stated boundary.** Dafny cannot prove two
  standard facts of real analysis: that a bounded discounted sum has a value
  (used for Proposition 8) and that a positive number has a fifth root (used
  for the Index). The Dafny proofs of Proposition 8 are stated with truncated
  values, and with the textbook definition under the explicit hypothesis that
  discounted values exist; `dafny/README.md` describes this exactly. It
  contains no `assume` and no axiom.
- **Negative controls.** `dafny/NegativeControls.dfy` holds sixteen false
  variants of the results, each with a hypothesis dropped or a conclusion
  strengthened. The script requires Dafny to reject every one, and each is
  paired with a proved counterexample.
- **A proof assistant checks proofs, not meanings.** That the formal
  statements say what the paper says was checked by reading them against the
  paper, clause by clause; no machine checks that step.
- **What is not a formal result is not proved.** The paper marks its
  hypotheses, conjectures, qualitative assessments and empirical discussion as
  such; none of them is covered here.

## Acknowledgement

The proofs were developed with AI assistance (Claude, Codex and Gemini), as
acknowledged in the paper. Responsibility for any error is the author's.

## Citation

```bibtex
@misc{dasdan2025tragedy,
  author        = {Ali Dasdan},
  title         = {The Tragedy of Productivity: A Unified Framework for Diagnosing
                   Coordination Failures in Labor Markets and AI Governance},
  year          = {2025},
  eprint        = {2512.05995},
  archivePrefix = {arXiv}
}
```

## License

MIT; see [`LICENSE`](LICENSE).
