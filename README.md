# The Tragedy of Productivity and AI Governance: Machine-Checked Proofs in Dafny and Lean 4

Formal proofs of the theoretical results of the paper

> Ali Dasdan, *The Tragedy of Productivity: A Unified Framework for Diagnosing
> Coordination Failures in Labor Markets and AI Governance*,
> [arXiv:2512.05995](https://arxiv.org/abs/2512.05995).

Every numbered result of the paper is proved in [Lean 4](https://lean-lang.org)
and, in a separate and independent development, in [Dafny](https://dafny.org),
the latter with the qualifications described
[below](#what-machine-checked-does-and-does-not-mean-here). Every "if and only
if" is proved in both directions.

| Directory | Contents |
|---|---|
| [`dafny/`](dafny/) | Dafny proofs and negative controls in [`src/`](dafny/src/), and a script that runs them |
| [`lean/`](lean/) | Lean 4 formalization in [`src/`](lean/src/), with no external dependencies, and a script that builds and checks it |
| [`doc/`](doc/) | The paper (PDF) |

## Which version of the paper

The proofs follow the statements and the numbering of the version of the
paper in `doc/`. Earlier arXiv versions (v1 to v3) state the main theorem
differently and number the results differently; the paper's Remark
(Correction) explains the change.

## What is proved

| Result in the paper | Dafny (`dafny/src/`) | Lean (`lean/src/`) |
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
| Tragedy Index (Section 3.6, Table 3): the formula and every printed value | `Measures.dfy`: `IndexTable_Exact`, `IndexTable_Rounded`, `IndexTable_Ranking` | `TragedyIndex.lean`: `index_table_all_values_and_ranking` |
| Game-theoretic measures (Section 3.7) and the numerical illustrations of Section 4.2 | `Measures.dfy`, `Theorem7cd.dfy`, `ProductivityCorollary.dfy` | `StageGame.lean`, `Productivity.lean` |

The README of each directory gives the complete list, including the
statements made in the text between the numbered results.
The table of Index values is Table 3 of the paper, which the proofs call the
Index table, as the paper notes: the lemmas and theorems about it are named
`IndexTable_...` in Dafny and `index_table_...` in Lean, so that their names
do not depend on the number of the table.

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
./verify.sh            # rebuild from the sources, then check the axioms; a few seconds
```

The script uses `lake` from the `PATH`, or the executable named by
`LAKE=/path/to/lake`. Every run deletes the results of earlier builds and
rebuilds from the sources. It exits with status 0 only if the library builds with
no error and no warning, each of the 59 listed theorems depends on no axiom
other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`),
no source file declares an axiom, and the axiom check flags a planted `sorry`
and a planted axiom. Expected: `4 passed, 0 failed`. Running `lake build`
alone also builds the library and prints the axioms of each theorem, without
checking them.

## What "machine-checked" does and does not mean here

- **The two developments are independent.** They were written separately,
  with different definitions, and neither uses the other. They agree on every
  result that both contain.
- **The Lean development proves the analytic facts it needs.** It constructs
  the real numbers, proves that they are complete, and from that the existence
  of discounted values and of positive fifth roots. It uses only Lean's
  standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`),
  with no `sorry` and no added axiom.
- **The Dafny development has one stated boundary.** Two textbook facts of
  real analysis are not proved in it: that a bounded discounted sum has a
  value (Proposition 8) and that a positive number has a fifth root (the
  Index). Proposition 8 is proved with truncated values, which needs neither;
  its formulation with infinite-horizon discounted values carries the explicit
  hypothesis that those values exist. The Index results (uniqueness, order,
  rounding of each printed value) hold for any positive root of the defining
  equation; that such a root exists in general is not proved, and the exact
  integer roots are exhibited. `dafny/README.md` describes this exactly. The
  files contain no `assume` and no axiom.
- **Negative controls.** `dafny/src/NegativeControls.dfy` holds sixteen false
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
