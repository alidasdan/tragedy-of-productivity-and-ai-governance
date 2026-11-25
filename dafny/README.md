# Dafny proofs

Dafny proofs of every formal result in the paper (see `../doc/`), with both directions of
every "if and only if", subject to one stated boundary: two facts of real
analysis (that a bounded discounted sum has a value, and that a positive
number has a fifth root) are not proved in this Dafny development.
They touch Proposition 8 and the Index arithmetic only; see "Statement audit"
and "What is not proved here".

The proof files are in [`src/`](src/); the file names below refer to that
directory. Run everything:

```sh
./verify.sh            # about 1 minute
./verify.sh --strict   # also checks every assertion in isolation, about 3 minutes
```

The script uses `dafny` from the `PATH` (override with
`DAFNY=/path/to/dafny`). It exits 0 only if every proof file verifies with no
error, warning or time-out and every negative control is rejected.

Result with Dafny 4.11.0: **660 checks verified, 0 errors**
across 12 files; strict mode passes; **16 of 16 negative controls rejected**,
each because its postcondition cannot be proved (no other error, no
time-out). No `assume`, no axioms. Logs of every run are written to `logs/`.

An independent formalization in Lean 4 is in `../lean/` (see the end of this
file).

## What is proved, by result

Numbers are those of the paper in `../doc/`. "Both" means the result is
an equivalence and each direction is proved.

| Result in the paper | File | Main lemma(s) | Directions |
|---|---|---|---|
| Theorem 7(a): s^D is a Nash equilibrium iff g_i(s^D_-i) >= 0 for all i; s^C iff G_i <= 0 | `Games.dfy` | `Thm7a_AllDefect`, `Thm7a_AllCooperate`, `NashPure` | both, for each of the two |
| Theorem 7(b): C3 and C4 give a unique equilibrium (pure or mixed), strict, Pareto-dominated | `Games.dfy` | `Thm7b`, `Thm7b_Unique`, `Thm7b_Strict` | implication |
| Theorem 7(c): level 2 without C3 | `Theorem7cd.dfy` | `Thm7c` | example |
| Theorem 7(d): identical players, unique pure equilibrium gives C3; level 2 iff C3 and C4 | `Theorem7cd.dfy` | `Thm7d`, `Thm7d_Iff`, `Thm7d_PureIff` | both |
| Proposition 8(i): trigger arrangement is a perfect public equilibrium iff (1-delta) G_i <= delta psi_i v_i; the tau form | `PublicMonitoring.dfy` | `Prop8_i`, `Prop8_i_TauForm` | both |
| Proposition 8(ii): with the floor U_i(D, s_-i) >= P_i, a PPE with permanent s^C exists iff the same inequality | `PublicMonitoring.dfy` | `Prop8_ii` | both |
| Proposition 8(iii): observed actions, an SPE with permanent s^C exists iff (1-delta) G_i <= delta v_i | `PerfectMonitoring.dfy` | `Prop8_iii`; `GrimIsSPEIff` (the arrangement of the proof itself, without the floor) | both |
| After Proposition 8: without the floor, harsher punishments may sustain cooperation where the trigger arrangement does not | `HarsherPunishment.dfy` | `HarsherPunishmentSustainsCooperation` | example (three players, due to Codex) |
| After Proposition 8: negative externalities give the floor | `Games.dfy`, `PublicMonitoring.dfy` | `NegativeExternalitiesGiveFloor`, `ExternalitiesGiveDefectorFloor` | implication |
| Section 3.6: a larger surplus makes the inequality easier | `PublicMonitoring.dfy` | `LargerSurplusEasier` | implication |
| Section 3.6 and Table 3: the Index equals ten to the average grade; every printed Index value; one grade is a factor of about 1.58; AI governance about four times the next cases; one Extreme with four Lows; Absent gives zero; ranking | `Measures.dfy` | `ProductOfIntensities`, `IndexTable_GradeSums`, `IndexTable_Exact`, `IndexTable_Rounded`, `OneGradeUp`, `AIAgainstNextHighest`, `OneExtremeFourLow`, `AbsentGivesZero`, `IndexOrder`, `IndexTable_Ranking` | arithmetic |
| Section 3.7: symmetric two-player game, C3 and C4 iff T > R > P > S | `Theorem7cd.dfy` | `TwoPlayerPDOrdering` | both |
| Section 3.7: Price of Anarchy example (ratio 3, PoA 5); lost fraction 1 - 1/PoA; R/P; tau = G/v; tau < 1 is not enough | `Measures.dfy` | `PriceOfAnarchyExample`, `PriceOfAnarchyMixed`, `FractionLost`, `SymmetricWelfareRatio`, `TauIsGainOverSurplus`, `TauBelowOneIsNotEnough` | arithmetic |
| Section 4.2: the displayed formula for g_i(x) | `ProductivityAlgebra.dfy` | `GainDisplayed`, `GainSign` | identity |
| Proposition 9(i): expanding gives a higher share | `ProductivityModel.dfy` | `Prop9_i` | implication |
| Proposition 9(ii): s^D is an equilibrium iff (E) for every firm | `ProductivityModel.dfy` | `Prop9_ii` | both |
| Proposition 9(iii): s^D is the unique equilibrium (pure or mixed) iff (E) strict for every firm | `ProductivityModel.dfy` | `Prop9_iii`, `Prop9_iii_Sufficient`, `Prop9_iii_SecondEquilibrium` | both |
| Proposition 9(iv): dominance iff g_i > 0 at the two extreme profiles; the share forms; "stronger" | `ProductivityModel.dfy` | `Prop9_iv`, `AtMostOneBig` | both |
| After Proposition 9: failure of (E) for a firm; restraint need not be dominant | `ProductivityModel.dfy`, `ProductivityExample.dfy` | `FailureOfE`, `FailureWitness` | implication, example |
| Example 10 | `ProductivityExample.dfy` | `Example10`, `ExamplePreferences` | example |
| Corollary 11 and its two numbers (about 0.86 and 0.27) | `ProductivityCorollary.dfy` | `Corollary11`, `Corollary11_Numbers` | both |
| Temptation ratio in the model: formula, rises with n toward alpha/kappa - 1, delta >= tau/(tau+psi), the example 38/7 and 38/45 | `ProductivityCorollary.dfy` | `TauFormula`, `TauInTheGame`, `IdenticalFirmsTemptation`, `TauIncreasing`, `TauBelowLimit`, `TauApproachesLimit`, `DeltaThreshold`, `TauExample`, `TriggerInTheProductivityGame` | both where an equivalence is stated |
| Output-proportional cost m | `ProductivityCorollary.dfy` | `OutputCostIsReplacedBill`, `OutputCost` | both (through Proposition 9) |
| Workers' loss under expansion; Proposition 12 | `ProductivityModel.dfy` | `WorkerSurplus`, `FirmSurplus`, `Prop12`, `ProductivityLevel2` | implication |
| Section 4.3.4: gains from restraint increase with alpha toward c H_i and beta H_i | `ProductivityCorollary.dfy` | `RestraintGainIncreasing`, `RestraintGainApproaches` | implication |
| Section 5, scope paragraph: level 1 exactly when g_i(s^D_-i) >= 0 and v_i > 0; C3 gives level 2; G_i <= 0 makes s^C an equilibrium as well | `Games.dfy` | `Level1Iff`, `Thm7b_Unique`, `Thm7a_AllCooperate` | both for the first |
| Section 5: with more than two actors the two uniform comparisons do not give C3 | `Theorem7cd.dfy` | `ThreePlayerWitness` | example |
| Proposition 8 is not vacuous (a concrete game; equilibrium for a patient discount factor, none for an impatient one) | `Witnesses.dfy` | `PublicWitness`, `PerfectWitness` | example |

`Repeated.dfy` holds the general machinery behind Proposition 8 (see below).
`NegativeControls.dfy` holds 16 false variants (a hypothesis dropped or a
conclusion strengthened); each must fail to verify because its postcondition
cannot be proved. A time-out, a failed precondition or an ill-formed
expression is treated as inconclusive and fails the check. A failure to verify shows only that Dafny cannot prove the variant.
Each control is therefore paired with a proved lemma that refutes it:

| Control | Refuted by |
|---|---|
| NC01 level 2 gives C3 | `Thm7c` |
| NC02 unique pure equilibrium gives C3 without identical players | `UniquePureWithoutC3` |
| NC03 two uniform comparisons give C3 (three players) | `ThreePlayerWitness` |
| NC04 C4 gives level 1 | `C4WithoutLevel1` |
| NC05 s^C an equilibrium when every gain is non-negative | `PositiveGainBreaksCooperation` |
| NC06 Proposition 8(i) without psi | `DetectionProbabilityMatters` |
| NC07 the trigger arrangement is always an equilibrium | `PublicWitness` |
| NC08 observed actions need the public-signal inequality | `ObservedActionsDoBetter` |
| NC09 weak (E) gives uniqueness | `WeakEWithoutUniqueness` |
| NC10 strict (E) gives dominance | `Example10` |
| NC11 Corollary 11 without kappa < 1 | `KappaBelowOneIsNeeded` |
| NC12 tau falls with n | `TauIncreasing` |
| NC13 cooperation maximizes welfare in the PoA example | `PriceOfAnarchyExample` |
| NC14 one grade doubles the Index | `OneGradeUp` |
| NC15 a wrong Index value | `IndexTable_Rounded` |
| NC16 the large firm of Example 10 gains by expanding alone | `ExampleExtremeGains` |

## Statement audit: is each result proved as stated?

To make sure that no equivalence is proved in one direction only, each
numbered result was compared clause by clause with the `requires` and
`ensures` of its lemma. In Dafny an
`ensures A <==> B` is a single obligation: it cannot be discharged in one
direction. "Hypotheses" compares what the lemma assumes with what the paper
assumes; "both outcomes" names proved examples in which the two sides of the
equivalence are both true and both false, so that it is not true vacuously.

| Result, as stated in the paper | Formal statement | Directions | Hypotheses against the paper | Both outcomes |
|---|---|---|---|---|
| 7(a) s^D is a Nash equilibrium iff g_i(s^D_-i) >= 0 for every player | `Thm7a_AllDefect`: `IsNash(Pure(AllD)) <==> forall i, Gain(U,i,AllD) >= 0` | iff | none (weaker than the paper's C1-C2) | `PD2Facts`; `FailureOfE` |
| 7(a) s^C is a Nash equilibrium iff G_i <= 0 for every player | `Thm7a_AllCooperate` | iff | none | `PositiveGainBreaksCooperation` (false side) |
| 7(b) C3 and C4 imply: s^D unique equilibrium in pure or mixed strategies; strict; Pareto-dominated; level 2 | `Thm7b`: `Level2`, every unilateral deviation to q < 1 strictly worse, `U_i(s^C) > U_i(s^D)` | implication, as stated | n >= 2, C3, C4: the paper's | `PriceOfAnarchyExample` |
| 7(c) the converse of (b) is false: level 2 without dominance for every player | `Thm7c`: `NegativeExternalities`, `Level2`, `!C3` for the paper's game | example, as stated | the game is shown to satisfy C1 and C2 | — |
| 7(d) identical players: unique pure equilibrium s^D implies C3 | `Thm7d` | implication, as stated | n >= 2, symmetric anonymous: the paper's | — |
| 7(d) identical players: level 2 iff C3 and C4 | `Thm7d_Iff` | iff | same | `PriceOfAnarchyExample`; `ThreePlayerWitness` |
| 8(i) trigger arrangement is a PPE iff (1-delta) G_i <= delta psi_i v_i for every i; equivalently tau_i <= psi_i delta/(1-delta) | `Prop8_i`, `Prop8_i_TauForm`; textbook definition: `Prop8_i_Textbook` | iff | s^D a stage equilibrium, v_i > 0, 0 <= delta < 1, the signal: the paper's. Payoff bounds always exist (`BoundsExist`) | `PublicWitness` (delta 0.9 and 0.1) |
| 8(ii) with U_i(D,s_-i) >= P_i: a PPE with s^C in every period exists iff the same inequality | `Prop8_ii`; `Prop8_ii_Textbook` | iff | adds the floor: the paper's | `PublicWitness` |
| 8(iii) observed actions, same floor: an SPE with s^C in every period exists iff (1-delta) G_i <= delta v_i | `Prop8_iii`; `Prop8_iii_Textbook` | iff | the paper's | `PerfectWitness` (delta 0.5 and 0.2) |
| 9(i) expanding yields a strictly higher market share against every profile | `Prop9_i` | as stated | the model's (n >= 2, Q, H, r, c > 0, alpha > 1) | — |
| 9(ii) s^D is a Nash equilibrium iff (E) for every firm | `Prop9_ii` | iff | the model's | `Example10`; `FailureWitness` |
| 9(iii) s^D is the unique equilibrium, pure or mixed, iff (E) strict for every firm | `Prop9_iii` | iff | the model's | `Example10`; `WeakEWithoutUniqueness` |
| 9(iv) dominant iff g_i > 0 at the two extreme profiles; for sigma_i <= 1/2 this is strict (E); for sigma_i > 1/2 it is the displayed inequality, which is stronger | `Prop9_iv` (four clauses) | iff, iff, iff, implication | the model's | `Example10` (firm 2 dominant, firm 1 not) |
| Example 10, all five sentences | `ExamplePreferences`, `Example10` | as stated | the stated numbers | — |
| Corollary 11 equal output per hour: (E) strict for all iff kappa < 1 and the largest share below the bound | `Corollary11` | iff | equal output per hour; m a largest firm | `Corollary11_HoldsSomewhere`; `KappaBelowOneIsNeeded` |
| Proposition 12 s^C strictly Pareto-dominates s^D for firms and workers | `Prop12` | as stated | alpha > 1, H_i > 0, c > 0, beta > 0: the paper's | — |

**The one qualification, on Proposition 8.** "Equilibrium" in `Prop8_i`,
`Prop8_ii` and `Prop8_iii` is defined through truncated values. The lemmas
`Prop8_i_Textbook`, `Prop8_ii_Textbook` and `Prop8_iii_Textbook` state the same
equivalences with the textbook definition (each strategy has a discounted
value and none has a higher one). They are proved from the first three under
one named hypothesis, `DiscountedValuesExist`: that discounted values exist.
That is a standard fact of real analysis which is not proved in this Dafny
development, and it is the only step of Proposition 8 not machine-checked in
these files. The Lean
formalization in `../lean/` constructs the real numbers and proves that step,
so it has no such boundary. The two developments are independent proofs with
different definitions; they are not one joined proof. Nothing of this kind
affects Theorem 7, Proposition 9, Example 10,
Corollary 11 or Proposition 12, which involve no infinite sums.

## How the statements are modelled

**Stage games** (`Games.dfy`). n players, each choosing C or D; an arbitrary
payoff function U(i, profile). A mixed profile is a list of probabilities of
D; the expected payoff is the sum over all pure profiles, written as a
recursion over the players. "Nash equilibrium" always allows mixed deviations
and mixed equilibria, as in the paper.

**Repeated games** (`Repeated.dfy`, `PublicMonitoring.dfy`,
`PerfectMonitoring.dfy`).

- The public signal has two values. Its distribution depends only on the
  action profile of the period: no alarm after s^C, an alarm with probability
  psi_i when i alone departs.
- A public strategy profile maps every public history to a mixed action
  profile. Given the profile, each player faces a decision problem whose stage
  payoffs and signal probabilities are expectations over the others' mixing.
- A perfect public equilibrium requires, for every player and after every
  history, that the player's own strategy be a best reply against **all**
  strategies of that player: mixed or pure, public or depending on the
  player's own past actions. Subgame-perfect equilibrium under observed
  actions is the same with the realized action profile as the observation.
- "A PPE in which s^C is played in every period" is formalized as: s^C is
  prescribed at every public history without an alarm. Under observed actions:
  at every history in which s^C was played in all past periods.

**The value of a strategy, without limits.** Dafny has no infinite sums.
`Val(.., T, term)` is the expected discounted average payoff of the first T
periods with every later period replaced by a constant. With the lower payoff
bound it is below the true value, with the upper bound above it, and the two
differ by exactly delta^T (hi - lo) (`ValGap`), which tends to zero
(`DecayVanishes`). The value is the number between all lower and all upper
truncations; it is unique (`ValueUnique`). A strategy is a best reply when no
strategy's lower truncation exceeds its value; this implies the usual
definition (`BestReplyDominatesValues`).

- Sufficiency uses a verification theorem (`Verification`): if a function V of
  the history is not improved by any single action followed by V, no strategy
  obtains more than V. This is the precise form of "one-period departures
  suffice".
- Necessity uses two exact computations (`PathValue`, `FloorValue`) and one
  contradiction (`NoGainFromDeviation`): the named deviation is worth strictly
  more.

**The three levels of claim.** Levels 1 and 2 are the predicates `Level1` and
`Level2` in `Games.dfy`. Level 3 is a statement relative to a named class of
arrangements; it is not defined in general, and Proposition 8 gives it for
the classes the paper names.

**Productivity model** (`ProductivityModel.dfy`). Exactly the payoffs of
Section 4.2. Condition (E) is stated in the paper's share form and proved
equivalent to "the gain is non-negative when all rivals expand". The endpoint
argument is proved without calculus, by comparing two points directly.

**The Index.** The fifth root is characterized by x > 0 and x^5 = 10^S, where
S is the sum of the five grades. Each printed value v is proved as a rounding:
(v - 1/2)^5 <= 10^S < (v + 1/2)^5.

## What is not proved here

Two analytic facts lie outside these files. Both are elementary consequences
of the completeness of the real numbers, which these files do not use. They
are boundaries of the machine proof, and are stated here so that nobody reads
more into "verified" than is there.

1. **Existence of the value of a strategy, and with it the full equivalence
   with the textbook definition of equilibrium.** The statements above use
   the truncation-based definitions `IsValue` and `BestReply`. What is proved
   about their relation to the usual definition ("no strategy has a higher
   value"):
   - `BestReply` implies the usual definition (`BestReplyDominatesValues`);
   - the usual definition implies `BestReply` **if every strategy has a
     value** (`UsualDefinitionGivesBestReply`; the existence of values is an
     explicit hypothesis of that lemma, not an axiom);
   - a value is unique when it exists (`ValueUnique`).
   That every strategy has a value is the missing step. The Lean
   formalization in `../lean/` proves it (it constructs the real numbers and
   shows that they are complete); the two developments are independent and
   are not thereby joined into one machine proof.
2. **Existence of the fifth root in the Index.** `IsIndex(x, S)` says that x
   is positive with x^5 = 10^S. The files prove that such an x is unique and
   lies in the stated rounding interval; that it exists (when S is not a
   multiple of 5) is not proved. For S = 10 and S = 15 the root is exhibited
   (100 and 1,000). The Lean formalization proves existence in general.

Not formal results, and not treated:

3. **Everything the paper itself marks as a hypothesis, conjecture or
   assessment**: the persistence hypothesis, the extensions of Section 4.3
   other than 4.3.4, heterogeneous productivity factors, the ratings in Tables
   1 to 3, and the empirical sections.
4. **Attributions to the literature** (for example that Conditions 3 and 4 are
   Dawes's two inequalities).

Two modelling choices a reader should know about:

- The equilibrium notions quantify over the player's own histories, which
  include the player's own past actions. Since the others' strategies depend
  only on the public history (or on the observed profiles), this is the usual
  requirement and not a stronger one.
- In Proposition 8(i) the equivalence does not use v_i > 0; the paper assumes
  it and the lemma keeps it as a hypothesis so that the statement matches. The
  floor of parts (ii) and (iii) is used only for necessity.

## Notes on the solver

Z3 is unreliable with products of real variables. Three things recur in these
files and explain their shape:

- Assertions that verify in a small lemma can fail in a large one. All
  multiplication in the game-theoretic proofs is therefore inside opaque
  functions (`Mix`, `Wt`, `Disc`, `Decay`, `Den`, `Phi`, `Prod`) whose
  properties are proved once, in small lemmas.
- Nested products passed as function arguments do not match after the solver
  flattens them. Such quantities are passed as named parameters tied by
  equations in `requires`.
- The solver cannot use `S * S > 0` once the square is equated to another
  term. Signs are moved through one factor at a time (`SignThroughFactor`,
  `ProdLt`).

The `--strict` mode of `verify.sh` is a robustness check against the first
problem: every assertion is verified on its own.

## Relation to the Lean formalization

The Lean 4 formalization in `../lean/` was written independently of these
files, with its own definitions. It constructs the real numbers, so the two
analytic facts that are not proved in the Dafny files (existence of discounted values,
existence of the fifth root) are proved there, inside one system and for the
same theorems. The Dafny files remain an independent second proof; the two
agree on every result both contain.

What no proof assistant checks is that the formal definitions say what the
paper means. That rests on reading the formal statements against the paper.
