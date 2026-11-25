// =============================================================================
//  NegativeControls.dfy -- FALSIFICATION CONTROLS for the proofs.
//
//  Every lemma in this file is DELIBERATELY FALSE: each one is a statement of
//  the paper with a hypothesis dropped or a conclusion strengthened.
//
//  Run:    ./verify.sh          (checks each lemma separately)
//  Expect: every lemma here is REJECTED.  If one of them verifies, the
//          corresponding definitions are weaker than they look or a
//          hypothesis is vacuous.
//
//  Each body calls the true lemma it is derived from, so that a rejection is
//  not merely the absence of a hint.
// =============================================================================

include "Theorem7cd.dfy"
include "PerfectMonitoring.dfy"
include "ProductivityExample.dfy"
include "ProductivityCorollary.dfy"
include "Measures.dfy"

// NC01.  The converse of Theorem 7(b) for all games: level 2 implies
// Condition 3.  False by Theorem 7(c).
lemma NC01_Level2ImpliesC3(n: nat, U: Game)
  requires n >= 2 && Level2(n, U)
  ensures C3(n, U)
{
  if C3(n, U) && C4(n, U) { Thm7b(n, U); }
}

// NC02.  Theorem 7(d) without identical players: uniqueness among pure
// profiles implies Condition 3.
lemma NC02_UniquePureImpliesC3(n: nat, U: Game)
  requires n >= 2 && UniquePureNashAllD(n, U)
  ensures C3(n, U)
{
}

// NC03.  With three identical players, the two uniform comparisons (T > R and
// P > S) give Condition 3.  False by the three-player witness.
lemma NC03_UniformComparisonsGiveC3(U: Game, uC: nat -> real, uD: nat -> real)
  requires IsSymAnon(3, U, uC, uD)
  requires uD(2) > uC(2) && uD(0) > uC(0)
  ensures C3(3, U)
{
  SymC3Iff(3, U, uC, uD);
}

// NC04.  Condition 4 alone makes s^D a Nash equilibrium (level 1).
lemma NC04_C4GivesLevel1(n: nat, U: Game)
  requires n >= 2 && C4(n, U)
  ensures Level1(n, U)
{
  Thm7a_AllDefect(n, U);
}

// NC05.  Theorem 7(a) with the inequality reversed: s^C is an equilibrium
// when every player gains by defecting from it.
lemma NC05_AllCooperateWithPositiveGain(n: nat, U: Game)
  requires n >= 2
  requires forall i: nat :: i < n ==> Gain(U, i, AllC(n)) >= 0.0
  ensures IsNash(n, U, Pure(AllC(n)))
{
  Thm7a_AllCooperate(n, U);
}

// NC06.  Proposition 8(i) without the detection probability: the trigger
// arrangement is an equilibrium whenever (1 - delta) G_i <= delta v_i.
lemma NC06_TriggerWithoutPsi(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                             delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, 1.0)
  ensures IsPPE(n, U, pi, delta, lo, hi, TriggerProfile(n))
{
  Prop8_i(n, U, pi, psi, delta, lo, hi);
}

// NC07.  Proposition 8(i) with no condition at all: the trigger arrangement
// is always a perfect public equilibrium.
lemma NC07_TriggerAlwaysPPE(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                            delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  ensures IsPPE(n, U, pi, delta, lo, hi, TriggerProfile(n))
{
  Prop8_i(n, U, pi, psi, delta, lo, hi);
}

// NC08.  Proposition 8(iii) with the public-monitoring inequality: under
// observed actions cooperation needs (1 - delta) G_i <= delta psi v_i with
// psi = 1/2.
lemma NC08_PerfectNeedsHalfDetection(n: nat, U: Game, delta: real, lo: real, hi: real)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U) && DefectorFloor(n, U)
  requires IsSPE(n, U, delta, lo, hi, GrimProfile(n))
  ensures forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, 0.5)
{
  GrimIsSPEIff(n, U, delta, lo, hi);
}

// NC09.  Proposition 9(iii) with the weak inequality: (E) for every firm
// gives uniqueness.
lemma NC09_WeakEGivesUniqueness(M: Market)
  requires ValidMarket(M) && AllWeak(M)
  ensures UniqueNashAllD(|M.Q|, PGame(M))
{
  Prop9_ii(M);
  Prop9_iii(M);
}

// NC10.  Proposition 9(iv) without the case distinction: strict (E) makes
// expansion dominant for every firm.  False by Example 10.
lemma NC10_StrictEGivesDominance(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q| && CondEStrict(M, i)
  ensures ExpansionDominant(M, i)
{
  Prop9_iv(M, i);
}

// NC11.  Corollary 11 without kappa < 1.
lemma NC11_CorollaryWithoutKappa(M: Market, rho: real, m: nat)
  requires ValidMarket(M) && EqualProductivity(M, rho) && m < |M.Q|
  requires forall i: nat :: i < |M.Q| ==> Sigma(M, i) <= Sigma(M, m)
  ensures AllStrict(M) <==> Sigma(M, m) < ShareBound(M.alpha, Kappa(M))
{
  Corollary11(M, rho, m);
}

// NC12.  The temptation ratio falls with the number of firms.
lemma NC12_TauDecreasing(alpha: real, kappa: real, N1: real, N2: real)
  requires alpha > 0.0 && kappa > 0.0 && 1.0 <= N1 < N2
  ensures kappa * (alpha + N1 - 1.0) != 0.0 && kappa * (alpha + N2 - 1.0) != 0.0
  ensures TauModel(alpha, kappa, N1) > TauModel(alpha, kappa, N2)
{
  TauIncreasing(alpha, kappa, N1, N2);
}

// NC13.  In the Price of Anarchy example, universal cooperation maximizes
// total welfare (so that PoA would equal U_coop / U_nash).
lemma NC13_CooperationMaximizesWelfare()
  ensures forall s: Profile :: |s| == 2 ==> Welfare(PoAGame(), s) <= Welfare(PoAGame(), AllC(2))
{
  PriceOfAnarchyExample();
}

// NC14.  Raising one condition by one grade doubles the Index.
lemma NC14_OneGradeDoubles(x: real, y: real, S: nat)
  requires IsIndex(x, S) && IsIndex(y, S + 1)
  ensures y >= 2.0 * x
{
  OneGradeUp(x, y, S);
}

// NC15.  Table 3 with a wrong value: the AI governance Index rounds to 4,000.
lemma NC15_WrongIndex(x: real)
  requires IsIndex(x, 18)
  ensures 3999.5 <= x < 4000.5
{
  IndexTable_Rounded(x, 18);
}

// NC16.  In Example 10 the larger firm gains by expanding when its rival
// restrains (so that expansion would be dominant for it as well).
lemma NC16_ExampleLargeFirmGains()
  ensures GainC(ExampleMarket(), 0) > 0.0
{
  ExampleExtremeGains();
}
