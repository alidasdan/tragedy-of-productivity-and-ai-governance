// =============================================================================
//  ProductivityModel.dfy -- the N-firm game of the paper, Section 4.2.
//
//    Proposition 9(i)    expanding yields a strictly higher market share
//    Proposition 9(ii)   s^D is a Nash equilibrium  <==>  (E) for every firm
//    Proposition 9(iii)  s^D is the unique Nash equilibrium, in pure or mixed
//                        strategies  <==>  (E) strict for every firm
//    Proposition 9(iv)   expansion strictly dominant for firm i  <==>  g_i > 0
//                        at the two extreme profiles; the share forms of this
//                        for sigma_i <= 1/2 and for sigma_i > 1/2
//    Proposition 12      universal restraint strictly Pareto-dominates
//                        universal expansion, for firms and for workers
//
//  Run:   dafny verify ProductivityModel.dfy
//
//  MODEL.  Firm i has baseline output Q[i] > 0 and hours H[i] > 0.  With the
//  productivity factor alpha > 1 it either restrains (C: output Q[i], hours
//  H[i] / alpha) or expands (D: output alpha Q[i], hours H[i]).  Its payoff is
//  its share of the fixed market revenue r, equal to its share of total
//  output, minus c per hour worked:
//
//     U_i(C, s_-i) = r Q_i / (Q_i + x)             - c H_i / alpha
//     U_i(D, s_-i) = r alpha Q_i / (alpha Q_i + x) - c H_i
//
//  where x = Rivals(M, s, i) is the total output of the other firms at s.
// =============================================================================

include "ProductivityAlgebra.dfy"

datatype Market = Market(Q: seq<real>, H: seq<real>, alpha: real, r: real, c: real)

ghost predicate ValidMarket(M: Market)
{
  |M.Q| >= 2 && |M.H| == |M.Q| && M.alpha > 1.0 && M.r > 0.0 && M.c > 0.0 &&
  (forall j :: 0 <= j < |M.Q| ==> M.Q[j] > 0.0) &&
  (forall j :: 0 <= j < |M.H| ==> M.H[j] > 0.0)
}

// The hourly-cost bill c H_i at the old hours.
ghost function CostBill(M: Market, i: nat): real
  requires i < |M.H|
{
  M.c * M.H[i]
}

lemma CostBillPositive(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures CostBill(M, i) > 0.0
  ensures FirmOK(M.Q[i], CostBill(M, i), M.alpha, M.r)
{
  MulPos(M.c, M.H[i]);
}

// Output of firm j at profile s.
ghost function Out(M: Market, s: Profile, j: nat): real
  requires j < |s| && j < |M.Q|
{
  if s[j] == D then M.alpha * M.Q[j] else M.Q[j]
}

// Total output of firms 0..k-1 other than i, at profile s.
ghost function RivalsUpTo(M: Market, s: Profile, i: nat, k: nat): real
  requires |s| == |M.Q| && k <= |s|
{
  if k == 0 then 0.0
  else RivalsUpTo(M, s, i, k - 1) + (if k - 1 == i then 0.0 else Out(M, s, k - 1))
}

// Q_{-i}(s_{-i}): rivals' total output.
ghost function Rivals(M: Market, s: Profile, i: nat): real
  requires |s| == |M.Q|
{
  RivalsUpTo(M, s, i, |s|)
}

// Baseline output of firms 0..k-1 other than i.
ghost function BaseUpTo(M: Market, i: nat, k: nat): real
  requires k <= |M.Q|
{
  if k == 0 then 0.0
  else BaseUpTo(M, i, k - 1) + (if k - 1 == i then 0.0 else M.Q[k - 1])
}

// Q^C_{-i}: rivals' output when they all restrain.
ghost function Base(M: Market, i: nat): real
{
  BaseUpTo(M, i, |M.Q|)
}

// alpha Q^C_{-i}: rivals' output when they all expand.
ghost function Top(M: Market, i: nat): real
{
  M.alpha * Base(M, i)
}

// -----------------------------------------------------------------------------
//  Facts about rivals' output.
// -----------------------------------------------------------------------------

lemma RivalsOwn(M: Market, s: Profile, i: nat, a: Action, k: nat)
  requires |s| == |M.Q| && i < |s| && k <= |s|
  ensures RivalsUpTo(M, s[i := a], i, k) == RivalsUpTo(M, s, i, k)
{
  if k > 0 { RivalsOwn(M, s, i, a, k - 1); }
}

lemma ScaleAdd(alpha: real, B: real, q: real)
  ensures alpha * (B + q) == alpha * B + alpha * q
{
}

// Rivals' output lies between "all restrain" and "all expand".
lemma RivalsBounds(M: Market, s: Profile, i: nat, k: nat)
  requires ValidMarket(M) && |s| == |M.Q| && k <= |s|
  ensures BaseUpTo(M, i, k) <= RivalsUpTo(M, s, i, k) <= M.alpha * BaseUpTo(M, i, k)
{
  if k > 0 {
    RivalsBounds(M, s, i, k - 1);
    var B := BaseUpTo(M, i, k - 1);
    if k - 1 == i {
      assert BaseUpTo(M, i, k) == B + 0.0;
    } else {
      var q := M.Q[k - 1];
      ExpandedExceeds(M.alpha, q);
      ScaleAdd(M.alpha, B, q);
      assert BaseUpTo(M, i, k) == B + q;
    }
  }
}

lemma RivalsAllC(M: Market, i: nat, k: nat)
  requires k <= |M.Q|
  ensures RivalsUpTo(M, AllC(|M.Q|), i, k) == BaseUpTo(M, i, k)
{
  if k > 0 { RivalsAllC(M, i, k - 1); }
}

lemma RivalsAllD(M: Market, i: nat, k: nat)
  requires k <= |M.Q|
  ensures RivalsUpTo(M, AllD(|M.Q|), i, k) == M.alpha * BaseUpTo(M, i, k)
{
  if k > 0 {
    RivalsAllD(M, i, k - 1);
    var B := BaseUpTo(M, i, k - 1);
    if k - 1 == i {
      assert BaseUpTo(M, i, k) == B + 0.0;
    } else {
      ScaleAdd(M.alpha, B, M.Q[k - 1]);
      assert BaseUpTo(M, i, k) == B + M.Q[k - 1];
    }
  }
}

lemma BaseNonneg(M: Market, i: nat, k: nat)
  requires ValidMarket(M) && k <= |M.Q|
  ensures BaseUpTo(M, i, k) >= 0.0
{
  if k > 0 { BaseNonneg(M, i, k - 1); }
}

// Rivals' baseline output includes every other firm's.
lemma BaseAtLeast(M: Market, i: nat, j: nat, k: nat)
  requires ValidMarket(M) && j < k <= |M.Q| && j != i
  ensures BaseUpTo(M, i, k) >= M.Q[j]
{
  if k - 1 == j {
    BaseNonneg(M, i, k - 1);
  } else {
    BaseAtLeast(M, i, j, k - 1);
  }
}

lemma BasePositive(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures Base(M, i) > 0.0
{
  var j := if i == 0 then 1 else 0;
  BaseAtLeast(M, i, j, |M.Q|);
}

lemma RivalsFacts(M: Market, s: Profile, i: nat)
  requires ValidMarket(M) && i < |M.Q| && |s| == |M.Q|
  ensures 0.0 < Base(M, i) <= Rivals(M, s, i) <= Top(M, i)
  ensures Rivals(M, s[i := C], i) == Rivals(M, s, i)
  ensures Rivals(M, s[i := D], i) == Rivals(M, s, i)
  ensures M.alpha * M.Q[i] + Rivals(M, s, i) > 0.0 && M.Q[i] + Rivals(M, s, i) > 0.0
{
  BasePositive(M, i);
  RivalsBounds(M, s, i, |s|);
  RivalsOwn(M, s, i, C, |s|);
  RivalsOwn(M, s, i, D, |s|);
  MulPos(M.alpha, M.Q[i]);
}

// -----------------------------------------------------------------------------
//  The game.
// -----------------------------------------------------------------------------

ghost function FirmU(M: Market, i: nat, s: Profile): real
  requires ValidMarket(M) && i < |M.Q| && |s| == |M.Q|
{
  RivalsFacts(M, s, i);
  if s[i] == D then PayD(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i))
  else PayC(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i))
}

ghost function PGame(M: Market): Game
{
  (i: nat, s: Profile) =>
    if ValidMarket(M) && i < |M.Q| && |s| == |M.Q| then FirmU(M, i, s) else 0.0
}

// The gain from expanding at s is GainF at rivals' output, and it has the
// sign of Phi there.
lemma GainAt(M: Market, i: nat, s: Profile)
  requires ValidMarket(M) && i < |M.Q| && |s| == |M.Q|
  ensures 0.0 < Base(M, i) <= Rivals(M, s, i) <= Top(M, i)
  ensures FirmOK(M.Q[i], CostBill(M, i), M.alpha, M.r)
  ensures Gain(PGame(M), i, s)
       == GainF(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i))
  ensures Gain(PGame(M), i, s) > 0.0
     <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i)) > 0.0
  ensures Gain(PGame(M), i, s) >= 0.0
     <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i)) >= 0.0
  ensures Gain(PGame(M), i, s) == 0.0
     <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Rivals(M, s, i)) == 0.0
{
  RivalsFacts(M, s, i);
  CostBillPositive(M, i);
  var x := Rivals(M, s, i);
  var sd, sc := s[i := D], s[i := C];
  assert PGame(M)(i, sd) == PayD(M.Q[i], CostBill(M, i), M.alpha, M.r, x);
  assert PGame(M)(i, sc) == PayC(M.Q[i], CostBill(M, i), M.alpha, M.r, x);
  GainSign(M.Q[i], CostBill(M, i), M.alpha, M.r, x);
}

// Proposition 9(i): against every competitor profile, expanding yields a
// strictly higher market share than restraining.
lemma Prop9_i(M: Market, i: nat, s: Profile)
  requires ValidMarket(M) && i < |M.Q| && |s| == |M.Q|
  ensures M.alpha * M.Q[i] + Rivals(M, s, i) > 0.0 && M.Q[i] + Rivals(M, s, i) > 0.0
  ensures M.alpha * M.Q[i] / (M.alpha * M.Q[i] + Rivals(M, s, i))
        > M.Q[i] / (M.Q[i] + Rivals(M, s, i))
{
  RivalsFacts(M, s, i);
  ShareHigher(M.Q[i], M.alpha, Rivals(M, s, i));
}

// Gains at the two extreme profiles: all rivals restrain, all rivals expand.
ghost function GainC(M: Market, i: nat): real
  requires i < |M.Q|
{
  Gain(PGame(M), i, AllC(|M.Q|))
}

ghost function GainD(M: Market, i: nat): real
  requires i < |M.Q|
{
  Gain(PGame(M), i, AllD(|M.Q|))
}

lemma ExtremeRivals(M: Market, i: nat)
  requires i < |M.Q|
  ensures Rivals(M, AllC(|M.Q|), i) == Base(M, i)
  ensures Rivals(M, AllD(|M.Q|), i) == Top(M, i)
{
  RivalsAllC(M, i, |M.Q|);
  RivalsAllD(M, i, |M.Q|);
}

lemma ExtremeGains(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures Base(M, i) > 0.0 && FirmOK(M.Q[i], CostBill(M, i), M.alpha, M.r)
  ensures GainC(M, i) > 0.0 <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i)) > 0.0
  ensures GainC(M, i) >= 0.0 <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i)) >= 0.0
  ensures GainD(M, i) > 0.0 <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Top(M, i)) > 0.0
  ensures GainD(M, i) >= 0.0 <==> Phi(M.Q[i], CostBill(M, i), M.alpha, M.r, Top(M, i)) >= 0.0
{
  var n := |M.Q|;
  GainAt(M, i, AllC(n));
  GainAt(M, i, AllD(n));
  ExtremeRivals(M, i);
}

// -----------------------------------------------------------------------------
//  Market shares and the conditions of Proposition 9.
// -----------------------------------------------------------------------------

// sigma_i = Q_i / (Q_i + Q^C_{-i}).
ghost function Sigma(M: Market, i: nat): real
  requires ValidMarket(M) && i < |M.Q|
{
  BasePositive(M, i);
  M.Q[i] / (M.Q[i] + Base(M, i))
}

// Condition (E):  c H_i <= r alpha sigma_i (1 - sigma_i) / (sigma_i + alpha (1 - sigma_i)).
ghost predicate CondE(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
{
  BasePositive(M, i);
  ShareBasics(M.Q[i], Base(M, i), M.alpha);
  CostBill(M, i) <= ERhs(M.alpha, M.r, Sigma(M, i))
}

ghost predicate CondEStrict(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
{
  BasePositive(M, i);
  ShareBasics(M.Q[i], Base(M, i), M.alpha);
  CostBill(M, i) < ERhs(M.alpha, M.r, Sigma(M, i))
}

// The inequality of part (iv) for a firm with more than half the market:
//   c H_i < r alpha sigma_i (1 - sigma_i) / (alpha sigma_i + 1 - sigma_i).
ghost predicate CondBig(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
{
  BasePositive(M, i);
  ShareBasics(M.Q[i], Base(M, i), M.alpha);
  CostBill(M, i) < BigRhs(M.alpha, M.r, Sigma(M, i))
}

// Firm i has at most half the market.
ghost predicate Small(M: Market, i: nat)
  requires i < |M.Q|
{
  M.Q[i] <= Base(M, i)
}

lemma SmallIsHalf(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures Small(M, i) <==> Sigma(M, i) <= 0.5
{
  BasePositive(M, i);
  ShareHalf(M.Q[i], Base(M, i));
}

// "At most one firm has more than half the market."
lemma AtMostOneBig(M: Market, i: nat, j: nat)
  requires ValidMarket(M) && i < |M.Q| && j < |M.Q| && i != j
  ensures Small(M, i) || Small(M, j)
{
  BaseAtLeast(M, i, j, |M.Q|);
  BaseAtLeast(M, j, i, |M.Q|);
}

// The conditions as statements about the two extreme gains.
lemma ConditionsAsGains(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures CondE(M, i) <==> GainD(M, i) >= 0.0
  ensures CondEStrict(M, i) <==> GainD(M, i) > 0.0
  ensures CondBig(M, i) <==> GainC(M, i) > 0.0
{
  ExtremeGains(M, i);
  SigmaFormAllD(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i), Top(M, i), Sigma(M, i));
  SigmaFormAllC(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i), Sigma(M, i));
}

// The smallest gain is at one of the two extreme profiles.
lemma GainsFromExtremes(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures (GainC(M, i) >= 0.0 && GainD(M, i) >= 0.0) ==> GainNonneg(|M.Q|, PGame(M), i)
  ensures (GainC(M, i) > 0.0 && GainD(M, i) > 0.0) ==> GainPositive(|M.Q|, PGame(M), i)
{
  var n := |M.Q|;
  ExtremeGains(M, i);
  forall s: Profile | |s| == n
    ensures (GainC(M, i) >= 0.0 && GainD(M, i) >= 0.0) ==> Gain(PGame(M), i, s) >= 0.0
    ensures (GainC(M, i) > 0.0 && GainD(M, i) > 0.0) ==> Gain(PGame(M), i, s) > 0.0
  {
    GainAt(M, i, s);
    PhiInterval(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i), Top(M, i), Rivals(M, s, i));
  }
}

// Which extreme is the binding one.
lemma SmallFirmExtremes(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q| && Small(M, i)
  ensures GainD(M, i) >= 0.0 ==> GainC(M, i) >= 0.0
  ensures GainD(M, i) > 0.0 ==> GainC(M, i) > 0.0
{
  ExtremeGains(M, i);
  PhiSmallFirm(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i), Top(M, i));
}

lemma BigFirmExtremes(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q| && !Small(M, i)
  ensures GainC(M, i) >= 0.0 ==> GainD(M, i) >= 0.0
  ensures GainC(M, i) > 0.0 ==> GainD(M, i) > 0.0
{
  ExtremeGains(M, i);
  PhiBigFirm(M.Q[i], CostBill(M, i), M.alpha, M.r, Base(M, i), Top(M, i));
}

// -----------------------------------------------------------------------------
//  PROPOSITION 9(ii).
// -----------------------------------------------------------------------------

lemma Prop9_ii(M: Market)
  requires ValidMarket(M)
  ensures IsNash(|M.Q|, PGame(M), Pure(AllD(|M.Q|)))
     <==> forall i: nat :: i < |M.Q| ==> CondE(M, i)
{
  var n := |M.Q|;
  Thm7a_AllDefect(n, PGame(M));
  forall i: nat | i < n ensures CondE(M, i) <==> Gain(PGame(M), i, AllD(n)) >= 0.0 {
    ConditionsAsGains(M, i);
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 9(iv).
// -----------------------------------------------------------------------------

// Expansion is strictly dominant for firm i: strictly better against every
// profile of the rivals.
ghost predicate ExpansionDominant(M: Market, i: nat)
  requires i < |M.Q|
{
  GainPositive(|M.Q|, PGame(M), i)
}

lemma Prop9_iv(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  // dominant  <==>  g_i > 0 at the two extreme profiles
  ensures ExpansionDominant(M, i) <==> (GainC(M, i) > 0.0 && GainD(M, i) > 0.0)
  // sigma_i <= 1/2: this is the strict form of (E)
  ensures Sigma(M, i) <= 0.5 ==> (ExpansionDominant(M, i) <==> CondEStrict(M, i))
  // sigma_i > 1/2: it is the displayed inequality, which is stronger than strict (E)
  ensures Sigma(M, i) > 0.5 ==> (ExpansionDominant(M, i) <==> CondBig(M, i))
  ensures Sigma(M, i) > 0.5 ==> (CondBig(M, i) ==> CondEStrict(M, i))
{
  var n := |M.Q|;
  GainsFromExtremes(M, i);
  if ExpansionDominant(M, i) {
    assert Gain(PGame(M), i, AllC(n)) > 0.0;
    assert Gain(PGame(M), i, AllD(n)) > 0.0;
  }
  ConditionsAsGains(M, i);
  SmallIsHalf(M, i);
  if Small(M, i) {
    SmallFirmExtremes(M, i);
  } else {
    BigFirmExtremes(M, i);
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 9(iii), sufficiency: strict (E) for every firm ==> uniqueness.
// -----------------------------------------------------------------------------

ghost predicate AllStrict(M: Market)
  requires ValidMarket(M)
{
  forall i: nat :: i < |M.Q| ==> CondEStrict(M, i)
}

ghost predicate AllWeak(M: Market)
  requires ValidMarket(M)
{
  forall i: nat :: i < |M.Q| ==> CondE(M, i)
}

// A firm with at most half the market for which (E) is strict expands with
// probability one in every equilibrium (expansion is strictly dominant for it).
lemma SmallFirmExpands(M: Market, p: seq<real>, j: nat)
  requires ValidMarket(M) && j < |M.Q|
  requires Small(M, j) && CondEStrict(M, j)
  requires IsNash(|M.Q|, PGame(M), p)
  ensures p[j] == 1.0
{
  var n := |M.Q|;
  ConditionsAsGains(M, j);
  SmallFirmExtremes(M, j);
  GainsFromExtremes(M, j);
  EGainPositive(n, PGame(M), j, p);
  PositiveGainPlaysD(n, PGame(M), j, p);
}

// The firm with more than half the market, if there is one, then faces
// "all rivals expand", where its gain is positive by strict (E).
lemma BigFirmExpands(M: Market, p: seq<real>, j: nat)
  requires ValidMarket(M) && j < |M.Q|
  requires !Small(M, j) && AllStrict(M)
  requires IsNash(|M.Q|, PGame(M), p)
  ensures p[j] == 1.0
{
  var n := |M.Q|;
  forall k: nat | k < n && k != j ensures p[k] == Prob(AllD(n)[k]) {
    AtMostOneBig(M, j, k);
    SmallFirmExpands(M, p, k);
  }
  EGainOthersPure(n, PGame(M), j, p, AllD(n));
  ConditionsAsGains(M, j);
  PositiveGainPlaysD(n, PGame(M), j, p);
}

lemma Prop9_iii_Sufficient(M: Market)
  requires ValidMarket(M) && AllStrict(M)
  ensures UniqueNashAllD(|M.Q|, PGame(M))
{
  var n := |M.Q|;
  forall i: nat | i < n ensures CondE(M, i) {
    assert CondEStrict(M, i);
  }
  Prop9_ii(M);
  forall p: seq<real> | IsNash(n, PGame(M), p) ensures p == Pure(AllD(n)) {
    forall j: nat | j < n ensures p[j] == 1.0 {
      if Small(M, j) {
        SmallFirmExpands(M, p, j);
      } else {
        BigFirmExpands(M, p, j);
      }
    }
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 9(iii), necessity: if (E) holds for every firm with equality
//  for at least one, there is a second equilibrium.
// -----------------------------------------------------------------------------

// If the pure profile t is played except that firm i mixes, the expected gain
// of another firm j is the corresponding mixture of its gains at two profiles.
lemma GainAgainstOneMixer(n: nat, U: Game, j: nat, i: nat, t: Profile, q: real)
  requires |t| == n && i < n && j < n && i != j
  ensures EGain(n, U, j, Pure(t)[i := q])
       == (1.0 - q) * Gain(U, j, t[i := C]) + q * Gain(U, j, t[i := D])
{
  var p := Pure(t)[i := q];
  var td, tc := t[j := D], t[j := C];
  assert p[j := 1.0] == Pure(td)[i := q];
  assert p[j := 0.0] == Pure(tc)[i := q];
  EUOneMixer(n, U, j, td, i, q);
  EUOneMixer(n, U, j, tc, i, q);
  assert td[i := C] == t[i := C][j := D] && td[i := D] == t[i := D][j := D];
  assert tc[i := C] == t[i := C][j := C] && tc[i := D] == t[i := D][j := C];
  var x1, x2 := U(j, t[i := C][j := D]), U(j, t[i := D][j := D]);
  var y1, y2 := U(j, t[i := C][j := C]), U(j, t[i := D][j := C]);
  assert ((1.0 - q) * x1 + q * x2) - ((1.0 - q) * y1 + q * y2)
      == (1.0 - q) * (x1 - y1) + q * (x2 - y2);
}

// A probability eps in (0, 1) of restraining, small enough that a firm whose
// gain is a > 0 against "all expand" and b against "firm i restrains" still
// (weakly) prefers to expand:  eps b + (1 - eps) a >= 0.
lemma ChooseEps(a: real, b: real) returns (eps: real)
  requires a > 0.0
  ensures 0.0 < eps < 1.0
  ensures eps * b + (1.0 - eps) * a >= 0.0
{
  if b >= 0.0 {
    eps := 0.5;
  } else {
    eps := a / (a - b);
    DivMul(a, a - b);
    ProductSign(eps, a - b);
    ProductSign(1.0 - eps, a - b);
    assert (1.0 - eps) * (a - b) == (a - b) - eps * (a - b);
    assert eps * b + (1.0 - eps) * a == a - eps * (a - b);
  }
}

// The firm that mixes: a firm with equality in (E), and the firm with more
// than half the market if that firm has equality.
lemma ChooseMixer(M: Market, i0: nat) returns (i: nat)
  requires ValidMarket(M) && AllWeak(M) && i0 < |M.Q|
  requires !CondEStrict(M, i0)
  ensures i < |M.Q| && GainD(M, i) == 0.0
  ensures forall j: nat :: j < |M.Q| && j != i && !Small(M, j) ==> GainD(M, j) > 0.0
{
  var n := |M.Q|;
  forall j: nat | j < n ensures GainD(M, j) >= 0.0 {
    assert CondE(M, j);
    ConditionsAsGains(M, j);
  }
  ConditionsAsGains(M, i0);
  if b: nat :| b < n && !Small(M, b) && GainD(M, b) == 0.0 {
    i := b;
    forall j: nat | j < n && j != i && !Small(M, j) ensures GainD(M, j) > 0.0 {
      AtMostOneBig(M, i, j);
    }
  } else {
    i := i0;
  }
}

lemma Prop9_iii_SecondEquilibrium(M: Market, i0: nat) returns (p: seq<real>)
  requires ValidMarket(M) && AllWeak(M) && i0 < |M.Q|
  requires !CondEStrict(M, i0)
  ensures IsNash(|M.Q|, PGame(M), p)
  ensures p != Pure(AllD(|M.Q|))
{
  var n := |M.Q|;
  var U := PGame(M);
  var d := AllD(n);
  var i := ChooseMixer(M, i0);
  // The probability with which firm i restrains.
  var eps := 0.5;
  var hasBig := exists jb: nat :: jb < n && jb != i && !Small(M, jb);
  var big: nat := 0;
  if hasBig {
    big :| big < n && big != i && !Small(M, big);
    eps := ChooseEps(GainD(M, big), Gain(U, big, d[i := C]));
  }
  p := Pure(d)[i := 1.0 - eps];
  assert p[i] != Pure(d)[i];
  assert IsMixed(n, p);
  assert d[i := D] == d;
  forall j: nat, q: real {:trigger EU(n, U, j, p[j := q])} | j < n && 0.0 <= q <= 1.0
    ensures EU(n, U, j, p) >= EU(n, U, j, p[j := q])
  {
    if j == i {
      // Firm i faces "all rivals expand" and is indifferent.
      EGainOthersPure(n, U, i, p, d);
      BestReplyIndifferent(n, U, i, p, q);
    } else if Small(M, j) {
      // Expansion is weakly dominant for a firm with at most half the market.
      assert CondE(M, j);
      ConditionsAsGains(M, j);
      SmallFirmExtremes(M, j);
      GainsFromExtremes(M, j);
      EGainNonneg(n, U, j, p);
      BestReplyD(n, U, j, p, q);
    } else {
      // The firm with more than half the market: its expected gain is
      // eps b + (1 - eps) a >= 0 by the choice of eps.
      assert hasBig;
      if big != j { AtMostOneBig(M, j, big); }
      assert big == j;
      GainAgainstOneMixer(n, U, j, i, d, 1.0 - eps);
      var a, b := GainD(M, j), Gain(U, j, d[i := C]);
      assert Gain(U, j, d[i := D]) == a;
      assert EGain(n, U, j, p) == (1.0 - (1.0 - eps)) * b + (1.0 - eps) * a;
      assert eps * b + (1.0 - eps) * a >= 0.0;
      BestReplyD(n, U, j, p, q);
    }
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 9(iii).
// -----------------------------------------------------------------------------

lemma Prop9_iii(M: Market)
  requires ValidMarket(M)
  ensures UniqueNashAllD(|M.Q|, PGame(M)) <==> AllStrict(M)
{
  var n := |M.Q|;
  if AllStrict(M) {
    Prop9_iii_Sufficient(M);
  }
  if UniqueNashAllD(n, PGame(M)) && !AllStrict(M) {
    Prop9_ii(M);
    assert AllWeak(M);
    var i0: nat :| i0 < n && !CondEStrict(M, i0);
    var p := Prop9_iii_SecondEquilibrium(M, i0);
    assert false;
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 12: Pareto-inefficiency.
// -----------------------------------------------------------------------------

// When all firms scale output by the same factor, market shares are unchanged.
lemma SharesUnchanged(Q: real, B: real, T: real, alpha: real)
  requires Q > 0.0 && B > 0.0 && alpha > 1.0 && T == alpha * B
  ensures alpha * Q + T > 0.0
  ensures alpha * Q / (alpha * Q + T) == Q / (Q + B)
{
  MulPos(alpha, Q);
  MulPos(alpha, B);
  var aQ := alpha * Q;
  FracCompare(aQ, aQ + T, Q, Q + B);
  assert aQ * (Q + B) == Q * (aQ + T) by {
    assert aQ * (Q + B) == aQ * Q + aQ * B;
    assert Q * (aQ + T) == Q * aQ + Q * T;
    assert aQ * B == Q * T;
  }
}

// The payoff difference between universal restraint and universal expansion.
lemma UniformPayoffGap(Q: real, cH: real, alpha: real, r: real, B: real, T: real)
  requires Q > 0.0 && B > 0.0 && alpha > 1.0 && T == alpha * B
  ensures alpha * Q + T != 0.0
  ensures PayC(Q, cH, alpha, r, B) - PayD(Q, cH, alpha, r, T) == cH - cH / alpha
{
  SharesUnchanged(Q, B, T, alpha);
}

// c H - c H / alpha = c (alpha - 1) H / alpha > 0.
lemma SavingPositive(cH: real, alpha: real)
  requires cH > 0.0 && alpha > 1.0
  ensures cH - cH / alpha > 0.0
  ensures cH - cH / alpha == (alpha - 1.0) * cH / alpha
{
  var k := cH / alpha;
  DivMul(cH, alpha);
  ProductSign(cH - k, alpha);
  assert (cH - k) * alpha == (alpha - 1.0) * cH;
  MulPos(alpha - 1.0, cH);
  DivMul((alpha - 1.0) * cH, alpha);
  var w := (alpha - 1.0) * cH / alpha;
  ProductSign(cH - k - w, alpha);
  assert (cH - k - w) * alpha == (cH - k) * alpha - w * alpha;
}

// A firm's surplus from universal restraint: the operating cost it saves.
lemma FirmSurplus(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q|
  ensures PGame(M)(i, AllC(|M.Q|)) - PGame(M)(i, AllD(|M.Q|))
       == CostBill(M, i) - CostBill(M, i) / M.alpha
  ensures PGame(M)(i, AllC(|M.Q|)) - PGame(M)(i, AllD(|M.Q|))
       == (M.alpha - 1.0) * CostBill(M, i) / M.alpha
  ensures PGame(M)(i, AllC(|M.Q|)) > PGame(M)(i, AllD(|M.Q|))
{
  var n := |M.Q|;
  var Q, B, cH := M.Q[i], Base(M, i), CostBill(M, i);
  BasePositive(M, i);
  CostBillPositive(M, i);
  RivalsAllC(M, i, n);
  RivalsAllD(M, i, n);
  RivalsFacts(M, AllC(n), i);
  RivalsFacts(M, AllD(n), i);
  assert PGame(M)(i, AllC(n)) == PayC(Q, cH, M.alpha, M.r, B);
  ExtremeRivals(M, i);
  var T := Top(M, i);
  assert PGame(M)(i, AllD(n)) == PayD(Q, cH, M.alpha, M.r, T);
  UniformPayoffGap(Q, cH, M.alpha, M.r, B, T);
  SavingPositive(cH, M.alpha);
}

// Worker utility: total pay is the same in both cases; restraint adds the
// leisure value of the hours no longer worked, beta (alpha - 1) H_i / alpha.
ghost function WorkerU(M: Market, beta: real, wage: real, i: nat, a: Action): real
  requires M.alpha != 0.0 && i < |M.H|
{
  if a == C then wage + beta * ((M.alpha - 1.0) * M.H[i] / M.alpha) else wage
}

lemma PositiveQuotient(num: real, den: real)
  requires num > 0.0 && den > 0.0
  ensures num / den > 0.0
{
  DivMul(num, den);
  ProductSign(num / den, den);
}

lemma LeisureValuePositive(alpha: real, H: real, beta: real)
  requires alpha > 1.0 && H > 0.0 && beta > 0.0
  ensures beta * ((alpha - 1.0) * H / alpha) > 0.0
{
  var num := (alpha - 1.0) * H;
  MulPos(alpha - 1.0, H);
  PositiveQuotient(num, alpha);
  MulPos(beta, num / alpha);
}

lemma WorkerSurplus(M: Market, beta: real, wage: real, i: nat)
  requires ValidMarket(M) && i < |M.Q| && beta > 0.0
  ensures WorkerU(M, beta, wage, i, C) - WorkerU(M, beta, wage, i, D)
       == beta * ((M.alpha - 1.0) * M.H[i] / M.alpha)
  ensures WorkerU(M, beta, wage, i, C) > WorkerU(M, beta, wage, i, D)
{
  LeisureValuePositive(M.alpha, M.H[i], beta);
}

lemma Prop12(M: Market, beta: real, wage: real)
  requires ValidMarket(M) && beta > 0.0
  // firms: universal restraint is strictly better for every firm (Condition 4)
  ensures C4(|M.Q|, PGame(M))
  // workers: strictly better off in every firm
  ensures forall i: nat :: i < |M.Q| ==>
            WorkerU(M, beta, wage, i, C) > WorkerU(M, beta, wage, i, D)
{
  forall i: nat | i < |M.Q|
    ensures PGame(M)(i, AllC(|M.Q|)) > PGame(M)(i, AllD(|M.Q|))
    ensures WorkerU(M, beta, wage, i, C) > WorkerU(M, beta, wage, i, D)
  {
    FirmSurplus(M, i);
    WorkerSurplus(M, beta, wage, i);
  }
}

// -----------------------------------------------------------------------------
//  The result of Section 4.2: when (E) holds strictly for every firm,
//  universal expansion is the unique Nash equilibrium and is worse for every
//  firm than universal restraint (level 2), whether or not expansion is
//  dominant for every firm.
// -----------------------------------------------------------------------------

lemma ProductivityLevel2(M: Market)
  requires ValidMarket(M)
  ensures Level2(|M.Q|, PGame(M)) <==> AllStrict(M)
  ensures Level1(|M.Q|, PGame(M)) <==> AllWeak(M)
{
  Prop9_ii(M);
  Prop9_iii(M);
  Prop12(M, 1.0, 0.0);
}

// "When it fails for a firm, that firm gains by restraining alone against
// expanding rivals, and universal expansion is not an equilibrium."
lemma FailureOfE(M: Market, i: nat)
  requires ValidMarket(M) && i < |M.Q| && !CondE(M, i)
  ensures PGame(M)(i, AllD(|M.Q|)[i := C]) > PGame(M)(i, AllD(|M.Q|))
  ensures !IsNash(|M.Q|, PGame(M), Pure(AllD(|M.Q|)))
{
  var n := |M.Q|;
  ConditionsAsGains(M, i);
  assert AllD(n)[i := D] == AllD(n);
  Prop9_ii(M);
}
