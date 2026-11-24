// =============================================================================
//  Games.dfy -- N-player binary games, pure and mixed strategies.
//
//  Machine-checked proofs for the paper, Section 3.2 ("The Formal Result"):
//
//    Theorem 7(a)   s^D is a Nash equilibrium  <==>  g_i(s^D_-i) >= 0 for all i
//                   s^C is a Nash equilibrium  <==>  G_i <= 0 for all i
//    Theorem 7(b)   C3 and C4  ==>  s^D is the unique Nash equilibrium, in pure
//                   or mixed strategies; it is strict; it is Pareto-dominated
//    Remark after Proposition 8: negative externalities imply
//                   U_i(D, s_-i) >= P_i for every s_-i
//
//  Run:   dafny verify Games.dfy
//
//  MODEL.  Players are 0..n-1.  A pure profile is a sequence of n actions.  A
//  game is an arbitrary payoff function U(i, profile).  A mixed profile is a
//  sequence p of n probabilities, p[k] being the probability that player k
//  plays D; players randomize independently.  The expected payoff EU is the
//  sum over all 2^n pure profiles, written as a recursion over the players.
//  A Nash equilibrium is a mixed profile from which no player gains by
//  changing to any other probability; a pure profile is an equilibrium when
//  the corresponding 0/1 profile is.  So "Nash equilibrium" below always
//  allows mixed deviations and mixed equilibria, as in the paper ("Equilibria
//  include mixed strategies, compared by expected payoffs").
// =============================================================================

datatype Action = C | D

type Profile = seq<Action>

type Game = (nat, Profile) -> real

ghost function AllC(n: nat): Profile
  ensures |AllC(n)| == n
  ensures forall i :: 0 <= i < n ==> AllC(n)[i] == C
{
  seq(n, _ => C)
}

ghost function AllD(n: nat): Profile
  ensures |AllD(n)| == n
  ensures forall i :: 0 <= i < n ==> AllD(n)[i] == D
{
  seq(n, _ => D)
}

// The gain from defecting against the others' part of s:
//   g_i(s_-i) = U_i(D, s_-i) - U_i(C, s_-i).
ghost function Gain(U: Game, i: nat, s: Profile): real
  requires i < |s|
{
  U(i, s[i := D]) - U(i, s[i := C])
}

// Condition 3: defection is strictly better against every profile of the others.
ghost predicate C3(n: nat, U: Game)
{
  forall i: nat, s: Profile :: i < n && |s| == n ==> Gain(U, i, s) > 0.0
}

// Condition 4: universal cooperation is strictly better for every player.
ghost predicate C4(n: nat, U: Game)
{
  forall i: nat :: i < n ==> U(i, AllC(n)) > U(i, AllD(n))
}

// -----------------------------------------------------------------------------
//  Mixed strategies and expected payoffs.
// -----------------------------------------------------------------------------

ghost predicate IsMixed(n: nat, p: seq<real>)
{
  |p| == n && forall k :: 0 <= k < n ==> 0.0 <= p[k] <= 1.0
}

// A mixture (1 - w) x + w y.  It is opaque, with its properties proved once
// below: products of real variables make the solver unreliable in larger
// contexts.
opaque ghost function Mix(w: real, x: real, y: real): real { (1.0 - w) * x + w * y }

// Expected payoff of player i given that players 0..|s|-1 have already drawn
// the actions in s and the remaining players draw independently from p.
ghost function EUfrom(n: nat, U: Game, i: nat, p: seq<real>, s: Profile): real
  requires |p| == n && |s| <= n
  decreases n - |s|
{
  if |s| == n then U(i, s)
  else Mix(p[|s|], EUfrom(n, U, i, p, s + [C]), EUfrom(n, U, i, p, s + [D]))
}

ghost function EU(n: nat, U: Game, i: nat, p: seq<real>): real
  requires |p| == n
{
  EUfrom(n, U, i, p, [])
}

// Nash equilibrium in mixed strategies.
ghost predicate IsNash(n: nat, U: Game, p: seq<real>)
{
  IsMixed(n, p) &&
  forall i: nat, q: real {:trigger EU(n, U, i, p[i := q])} ::
    i < n && 0.0 <= q <= 1.0 ==> EU(n, U, i, p) >= EU(n, U, i, p[i := q])
}

// A pure profile as a 0/1 mixed profile.
ghost function Prob(a: Action): real { if a == D then 1.0 else 0.0 }

ghost function Pure(s: Profile): seq<real>
  ensures |Pure(s)| == |s|
  ensures forall k :: 0 <= k < |s| ==> Pure(s)[k] == Prob(s[k])
{
  seq(|s|, k requires 0 <= k < |s| => Prob(s[k]))
}

// Nash equilibrium among pure profiles, with pure deviations only.  Lemma
// NashPure shows that for a pure profile this is the same as IsNash.
ghost predicate IsPureNash(n: nat, U: Game, s: Profile)
{
  |s| == n &&
  forall i: nat, a: Action {:trigger U(i, s[i := a])} ::
    i < n ==> U(i, s) >= U(i, s[i := a])
}

// -----------------------------------------------------------------------------
//  Arithmetic helpers (stated separately so the solver sees small goals).
// -----------------------------------------------------------------------------

lemma MulNonneg(a: real, b: real)
  requires a >= 0.0 && b >= 0.0
  ensures a * b >= 0.0
{
}

lemma MulPos(a: real, b: real)
  requires a > 0.0 && b > 0.0
  ensures a * b > 0.0
{
}

lemma MulMono(w: real, x: real, y: real)
  requires w >= 0.0 && x <= y
  ensures w * x <= w * y
{
  MulNonneg(w, y - x);
  assert w * y - w * x == w * (y - x);
}

lemma Bilinear(w: real, q: real, a0: real, a1: real, b0: real, b1: real)
  ensures (1.0 - w) * ((1.0 - q) * a0 + q * a1) + w * ((1.0 - q) * b0 + q * b1)
       == (1.0 - q) * ((1.0 - w) * a0 + w * b0) + q * ((1.0 - w) * a1 + w * b1)
{
}

lemma ConvexDiff(w: real, a: real, a': real, b: real, b': real)
  ensures ((1.0 - w) * a' + w * b') - ((1.0 - w) * a + w * b)
       == (1.0 - w) * (a' - a) + w * (b' - b)
{
}

lemma ConvexNonneg(w: real, x: real, y: real)
  requires 0.0 <= w <= 1.0 && x >= 0.0 && y >= 0.0
  ensures (1.0 - w) * x + w * y >= 0.0
{
  MulNonneg(1.0 - w, x);
  MulNonneg(w, y);
}

lemma ConvexPos(w: real, x: real, y: real)
  requires 0.0 <= w <= 1.0 && x > 0.0 && y > 0.0
  ensures (1.0 - w) * x + w * y > 0.0
{
  if w == 0.0 {
  } else if w == 1.0 {
  } else {
    MulPos(1.0 - w, x);
    MulPos(w, y);
  }
}

lemma ConvexLower(w: real, x: real, y: real, m: real)
  requires 0.0 <= w <= 1.0 && x >= m && y >= m
  ensures (1.0 - w) * x + w * y >= m
{
  ConvexNonneg(w, x - m, y - m);
  assert (1.0 - w) * x + w * y - m == (1.0 - w) * (x - m) + w * (y - m);
}

lemma ConvexUpper(w: real, x: real, y: real, m: real)
  requires 0.0 <= w <= 1.0 && x <= m && y <= m
  ensures (1.0 - w) * x + w * y <= m
{
  ConvexNonneg(w, m - x, m - y);
  assert m - ((1.0 - w) * x + w * y) == (1.0 - w) * (m - x) + w * (m - y);
}

lemma MixDef(w: real, x: real, y: real)
  ensures Mix(w, x, y) == (1.0 - w) * x + w * y
{
  reveal Mix();
}

lemma MixZero(x: real, y: real) ensures Mix(0.0, x, y) == x { reveal Mix(); }
lemma MixOne(x: real, y: real) ensures Mix(1.0, x, y) == y { reveal Mix(); }

lemma MixUpper(w: real, x: real, y: real, m: real)
  requires 0.0 <= w <= 1.0 && x <= m && y <= m
  ensures Mix(w, x, y) <= m
{
  reveal Mix();
  ConvexUpper(w, x, y, m);
}

lemma MixLower(w: real, x: real, y: real, m: real)
  requires 0.0 <= w <= 1.0 && x >= m && y >= m
  ensures Mix(w, x, y) >= m
{
  reveal Mix();
  ConvexLower(w, x, y, m);
}

// Shifting both arguments by g shifts the mixture by g.
lemma MixShift(w: real, x: real, y: real, g: real)
  ensures Mix(w, x + g, y + g) == Mix(w, x, y) + g
{
  reveal Mix();
}

// A mixture of two mixtures, with the order of mixing exchanged.
lemma MixBilinear(w: real, q: real, a0: real, a1: real, b0: real, b1: real,
                   ya: real, yb: real)
  requires ya == (1.0 - q) * a0 + q * a1 && yb == (1.0 - q) * b0 + q * b1
  ensures Mix(w, ya, yb) == (1.0 - q) * Mix(w, a0, b0) + q * Mix(w, a1, b1)
{
  reveal Mix();
  Bilinear(w, q, a0, a1, b0, b1);
}

// If both arguments increase (weakly, strictly), so does the mixture.
lemma MixIncrease(w: real, a: real, a': real, b: real, b': real)
  requires 0.0 <= w <= 1.0 && a' >= a && b' >= b
  ensures Mix(w, a', b') >= Mix(w, a, b)
  ensures (a' > a && b' > b) ==> Mix(w, a', b') > Mix(w, a, b)
{
  reveal Mix();
  ConvexDiff(w, a, a', b, b');
  ConvexNonneg(w, a' - a, b' - b);
  if a' > a && b' > b { ConvexPos(w, a' - a, b' - b); }
}

// -----------------------------------------------------------------------------
//  Basic facts about expected payoffs.
// -----------------------------------------------------------------------------

// From a prefix s onward, only the probabilities of the remaining players matter.
lemma EUfromIndependent(n: nat, U: Game, i: nat, p: seq<real>, p': seq<real>, s: Profile)
  requires |p| == n && |p'| == n && |s| <= n
  requires forall k :: |s| <= k < n ==> p[k] == p'[k]
  ensures EUfrom(n, U, i, p, s) == EUfrom(n, U, i, p', s)
  decreases n - |s|
{
  if |s| < n {
    EUfromIndependent(n, U, i, p, p', s + [C]);
    EUfromIndependent(n, U, i, p, p', s + [D]);
  }
}

// At a 0/1 profile the expected payoff is the payoff of the pure profile.
lemma EUfromPure(n: nat, U: Game, i: nat, t: Profile, s: Profile)
  requires |t| == n && |s| <= n && s == t[..|s|]
  ensures EUfrom(n, U, i, Pure(t), s) == U(i, t)
  decreases n - |s|
{
  if |s| == n {
    assert s == t;
  } else {
    var k := |s|;
    var xc := EUfrom(n, U, i, Pure(t), s + [C]);
    var xd := EUfrom(n, U, i, Pure(t), s + [D]);
    if t[k] == C {
      assert s + [C] == t[..k + 1];
      EUfromPure(n, U, i, t, s + [C]);
      MixZero(xc, xd);
    } else {
      assert s + [D] == t[..k + 1];
      EUfromPure(n, U, i, t, s + [D]);
      MixOne(xc, xd);
    }
  }
}

lemma EUPure(n: nat, U: Game, i: nat, t: Profile)
  requires |t| == n
  ensures EU(n, U, i, Pure(t)) == U(i, t)
{
  assert [] == t[..0];
  EUfromPure(n, U, i, t, []);
}

// The expected payoff of any player j is linear in the probability of any one
// player k (multilinearity of the mixed extension).
lemma EUfromLinear(n: nat, U: Game, j: nat, p: seq<real>, k: nat, q: real, s: Profile)
  requires |p| == n && k < n && |s| <= k
  ensures EUfrom(n, U, j, p[k := q], s)
       == (1.0 - q) * EUfrom(n, U, j, p[k := 0.0], s)
          + q * EUfrom(n, U, j, p[k := 1.0], s)
  decreases n - |s|
{
  var pq, p0, p1 := p[k := q], p[k := 0.0], p[k := 1.0];
  if |s| == k {
    EUfromIndependent(n, U, j, pq, p0, s + [C]);
    EUfromIndependent(n, U, j, pq, p0, s + [D]);
    EUfromIndependent(n, U, j, p1, p0, s + [C]);
    EUfromIndependent(n, U, j, p1, p0, s + [D]);
    var xc := EUfrom(n, U, j, p0, s + [C]);
    var xd := EUfrom(n, U, j, p0, s + [D]);
    assert EUfrom(n, U, j, pq, s) == Mix(q, xc, xd);
    assert EUfrom(n, U, j, p0, s) == Mix(0.0, xc, xd);
    assert EUfrom(n, U, j, p1, s) == Mix(1.0, xc, xd);
    MixDef(q, xc, xd);
    MixZero(xc, xd);
    MixOne(xc, xd);
  } else {
    var w := p[|s|];
    assert pq[|s|] == w && p0[|s|] == w && p1[|s|] == w;
    EUfromLinear(n, U, j, p, k, q, s + [C]);
    EUfromLinear(n, U, j, p, k, q, s + [D]);
    var a0 := EUfrom(n, U, j, p0, s + [C]);
    var a1 := EUfrom(n, U, j, p1, s + [C]);
    var b0 := EUfrom(n, U, j, p0, s + [D]);
    var b1 := EUfrom(n, U, j, p1, s + [D]);
    var ya := EUfrom(n, U, j, pq, s + [C]);
    var yb := EUfrom(n, U, j, pq, s + [D]);
    assert EUfrom(n, U, j, pq, s) == Mix(w, ya, yb);
    assert EUfrom(n, U, j, p0, s) == Mix(w, a0, b0);
    assert EUfrom(n, U, j, p1, s) == Mix(w, a1, b1);
    MixBilinear(w, q, a0, a1, b0, b1, ya, yb);
  }
}

lemma EULinear(n: nat, U: Game, j: nat, p: seq<real>, k: nat, q: real)
  requires |p| == n && k < n
  ensures EU(n, U, j, p[k := q])
       == (1.0 - q) * EU(n, U, j, p[k := 0.0]) + q * EU(n, U, j, p[k := 1.0])
{
  EUfromLinear(n, U, j, p, k, q, []);
}

// The expected gain of player i from defecting, given the others' mixing.
ghost function EGain(n: nat, U: Game, i: nat, p: seq<real>): real
  requires |p| == n && i < n
{
  EU(n, U, i, p[i := 1.0]) - EU(n, U, i, p[i := 0.0])
}

// Changing one's own probability from p[i] to q changes the expected payoff by
// (q - p[i]) times the expected gain from defecting.
lemma EUDeviate(n: nat, U: Game, i: nat, p: seq<real>, q: real)
  requires |p| == n && i < n
  ensures EU(n, U, i, p[i := q]) == EU(n, U, i, p) + (q - p[i]) * EGain(n, U, i, p)
{
  var e0 := EU(n, U, i, p[i := 0.0]);
  var e1 := EU(n, U, i, p[i := 1.0]);
  EULinear(n, U, i, p, i, q);
  EULinear(n, U, i, p, i, p[i]);
  assert p[i := p[i]] == p;
  assert EU(n, U, i, p[i := q]) == (1.0 - q) * e0 + q * e1;
  assert EU(n, U, i, p) == (1.0 - p[i]) * e0 + p[i] * e1;
  assert (1.0 - q) * e0 + q * e1
      == (1.0 - p[i]) * e0 + p[i] * e1 + (q - p[i]) * (e1 - e0);
}

// A pure profile in which one player k mixes: the expected payoff of any
// player j is the corresponding mixture of two pure payoffs.
lemma EUOneMixer(n: nat, U: Game, j: nat, t: Profile, k: nat, q: real)
  requires |t| == n && k < n
  ensures EU(n, U, j, Pure(t)[k := q])
       == (1.0 - q) * U(j, t[k := C]) + q * U(j, t[k := D])
{
  EULinear(n, U, j, Pure(t), k, q);
  assert Pure(t)[k := 0.0] == Pure(t[k := C]);
  assert Pure(t)[k := 1.0] == Pure(t[k := D]);
  EUPure(n, U, j, t[k := C]);
  EUPure(n, U, j, t[k := D]);
}

// If the others play the pure actions of t, the expected gain is the gain at t.
lemma EGainOthersPure(n: nat, U: Game, i: nat, p: seq<real>, t: Profile)
  requires |p| == n && |t| == n && i < n
  requires forall k :: 0 <= k < n && k != i ==> p[k] == Prob(t[k])
  ensures EGain(n, U, i, p) == Gain(U, i, t)
{
  assert p[i := 1.0] == Pure(t[i := D]);
  assert p[i := 0.0] == Pure(t[i := C]);
  EUPure(n, U, i, t[i := D]);
  EUPure(n, U, i, t[i := C]);
}

// -----------------------------------------------------------------------------
//  The sign of the expected gain.  If player i's gain from defecting is
//  non-negative (positive) against every pure profile of the others, it is
//  non-negative (positive) against every mixed profile of the others.
// -----------------------------------------------------------------------------

ghost predicate GainNonneg(n: nat, U: Game, i: nat)
  requires i < n
{
  forall s: Profile :: |s| == n ==> Gain(U, i, s) >= 0.0
}

ghost predicate GainPositive(n: nat, U: Game, i: nat)
  requires i < n
{
  forall s: Profile :: |s| == n ==> Gain(U, i, s) > 0.0
}

// Two prefixes that differ only in player i's action (C in s, D in s').
lemma DiffAbove(n: nat, U: Game, i: nat, p: seq<real>, s: Profile, s': Profile, strict: bool)
  requires IsMixed(n, p) && i < |s| <= n && |s'| == |s|
  requires s[i] == C && s' == s[i := D]
  requires GainNonneg(n, U, i)
  requires strict ==> GainPositive(n, U, i)
  ensures EUfrom(n, U, i, p, s') - EUfrom(n, U, i, p, s) >= 0.0
  ensures strict ==> EUfrom(n, U, i, p, s') - EUfrom(n, U, i, p, s) > 0.0
  decreases n - |s|
{
  if |s| == n {
    assert s[i := C] == s;
    assert EUfrom(n, U, i, p, s') - EUfrom(n, U, i, p, s) == Gain(U, i, s);
  } else {
    var w := p[|s|];
    assert (s + [C])[i := D] == s' + [C];
    assert (s + [D])[i := D] == s' + [D];
    DiffAbove(n, U, i, p, s + [C], s' + [C], strict);
    DiffAbove(n, U, i, p, s + [D], s' + [D], strict);
    var a, a' := EUfrom(n, U, i, p, s + [C]), EUfrom(n, U, i, p, s' + [C]);
    var b, b' := EUfrom(n, U, i, p, s + [D]), EUfrom(n, U, i, p, s' + [D]);
    assert EUfrom(n, U, i, p, s) == Mix(w, a, b);
    assert EUfrom(n, U, i, p, s') == Mix(w, a', b');
    MixIncrease(w, a, a', b, b');
  }
}

lemma DiffBelow(n: nat, U: Game, i: nat, p: seq<real>, s: Profile, strict: bool)
  requires IsMixed(n, p) && |s| <= i < n
  requires GainNonneg(n, U, i)
  requires strict ==> GainPositive(n, U, i)
  ensures EUfrom(n, U, i, p[i := 1.0], s) - EUfrom(n, U, i, p[i := 0.0], s) >= 0.0
  ensures strict ==>
    EUfrom(n, U, i, p[i := 1.0], s) - EUfrom(n, U, i, p[i := 0.0], s) > 0.0
  decreases n - |s|
{
  var p1, p0 := p[i := 1.0], p[i := 0.0];
  if |s| == i {
    EUfromIndependent(n, U, i, p1, p, s + [C]);
    EUfromIndependent(n, U, i, p1, p, s + [D]);
    EUfromIndependent(n, U, i, p0, p, s + [C]);
    EUfromIndependent(n, U, i, p0, p, s + [D]);
    var xc := EUfrom(n, U, i, p, s + [C]);
    var xd := EUfrom(n, U, i, p, s + [D]);
    assert EUfrom(n, U, i, p1, s) == Mix(1.0, xc, xd);
    assert EUfrom(n, U, i, p0, s) == Mix(0.0, xc, xd);
    MixOne(xc, xd);
    MixZero(xc, xd);
    assert (s + [C])[i := D] == s + [D];
    DiffAbove(n, U, i, p, s + [C], s + [D], strict);
  } else {
    var w := p[|s|];
    assert p1[|s|] == w && p0[|s|] == w;
    DiffBelow(n, U, i, p, s + [C], strict);
    DiffBelow(n, U, i, p, s + [D], strict);
    var a, a' := EUfrom(n, U, i, p0, s + [C]), EUfrom(n, U, i, p1, s + [C]);
    var b, b' := EUfrom(n, U, i, p0, s + [D]), EUfrom(n, U, i, p1, s + [D]);
    assert EUfrom(n, U, i, p0, s) == Mix(w, a, b);
    assert EUfrom(n, U, i, p1, s) == Mix(w, a', b');
    MixIncrease(w, a, a', b, b');
  }
}

lemma EGainNonneg(n: nat, U: Game, i: nat, p: seq<real>)
  requires IsMixed(n, p) && i < n && GainNonneg(n, U, i)
  ensures EGain(n, U, i, p) >= 0.0
{
  DiffBelow(n, U, i, p, [], false);
}

lemma EGainPositive(n: nat, U: Game, i: nat, p: seq<real>)
  requires IsMixed(n, p) && i < n && GainPositive(n, U, i)
  ensures EGain(n, U, i, p) > 0.0
{
  DiffBelow(n, U, i, p, [], true);
}

// In an equilibrium, a player whose expected gain from defecting is positive
// defects with probability one.
lemma PositiveGainPlaysD(n: nat, U: Game, i: nat, p: seq<real>)
  requires IsNash(n, U, p) && i < n
  requires EGain(n, U, i, p) > 0.0
  ensures p[i] == 1.0
{
  EUDeviate(n, U, i, p, 1.0);
  assert EU(n, U, i, p) >= EU(n, U, i, p[i := 1.0]);
  var e := EGain(n, U, i, p);
  assert (1.0 - p[i]) * e <= 0.0;
  if p[i] < 1.0 {
    MulPos(1.0 - p[i], e);
  }
}

// If the expected gain is non-negative, defecting with probability one is a
// best reply; if it is zero, every probability is a best reply.
lemma BestReplyD(n: nat, U: Game, i: nat, p: seq<real>, q: real)
  requires |p| == n && i < n && p[i] == 1.0 && 0.0 <= q <= 1.0
  requires EGain(n, U, i, p) >= 0.0
  ensures EU(n, U, i, p) >= EU(n, U, i, p[i := q])
{
  EUDeviate(n, U, i, p, q);
  var e := EGain(n, U, i, p);
  MulNonneg(1.0 - q, e);
  assert (q - 1.0) * e == -((1.0 - q) * e);
}

lemma BestReplyIndifferent(n: nat, U: Game, i: nat, p: seq<real>, q: real)
  requires |p| == n && i < n
  requires EGain(n, U, i, p) == 0.0
  ensures EU(n, U, i, p) == EU(n, U, i, p[i := q])
{
  EUDeviate(n, U, i, p, q);
}

// Bounds on expected payoffs.
lemma EUfromBounded(n: nat, U: Game, i: nat, p: seq<real>, s: Profile, lo: real, hi: real)
  requires IsMixed(n, p) && |s| <= n
  requires forall t: Profile :: |t| == n ==> lo <= U(i, t) <= hi
  ensures lo <= EUfrom(n, U, i, p, s) <= hi
  decreases n - |s|
{
  if |s| < n {
    EUfromBounded(n, U, i, p, s + [C], lo, hi);
    EUfromBounded(n, U, i, p, s + [D], lo, hi);
    var a, b := EUfrom(n, U, i, p, s + [C]), EUfrom(n, U, i, p, s + [D]);
    MixLower(p[|s|], a, b, lo);
    MixUpper(p[|s|], a, b, hi);
  }
}

// If player i defects for sure and every pure profile in which i defects gives
// i at least m, then i's expected payoff is at least m.
lemma EUfromFloorD(n: nat, U: Game, i: nat, p: seq<real>, s: Profile, m: real)
  requires IsMixed(n, p) && i < n && |s| <= n && p[i] == 1.0
  requires |s| > i ==> s[i] == D
  requires forall t: Profile :: |t| == n && t[i] == D ==> U(i, t) >= m
  ensures EUfrom(n, U, i, p, s) >= m
  decreases n - |s|
{
  if |s| < n {
    var a, b := EUfrom(n, U, i, p, s + [C]), EUfrom(n, U, i, p, s + [D]);
    EUfromFloorD(n, U, i, p, s + [D], m);
    if |s| == i {
      assert EUfrom(n, U, i, p, s) == Mix(1.0, a, b);
      MixOne(a, b);
    } else {
      EUfromFloorD(n, U, i, p, s + [C], m);
      MixLower(p[|s|], a, b, m);
    }
  }
}

// -----------------------------------------------------------------------------
//  Pure profiles: equilibrium with mixed deviations = equilibrium with pure
//  deviations ("a mixed deviation cannot do better than both pure actions").
// -----------------------------------------------------------------------------

lemma NashPure(n: nat, U: Game, t: Profile)
  requires |t| == n
  ensures IsNash(n, U, Pure(t)) <==> IsPureNash(n, U, t)
{
  var p := Pure(t);
  if IsNash(n, U, p) {
    forall i: nat, a: Action {:trigger U(i, t[i := a])} | i < n
      ensures U(i, t) >= U(i, t[i := a])
    {
      EUPure(n, U, i, t);
      assert p[i := Prob(a)] == Pure(t[i := a]);
      EUPure(n, U, i, t[i := a]);
      assert EU(n, U, i, p) >= EU(n, U, i, p[i := Prob(a)]);
    }
  }
  if IsPureNash(n, U, t) {
    forall i: nat, q: real {:trigger EU(n, U, i, p[i := q])} | i < n && 0.0 <= q <= 1.0
      ensures EU(n, U, i, p) >= EU(n, U, i, p[i := q])
    {
      EUPure(n, U, i, t);
      EUOneMixer(n, U, i, t, i, q);
      assert U(i, t) >= U(i, t[i := C]);
      assert U(i, t) >= U(i, t[i := D]);
      ConvexUpper(q, U(i, t[i := C]), U(i, t[i := D]), U(i, t));
    }
  }
}

// -----------------------------------------------------------------------------
//  THEOREM 7(a).
// -----------------------------------------------------------------------------

lemma Thm7a_AllDefect(n: nat, U: Game)
  ensures IsNash(n, U, Pure(AllD(n)))
     <==> forall i: nat :: i < n ==> Gain(U, i, AllD(n)) >= 0.0
{
  var d := AllD(n);
  NashPure(n, U, d);
  if IsPureNash(n, U, d) {
    forall i: nat | i < n ensures Gain(U, i, d) >= 0.0 {
      assert d[i := D] == d;
      assert U(i, d) >= U(i, d[i := C]);
    }
  }
  if forall i: nat :: i < n ==> Gain(U, i, d) >= 0.0 {
    forall i: nat, a: Action {:trigger U(i, d[i := a])} | i < n
      ensures U(i, d) >= U(i, d[i := a])
    {
      assert d[i := D] == d;
      assert Gain(U, i, d) >= 0.0;
      if a == C { assert U(i, d[i := D]) - U(i, d[i := C]) >= 0.0; }
    }
  }
}

lemma Thm7a_AllCooperate(n: nat, U: Game)
  ensures IsNash(n, U, Pure(AllC(n)))
     <==> forall i: nat :: i < n ==> Gain(U, i, AllC(n)) <= 0.0
{
  var c := AllC(n);
  NashPure(n, U, c);
  if IsPureNash(n, U, c) {
    forall i: nat | i < n ensures Gain(U, i, c) <= 0.0 {
      assert c[i := C] == c;
      assert U(i, c) >= U(i, c[i := D]);
    }
  }
  if forall i: nat :: i < n ==> Gain(U, i, c) <= 0.0 {
    forall i: nat, a: Action {:trigger U(i, c[i := a])} | i < n
      ensures U(i, c) >= U(i, c[i := a])
    {
      assert c[i := C] == c;
      assert Gain(U, i, c) <= 0.0;
      if a == D { assert U(i, c[i := D]) - U(i, c[i := C]) <= 0.0; }
    }
  }
}

// -----------------------------------------------------------------------------
//  The three levels of claim (Definition 6), levels 1 and 2.
// -----------------------------------------------------------------------------

// s^D is a Nash equilibrium and it is the only one, in pure or mixed strategies.
ghost predicate UniqueNashAllD(n: nat, U: Game)
{
  IsNash(n, U, Pure(AllD(n))) &&
  forall p: seq<real> :: IsNash(n, U, p) ==> p == Pure(AllD(n))
}

ghost predicate Level1(n: nat, U: Game) { IsNash(n, U, Pure(AllD(n))) && C4(n, U) }

ghost predicate Level2(n: nat, U: Game) { UniqueNashAllD(n, U) && C4(n, U) }

// Level 1 in terms of payoffs (Section 5, "Scope of this Application"):
// universal defection is a Pareto-dominated equilibrium exactly when no
// player gains by cooperating alone, g_i(s^D_-i) >= 0, and every player
// prefers universal cooperation, v_i > 0.
lemma Level1Iff(n: nat, U: Game)
  ensures Level1(n, U)
     <==> ((forall i: nat :: i < n ==> Gain(U, i, AllD(n)) >= 0.0) &&
           (forall i: nat :: i < n ==> U(i, AllC(n)) > U(i, AllD(n))))
{
  Thm7a_AllDefect(n, U);
}

// -----------------------------------------------------------------------------
//  THEOREM 7(b).
// -----------------------------------------------------------------------------

lemma C3GivesGainPositive(n: nat, U: Game, i: nat)
  requires C3(n, U) && i < n
  ensures GainPositive(n, U, i) && GainNonneg(n, U, i)
{
}

// Claim (i): s^D is the unique Nash equilibrium, in pure or mixed strategies.
lemma Thm7b_Unique(n: nat, U: Game)
  requires C3(n, U)
  ensures UniqueNashAllD(n, U)
{
  Thm7a_AllDefect(n, U);
  forall p: seq<real> | IsNash(n, U, p) ensures p == Pure(AllD(n)) {
    forall i: nat | i < n ensures p[i] == 1.0 {
      C3GivesGainPositive(n, U, i);
      EGainPositive(n, U, i, p);
      PositiveGainPlaysD(n, U, i, p);
    }
  }
}

// Claim (ii): the equilibrium is strict.  Any unilateral deviation, pure or
// mixed, strictly lowers the deviator's payoff.
lemma Thm7b_Strict(n: nat, U: Game, i: nat, q: real)
  requires C3(n, U) && i < n && 0.0 <= q < 1.0
  ensures EU(n, U, i, Pure(AllD(n))[i := q]) < EU(n, U, i, Pure(AllD(n)))
{
  var d := AllD(n);
  EUOneMixer(n, U, i, d, i, q);
  EUPure(n, U, i, d);
  assert d[i := D] == d;
  var g := Gain(U, i, d);
  assert g > 0.0;
  assert (1.0 - q) * U(i, d[i := C]) + q * U(i, d) == U(i, d) - (1.0 - q) * g;
  MulPos(1.0 - q, g);
}

// Theorem 7(b): level 2 holds.  Claim (iii), Pareto-domination, is C4 itself.
lemma Thm7b(n: nat, U: Game)
  requires n >= 2          // Condition 1
  requires C3(n, U) && C4(n, U)
  ensures Level2(n, U)
  ensures forall i: nat, q: real {:trigger EU(n, U, i, Pure(AllD(n))[i := q])} ::
            i < n && 0.0 <= q < 1.0 ==>
            EU(n, U, i, Pure(AllD(n))[i := q]) < EU(n, U, i, Pure(AllD(n)))
  ensures forall i: nat :: i < n ==> U(i, AllC(n)) > U(i, AllD(n))
{
  Thm7b_Unique(n, U);
  forall i: nat, q: real {:trigger EU(n, U, i, Pure(AllD(n))[i := q])}
    | i < n && 0.0 <= q < 1.0
    ensures EU(n, U, i, Pure(AllD(n))[i := q]) < EU(n, U, i, Pure(AllD(n)))
  {
    Thm7b_Strict(n, U, i, q);
  }
}

// Level 2 implies level 1, and uniqueness among mixed profiles implies
// uniqueness among pure profiles.
lemma PureInjective(s: Profile, t: Profile)
  requires Pure(s) == Pure(t)
  ensures s == t
{
  assert |s| == |t|;
  forall k | 0 <= k < |s| ensures s[k] == t[k] {
    assert Pure(s)[k] == Pure(t)[k];
  }
}

lemma UniqueAmongPure(n: nat, U: Game, s: Profile)
  requires UniqueNashAllD(n, U) && IsPureNash(n, U, s)
  ensures s == AllD(n)
{
  NashPure(n, U, s);
  PureInjective(s, AllD(n));
}

// -----------------------------------------------------------------------------
//  Negative externalities and the security level (the sentence after
//  Proposition 8: "this holds whenever defection by others lowers a player's
//  payoff, as Condition 2 requires").
// -----------------------------------------------------------------------------

// Defection by another player never raises player i's payoff.
ghost predicate NegativeExternalities(n: nat, U: Game)
{
  forall i: nat, j: nat, s: Profile {:trigger U(i, s[j := D]), U(i, s[j := C])} ::
    i < n && j < n && i != j && |s| == n ==> U(i, s[j := D]) <= U(i, s[j := C])
}

// The profile s with players 0..k-1 switched to D.
ghost function FlipTo(s: Profile, k: nat): Profile
  requires k <= |s|
  ensures |FlipTo(s, k)| == |s|
{
  seq(|s|, j requires 0 <= j < |s| => if j < k then D else s[j])
}

lemma FlipLowers(n: nat, U: Game, i: nat, s: Profile, k: nat)
  requires NegativeExternalities(n, U)
  requires i < n && |s| == n && s[i] == D && k <= n
  ensures U(i, s) >= U(i, FlipTo(s, k))
  decreases k
{
  if k == 0 {
    assert FlipTo(s, 0) == s;
  } else {
    FlipLowers(n, U, i, s, k - 1);
    var f := FlipTo(s, k - 1);
    assert FlipTo(s, k) == f[k - 1 := D];
    if k - 1 == i || s[k - 1] == D {
      assert f[k - 1 := D] == f;
    } else {
      assert f[k - 1 := C] == f;
      assert U(i, f[k - 1 := D]) <= U(i, f[k - 1 := C]);
    }
  }
}

// With negative externalities, a defector never gets less than P_i = U_i(s^D).
lemma NegativeExternalitiesGiveFloor(n: nat, U: Game, i: nat, s: Profile)
  requires NegativeExternalities(n, U)
  requires i < n && |s| == n && s[i] == D
  ensures U(i, s) >= U(i, AllD(n))
{
  FlipLowers(n, U, i, s, n);
  assert FlipTo(s, n) == AllD(n);
}
