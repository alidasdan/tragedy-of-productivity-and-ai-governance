// =============================================================================
//  Repeated.dfy -- one player's decision problem in a discounted repeated game,
//  and the two general facts that Proposition 8 of the paper rests on.
//
//    Verification theorem   (sufficiency: "one-period departures suffice")
//    Deviation bounds       (necessity: a named deviation is profitable)
//
//  Run:   dafny verify Repeated.dfy
//
//  MODEL.  Fix one player and the strategies of all the others.  What the
//  player then faces is a decision problem (an "environment"):
//
//    * a history h is the sequence of (own action, observation) pairs so far;
//    * payoff(a, h) is the player's expected stage payoff from action a at h;
//    * dist(a, h) is the distribution of the next observation, as a finite
//      list of (probability, observation) pairs;
//    * delta is the discount factor, and all stage payoffs lie in [lo, hi].
//
//  A strategy maps every history to the probability of playing D, so it may
//  be mixed and may depend on the player's own past actions (it need not be
//  public).  Payoffs are discounted averages, (1 - delta) * sum delta^t u_t.
//
//  THE VALUE WITHOUT LIMITS.  Dafny has no infinite sums.  Val(.., T, term) is
//  the expected discounted average payoff of the first T periods, with every
//  later period replaced by the constant `term`.  With term = lo it is a lower
//  bound on the true value and with term = hi an upper bound, and the two
//  differ by exactly delta^T (hi - lo) (lemma ValGap), which tends to zero
//  (lemma DecayVanishes).  So the true value of a strategy is the unique real
//  W with  Val(.., T, lo) <= W <= Val(.., T, hi)  for every T: predicate
//  IsValue, with uniqueness proved in lemma ValueUnique.
//
//  A strategy with value W is a best reply at h when no strategy's lower
//  truncation exceeds W (predicate BestReply).  This implies that no strategy
//  has a value above W (lemma BestReplyDominatesValues); conversely, since
//  lower truncations increase to the value, the usual definition implies it.
//
//  PROOF ENGINEERING.  Products of real variables make the SMT solver
//  unreliable.  All multiplication is therefore confined to four opaque
//  functions (Wt, Disc and Decay here, Mix in Games.dfy) whose algebraic
//  properties are proved once, in small lemmas; the game-theoretic proofs use
//  only those properties and linear arithmetic.
// =============================================================================

include "Games.dfy"

// -----------------------------------------------------------------------------
//  The arithmetic building blocks (the mixture Mix is in Games.dfy).
// -----------------------------------------------------------------------------

// A weighted term  w * x.
opaque ghost function Wt(w: real, x: real): real { w * x }

// A discounted average  (1 - d) u + d c  of today's payoff u and a continuation c.
opaque ghost function Disc(d: real, u: real, c: real): real { (1.0 - d) * u + d * c }

// The error term  d^T K.
ghost function Decay(d: real, K: real, T: nat): real
{
  if T == 0 then K else Wt(d, Decay(d, K, T - 1))
}

lemma WtZero(x: real) ensures Wt(0.0, x) == 0.0 { reveal Wt(); }
lemma WtOne(x: real) ensures Wt(1.0, x) == x { reveal Wt(); }

lemma WtMono(w: real, x: real, y: real)
  requires w >= 0.0 && x <= y
  ensures Wt(w, x) <= Wt(w, y)
{
  reveal Wt();
  MulNonneg(w, y - x);
  assert w * y - w * x == w * (y - x);
}

lemma WtNonneg(w: real, x: real)
  requires w >= 0.0 && x >= 0.0
  ensures Wt(w, x) >= 0.0
{
  reveal Wt();
  MulNonneg(w, x);
}

lemma WtAdd(w1: real, w2: real, x: real)
  ensures Wt(w1 + w2, x) == Wt(w1, x) + Wt(w2, x)
{
  reveal Wt();
}

lemma WtDiff(w: real, x: real, y: real)
  ensures Wt(w, x) - Wt(w, y) == Wt(w, x - y)
{
  reveal Wt();
}

lemma WtNeg(w: real, x: real)
  ensures Wt(w, -x) == -Wt(w, x)
{
  reveal Wt();
}

lemma DiscMono(d: real, u: real, u': real, c: real, c': real)
  requires 0.0 <= d <= 1.0 && u <= u' && c <= c'
  ensures Disc(d, u, c) <= Disc(d, u', c')
{
  reveal Disc();
  MulNonneg(1.0 - d, u' - u);
  MulNonneg(d, c' - c);
  assert (1.0 - d) * u' - (1.0 - d) * u == (1.0 - d) * (u' - u);
  assert d * c' - d * c == d * (c' - c);
}

lemma DiscConst(d: real, x: real)
  ensures Disc(d, x, x) == x
{
  reveal Disc();
}

// Disc(d, u, c + e) = Disc(d, u, c) + d e.
lemma DiscShift(d: real, u: real, c: real, e: real)
  ensures Disc(d, u, c + e) == Disc(d, u, c) + Wt(d, e)
{
  reveal Disc();
  reveal Wt();
}

lemma DecayStep(d: real, K: real, T: nat)
  requires T > 0
  ensures Decay(d, K, T) == Wt(d, Decay(d, K, T - 1))
{
}

lemma DecayNonneg(d: real, K: real, T: nat)
  requires d >= 0.0 && K >= 0.0
  ensures Decay(d, K, T) >= 0.0
{
  if T > 0 {
    DecayNonneg(d, K, T - 1);
    WtNonneg(d, Decay(d, K, T - 1));
  }
}

lemma DecayMono(d: real, K: real, K': real, T: nat)
  requires d >= 0.0 && K <= K'
  ensures Decay(d, K, T) <= Decay(d, K', T)
{
  if T > 0 {
    DecayMono(d, K, K', T - 1);
    WtMono(d, Decay(d, K, T - 1), Decay(d, K', T - 1));
  }
}

lemma DecayNeg(d: real, K: real, T: nat)
  ensures Decay(d, -K, T) == -Decay(d, K, T)
{
  if T > 0 {
    DecayNeg(d, K, T - 1);
    WtNeg(d, Decay(d, K, T - 1));
  }
}

// d^T K tends to zero.  First: d^T K (1 + T (1 - d)) <= K.
lemma DecayStepAlgebra(d: real, x: real, K: real, t: real)
  requires 0.0 <= d < 1.0 && 0.0 <= x <= K && t >= 0.0
  requires x * (1.0 + t * (1.0 - d)) <= K
  ensures 0.0 <= d * x <= K
  ensures (d * x) * (1.0 + (t + 1.0) * (1.0 - d)) <= K
{
  var c := 1.0 - d;
  var y := x * (1.0 + t * c);
  // (d x)(1 + (t+1) c) = d y + d x c <= d K + d K c = K (1 - c^2) <= K.
  assert (d * x) * (1.0 + (t + 1.0) * c) == d * y + (d * c) * x;
  MulMono(d, y, K);
  MulNonneg(d, c);
  MulMono(d * c, x, K);
  assert d * K + (d * c) * K == K - (c * c) * K;
  MulNonneg(c, c);
  MulNonneg(c * c, K);
  MulNonneg(d, x);
  MulMono(d, x, K);
  MulMono(K, d, 1.0);
}

lemma DecayBound(d: real, K: real, T: nat)
  requires 0.0 <= d < 1.0 && K >= 0.0
  ensures 0.0 <= Decay(d, K, T) <= K
  ensures Decay(d, K, T) * (1.0 + (T as real) * (1.0 - d)) <= K
{
  if T > 0 {
    DecayBound(d, K, T - 1);
    var x := Decay(d, K, T - 1);
    assert Decay(d, K, T) == d * x by { reveal Wt(); }
    assert (T as real) == ((T - 1) as real) + 1.0;
    DecayStepAlgebra(d, x, K, (T - 1) as real);
  }
}

// A horizon T >= 1 with (1 + T c) eps > K.
lemma HorizonAlgebra(t: real, x: real, eps: real, c: real, K: real)
  requires eps > 0.0 && c > 0.0 && t > x && x * (eps * c) == K
  ensures (1.0 + t * c) * eps > K
{
  var z := eps * c;
  MulPos(eps, c);
  MulPos(t - x, z);
  assert (t - x) * z == t * z - x * z;
  assert (1.0 + t * c) * eps == eps + t * z;
}

lemma QuotientNonneg(K: real, z: real)
  requires K >= 0.0 && z > 0.0
  ensures K / z >= 0.0
  ensures (K / z) * z == K
{
  var x := K / z;
  if x < 0.0 {
    MulPos(-x, z);
    assert (-x) * z == -(x * z);
  }
}

lemma ChooseHorizon(K: real, eps: real, c: real) returns (T: nat)
  requires K >= 0.0 && eps > 0.0 && c > 0.0
  ensures T >= 1
  ensures (1.0 + (T as real) * c) * eps > K
{
  MulPos(eps, c);
  QuotientNonneg(K, eps * c);
  var x := K / (eps * c);
  T := x.Floor + 1;
  HorizonAlgebra(T as real, x, eps, c, K);
}

lemma CancelPositive(x: real, eps: real, m: real)
  requires m > 0.0 && x * m < eps * m
  ensures x < eps
{
  if x >= eps {
    MulNonneg(x - eps, m);
    assert (x - eps) * m == x * m - eps * m;
  }
}

lemma DecayVanishes(d: real, K: real, eps: real) returns (T: nat)
  requires 0.0 <= d < 1.0 && K >= 0.0 && eps > 0.0
  ensures T >= 1
  ensures Decay(d, K, T) < eps
{
  T := ChooseHorizon(K, eps, 1.0 - d);
  DecayBound(d, K, T);
  var m := 1.0 + (T as real) * (1.0 - d);
  MulNonneg(T as real, 1.0 - d);
  assert m >= 1.0;
  assert m * eps == eps * m;
  CancelPositive(Decay(d, K, T), eps, m);
}

// If x <= b + d^T K for every T, then x <= b.
lemma LimitUpper(d: real, K: real, x: real, b: real)
  requires 0.0 <= d < 1.0 && K >= 0.0
  requires forall T: nat :: x <= b + Decay(d, K, T)
  ensures x <= b
{
  if x > b {
    var T := DecayVanishes(d, K, x - b);
    assert x <= b + Decay(d, K, T);
  }
}

// -----------------------------------------------------------------------------
//  Environments, strategies and truncated values.
// -----------------------------------------------------------------------------

type Hist<O> = seq<(Action, O)>

datatype Env<!O> = Env(
  delta: real,
  lo: real,
  hi: real,
  payoff: (Action, Hist<O>) -> real,
  dist: (Action, Hist<O>) -> seq<(real, O)>)

ghost function SumW<O>(l: seq<(real, O)>): real
{
  if |l| == 0 then 0.0 else l[0].0 + SumW(l[1..])
}

// A finite probability distribution.
ghost predicate IsDist<O>(l: seq<(real, O)>)
{
  (forall j :: 0 <= j < |l| ==> l[j].0 >= 0.0) && SumW(l) == 1.0
}

ghost predicate ValidEnv<O(!new)>(E: Env<O>)
{
  0.0 <= E.delta < 1.0 && E.lo <= E.hi &&
  (forall a: Action, h: Hist<O> :: E.lo <= E.payoff(a, h) <= E.hi) &&
  (forall a: Action, h: Hist<O> :: IsDist(E.dist(a, h)))
}

ghost predicate ValidStrategy<O(!new)>(sg: Hist<O> -> real)
{
  forall h: Hist<O> :: 0.0 <= sg(h) <= 1.0
}

ghost function Val<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, T: nat, term: real): real
  decreases T, 1, 0
{
  if T == 0 then term
  else Mix(sg(h), Branch(E, sg, h, C, T, term), Branch(E, sg, h, D, T, term))
}

// Value of playing a now and following sg afterwards.
ghost function Branch<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real): real
  requires T > 0
  decreases T, 0, 0
{
  Disc(E.delta, E.payoff(a, h), Cont(E, sg, h, a, T - 1, term, E.dist(a, h)))
}

// Expected continuation value over the observations listed in l.
ghost function Cont<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
                       l: seq<(real, O)>): real
  decreases T, 2, |l|
{
  if |l| == 0 then 0.0
  else Wt(l[0].0, Val(E, sg, h + [(a, l[0].1)], T, term)) + Cont(E, sg, h, a, T, term, l[1..])
}

// Expectation of a function V of the next history.
ghost function EV<O>(V: Hist<O> -> real, h: Hist<O>, a: Action, l: seq<(real, O)>): real
{
  if |l| == 0 then 0.0
  else Wt(l[0].0, V(h + [(a, l[0].1)])) + EV(V, h, a, l[1..])
}

ghost predicate IsValue<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real)
{
  forall T: nat :: Val(E, sg, h, T, E.lo) <= W <= Val(E, sg, h, T, E.hi)
}

ghost predicate BestReply<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real)
{
  IsValue(E, sg, h, W) &&
  forall sg': Hist<O> -> real, T: nat :: ValidStrategy(sg') ==> Val(E, sg', h, T, E.lo) <= W
}

ghost predicate HasBestReplyValue<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>)
{
  exists W: real :: BestReply(E, sg, h, W)
}

// The strategy is a best reply after every history.
ghost predicate BestReplyEverywhere<O(!new)>(E: Env<O>, sg: Hist<O> -> real)
{
  forall h: Hist<O> :: HasBestReplyValue(E, sg, h)
}

// -----------------------------------------------------------------------------
//  Bounds on continuation values.
// -----------------------------------------------------------------------------

lemma TailIndex<O>(l: seq<(real, O)>)
  requires |l| > 0
  ensures forall j :: 0 <= j < |l| - 1 ==> l[1..][j] == l[j + 1]
{
}

// If every listed continuation is at most V(next history), the expected
// continuation is at most the expectation of V.
lemma ContUpper<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
                   l: seq<(real, O)>, V: Hist<O> -> real)
  requires forall j :: 0 <= j < |l| ==> l[j].0 >= 0.0
  requires forall j :: 0 <= j < |l| ==>
             Val(E, sg, h + [(a, l[j].1)], T, term) <= V(h + [(a, l[j].1)])
  ensures Cont(E, sg, h, a, T, term, l) <= EV(V, h, a, l)
  decreases |l|
{
  if |l| > 0 {
    TailIndex(l);
    ContUpper(E, sg, h, a, T, term, l[1..], V);
    WtMono(l[0].0, Val(E, sg, h + [(a, l[0].1)], T, term), V(h + [(a, l[0].1)]));
  }
}

lemma ContLower<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
                   l: seq<(real, O)>, V: Hist<O> -> real)
  requires forall j :: 0 <= j < |l| ==> l[j].0 >= 0.0
  requires forall j :: 0 <= j < |l| ==>
             Val(E, sg, h + [(a, l[j].1)], T, term) >= V(h + [(a, l[j].1)])
  ensures Cont(E, sg, h, a, T, term, l) >= EV(V, h, a, l)
  decreases |l|
{
  if |l| > 0 {
    TailIndex(l);
    ContLower(E, sg, h, a, T, term, l[1..], V);
    WtMono(l[0].0, V(h + [(a, l[0].1)]), Val(E, sg, h + [(a, l[0].1)], T, term));
  }
}

// The same with a constant bound b on every listed continuation.
lemma ContLowerConst<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
                        l: seq<(real, O)>, b: real)
  requires forall j :: 0 <= j < |l| ==> l[j].0 >= 0.0
  requires forall j :: 0 <= j < |l| ==> Val(E, sg, h + [(a, l[j].1)], T, term) >= b
  ensures Cont(E, sg, h, a, T, term, l) >= Wt(SumW(l), b)
  decreases |l|
{
  if |l| == 0 {
    WtZero(b);
  } else {
    TailIndex(l);
    ContLowerConst(E, sg, h, a, T, term, l[1..], b);
    WtMono(l[0].0, b, Val(E, sg, h + [(a, l[0].1)], T, term));
    WtAdd(l[0].0, SumW(l[1..]), b);
  }
}

// Lists with one and with two observations.
lemma ContSingle<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
                    w: real, o: O)
  ensures Cont(E, sg, h, a, T, term, [(w, o)]) == Wt(w, Val(E, sg, h + [(a, o)], T, term))
{
  var l := [(w, o)];
  assert l[1..] == [];
  assert Cont(E, sg, h, a, T, term, l)
      == Wt(l[0].0, Val(E, sg, h + [(a, l[0].1)], T, term)) + Cont(E, sg, h, a, T, term, l[1..]);
  assert Cont(E, sg, h, a, T, term, []) == 0.0;
}

lemma Cont1<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real, o: O)
  ensures Cont(E, sg, h, a, T, term, [(1.0, o)]) == Val(E, sg, h + [(a, o)], T, term)
{
  ContSingle(E, sg, h, a, T, term, 1.0, o);
  WtOne(Val(E, sg, h + [(a, o)], T, term));
}

lemma Cont2<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat, term: real,
               w0: real, o0: O, w1: real, o1: O)
  ensures Cont(E, sg, h, a, T, term, [(w0, o0), (w1, o1)])
       == Wt(w0, Val(E, sg, h + [(a, o0)], T, term)) + Wt(w1, Val(E, sg, h + [(a, o1)], T, term))
{
  var l := [(w0, o0), (w1, o1)];
  assert l[1..] == [(w1, o1)];
  ContSingle(E, sg, h, a, T, term, w1, o1);
  assert Cont(E, sg, h, a, T, term, l)
      == Wt(l[0].0, Val(E, sg, h + [(a, l[0].1)], T, term)) + Cont(E, sg, h, a, T, term, l[1..]);
}

lemma EVSingle<O>(V: Hist<O> -> real, h: Hist<O>, a: Action, w: real, o: O)
  ensures EV(V, h, a, [(w, o)]) == Wt(w, V(h + [(a, o)]))
{
  var l := [(w, o)];
  assert l[1..] == [];
  assert EV(V, h, a, l) == Wt(l[0].0, V(h + [(a, l[0].1)])) + EV(V, h, a, l[1..]);
  assert EV(V, h, a, []) == 0.0;
}

lemma EV1<O>(V: Hist<O> -> real, h: Hist<O>, a: Action, o: O)
  ensures EV(V, h, a, [(1.0, o)]) == V(h + [(a, o)])
{
  EVSingle(V, h, a, 1.0, o);
  WtOne(V(h + [(a, o)]));
}

lemma EV2<O>(V: Hist<O> -> real, h: Hist<O>, a: Action, w0: real, o0: O, w1: real, o1: O)
  ensures EV(V, h, a, [(w0, o0), (w1, o1)])
       == Wt(w0, V(h + [(a, o0)])) + Wt(w1, V(h + [(a, o1)]))
{
  var l := [(w0, o0), (w1, o1)];
  assert l[1..] == [(w1, o1)];
  EVSingle(V, h, a, w1, o1);
  assert EV(V, h, a, l) == Wt(l[0].0, V(h + [(a, l[0].1)])) + EV(V, h, a, l[1..]);
}

// -----------------------------------------------------------------------------
//  The truncation gap, and uniqueness of the value.
// -----------------------------------------------------------------------------

lemma ContGap<O>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, a: Action, T: nat,
                 l: seq<(real, O)>, g: real)
  requires forall j :: 0 <= j < |l| ==>
             Val(E, sg, h + [(a, l[j].1)], T, E.hi) - Val(E, sg, h + [(a, l[j].1)], T, E.lo) == g
  ensures Cont(E, sg, h, a, T, E.hi, l) - Cont(E, sg, h, a, T, E.lo, l) == Wt(SumW(l), g)
  decreases |l|
{
  if |l| == 0 {
    WtZero(g);
  } else {
    TailIndex(l);
    ContGap(E, sg, h, a, T, l[1..], g);
    WtDiff(l[0].0, Val(E, sg, h + [(a, l[0].1)], T, E.hi), Val(E, sg, h + [(a, l[0].1)], T, E.lo));
    WtAdd(l[0].0, SumW(l[1..]), g);
  }
}

// The upper and lower truncations differ by exactly delta^T (hi - lo).
lemma ValGap<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, T: nat)
  requires ValidEnv(E)
  ensures Val(E, sg, h, T, E.hi) - Val(E, sg, h, T, E.lo) == Decay(E.delta, E.hi - E.lo, T)
  decreases T
{
  if T > 0 {
    var g' := Decay(E.delta, E.hi - E.lo, T - 1);
    var g := Decay(E.delta, E.hi - E.lo, T);
    assert g == Wt(E.delta, g');
    forall a: Action
      ensures Branch(E, sg, h, a, T, E.hi) == Branch(E, sg, h, a, T, E.lo) + g
    {
      var l := E.dist(a, h);
      forall j | 0 <= j < |l|
        ensures Val(E, sg, h + [(a, l[j].1)], T - 1, E.hi)
              - Val(E, sg, h + [(a, l[j].1)], T - 1, E.lo) == g'
      {
        ValGap(E, sg, h + [(a, l[j].1)], T - 1);
      }
      ContGap(E, sg, h, a, T - 1, l, g');
      assert IsDist(l);
      WtOne(g');
      var cl := Cont(E, sg, h, a, T - 1, E.lo, l);
      assert Cont(E, sg, h, a, T - 1, E.hi, l) == cl + g';
      DiscShift(E.delta, E.payoff(a, h), cl, g');
    }
    MixShift(sg(h), Branch(E, sg, h, C, T, E.lo), Branch(E, sg, h, D, T, E.lo), g);
  }
}

lemma ValueAtMost<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real, W': real)
  requires ValidEnv(E)
  requires IsValue(E, sg, h, W) && IsValue(E, sg, h, W')
  ensures W <= W'
{
  var K := E.hi - E.lo;
  forall T: nat ensures W <= W' + Decay(E.delta, K, T) {
    ValGap(E, sg, h, T);
    assert Val(E, sg, h, T, E.lo) <= W' && W <= Val(E, sg, h, T, E.hi);
  }
  LimitUpper(E.delta, K, W, W');
}

lemma ValueUnique<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real, W': real)
  requires ValidEnv(E)
  requires IsValue(E, sg, h, W) && IsValue(E, sg, h, W')
  ensures W == W'
{
  ValueAtMost(E, sg, h, W, W');
  ValueAtMost(E, sg, h, W', W);
}

// A best reply in the sense above is one in the usual sense: no strategy has
// a value above W.
lemma BestReplyDominatesValues<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real,
                                        sg': Hist<O> -> real, W': real)
  requires ValidEnv(E)
  requires BestReply(E, sg, h, W)
  requires ValidStrategy(sg') && IsValue(E, sg', h, W')
  ensures W' <= W
{
  var K := E.hi - E.lo;
  forall T: nat ensures W' <= W + Decay(E.delta, K, T) {
    ValGap(E, sg', h, T);
    assert Val(E, sg', h, T, E.lo) <= W;
    assert W' <= Val(E, sg', h, T, E.hi);
  }
  LimitUpper(E.delta, K, W', W);
}

// The converse bridge, under an explicit hypothesis.  If every strategy has a
// value at h (true by the completeness of the real numbers, which is NOT
// proved here and is therefore a hypothesis of this lemma, not an axiom), then
// the usual definition -- no strategy has a value above W -- implies BestReply.
// Together with BestReplyDominatesValues: given existence of values, the two
// definitions agree.
ghost predicate EveryStrategyHasValue<O(!new)>(E: Env<O>, h: Hist<O>)
{
  forall sg': Hist<O> -> real :: ValidStrategy(sg') ==> exists W': real :: IsValue(E, sg', h, W')
}

ghost predicate NoHigherValue<O(!new)>(E: Env<O>, h: Hist<O>, W: real)
{
  forall sg': Hist<O> -> real, W': real ::
    ValidStrategy(sg') && IsValue(E, sg', h, W') ==> W' <= W
}

lemma UsualDefinitionGivesBestReply<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>, W: real)
  requires IsValue(E, sg, h, W)
  requires EveryStrategyHasValue(E, h)
  requires NoHigherValue(E, h, W)
  ensures BestReply(E, sg, h, W)
{
  forall sg': Hist<O> -> real, T: nat | ValidStrategy(sg')
    ensures Val(E, sg', h, T, E.lo) <= W
  {
    var W': real :| IsValue(E, sg', h, W');
    assert Val(E, sg', h, T, E.lo) <= W';
    assert W' <= W;
  }
}

// The textbook definition of "best reply after every history": the strategy
// has a value, and no strategy has a higher one.
ghost predicate HasUsualBestReplyValue<O(!new)>(E: Env<O>, sg: Hist<O> -> real, h: Hist<O>)
{
  exists W: real :: IsValue(E, sg, h, W) && NoHigherValue(E, h, W)
}

ghost predicate UsualBestReplyEverywhere<O(!new)>(E: Env<O>, sg: Hist<O> -> real)
{
  forall h: Hist<O> :: HasUsualBestReplyValue(E, sg, h)
}

// THE ANALYTIC HYPOTHESIS: every strategy has a discounted value after every
// history.  It is a consequence of the completeness of the real numbers (a
// bounded discounted sum converges).  It is not proved in these files; it
// appears only as an explicit hypothesis of the lemmas named "...Textbook...".
ghost predicate ValuesExist<O(!new)>(E: Env<O>)
{
  forall h: Hist<O> :: EveryStrategyHasValue(E, h)
}

// Given that values exist, the definition used in these files and the
// textbook definition are the same.
lemma DefinitionsAgree<O(!new)>(E: Env<O>, sg: Hist<O> -> real)
  requires ValidEnv(E) && ValuesExist(E)
  ensures BestReplyEverywhere(E, sg) <==> UsualBestReplyEverywhere(E, sg)
{
  if BestReplyEverywhere(E, sg) {
    forall h: Hist<O> ensures HasUsualBestReplyValue(E, sg, h) {
      assert HasBestReplyValue(E, sg, h);
      var W: real :| BestReply(E, sg, h, W);
      forall sg': Hist<O> -> real, W': real | ValidStrategy(sg') && IsValue(E, sg', h, W')
        ensures W' <= W
      {
        BestReplyDominatesValues(E, sg, h, W, sg', W');
      }
      assert IsValue(E, sg, h, W) && NoHigherValue(E, h, W);
    }
  }
  if UsualBestReplyEverywhere(E, sg) {
    forall h: Hist<O> ensures HasBestReplyValue(E, sg, h) {
      assert HasUsualBestReplyValue(E, sg, h);
      var W: real :| IsValue(E, sg, h, W) && NoHigherValue(E, h, W);
      assert EveryStrategyHasValue(E, h);
      UsualDefinitionGivesBestReply(E, sg, h, W);
    }
  }
}

// -----------------------------------------------------------------------------
//  VERIFICATION THEOREM (sufficiency).
//
//  Let V assign a number in [lo, hi] to every history, such that no single
//  action followed by V does better than V:
//
//      (1 - delta) payoff(a, h) + delta E[V(next)] <= V(h)   for all a, h.
//
//  Then no strategy whatever, from any history, obtains more than V.  If a
//  pure strategy attains equality at every history, its value is V and it is
//  a best reply after every history.  This is the precise content of "one-
//  period departures suffice" in the proof of Proposition 8(i).
// -----------------------------------------------------------------------------

ghost function OneStep<O>(E: Env<O>, V: Hist<O> -> real, a: Action, h: Hist<O>): real
{
  Disc(E.delta, E.payoff(a, h), EV(V, h, a, E.dist(a, h)))
}

ghost predicate Supersolution<O(!new)>(E: Env<O>, V: Hist<O> -> real)
{
  (forall h: Hist<O> :: E.lo <= V(h) <= E.hi) &&
  (forall a: Action, h: Hist<O> :: OneStep(E, V, a, h) <= V(h))
}

ghost predicate Attains<O(!new)>(E: Env<O>, sg: Hist<O> -> real, V: Hist<O> -> real)
{
  forall h: Hist<O> ::
    (sg(h) == 0.0 && OneStep(E, V, C, h) == V(h)) ||
    (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h))
}

lemma NoStrategyBeats<O(!new)>(E: Env<O>, V: Hist<O> -> real, sg: Hist<O> -> real, h: Hist<O>, T: nat)
  requires ValidEnv(E) && Supersolution(E, V) && ValidStrategy(sg)
  ensures Val(E, sg, h, T, E.lo) <= V(h)
  decreases T
{
  if T > 0 {
    forall a: Action ensures Branch(E, sg, h, a, T, E.lo) <= V(h) {
      var l := E.dist(a, h);
      assert IsDist(l);
      forall j | 0 <= j < |l|
        ensures Val(E, sg, h + [(a, l[j].1)], T - 1, E.lo) <= V(h + [(a, l[j].1)])
      {
        NoStrategyBeats(E, V, sg, h + [(a, l[j].1)], T - 1);
      }
      ContUpper(E, sg, h, a, T - 1, E.lo, l, V);
      DiscMono(E.delta, E.payoff(a, h), E.payoff(a, h),
               Cont(E, sg, h, a, T - 1, E.lo, l), EV(V, h, a, l));
      assert OneStep(E, V, a, h) <= V(h);
    }
    MixUpper(sg(h), Branch(E, sg, h, C, T, E.lo), Branch(E, sg, h, D, T, E.lo), V(h));
  }
}

lemma FollowerAttains<O(!new)>(E: Env<O>, V: Hist<O> -> real, sg: Hist<O> -> real, h: Hist<O>, T: nat)
  requires ValidEnv(E) && Supersolution(E, V) && Attains(E, sg, V)
  ensures Val(E, sg, h, T, E.hi) >= V(h)
  decreases T
{
  if T > 0 {
    var a := if sg(h) == 0.0 then C else D;
    assert OneStep(E, V, a, h) == V(h);
    var l := E.dist(a, h);
    assert IsDist(l);
    forall j | 0 <= j < |l|
      ensures Val(E, sg, h + [(a, l[j].1)], T - 1, E.hi) >= V(h + [(a, l[j].1)])
    {
      FollowerAttains(E, V, sg, h + [(a, l[j].1)], T - 1);
    }
    ContLower(E, sg, h, a, T - 1, E.hi, l, V);
    DiscMono(E.delta, E.payoff(a, h), E.payoff(a, h),
             EV(V, h, a, l), Cont(E, sg, h, a, T - 1, E.hi, l));
    assert Branch(E, sg, h, a, T, E.hi) >= V(h);
    MixZero(Branch(E, sg, h, C, T, E.hi), Branch(E, sg, h, D, T, E.hi));
    MixOne(Branch(E, sg, h, C, T, E.hi), Branch(E, sg, h, D, T, E.hi));
  }
}

lemma AttainsIsValid<O(!new)>(E: Env<O>, sg: Hist<O> -> real, V: Hist<O> -> real)
  requires Attains(E, sg, V)
  ensures ValidStrategy(sg)
{
  forall h: Hist<O> ensures 0.0 <= sg(h) <= 1.0 {
    assert (sg(h) == 0.0 && OneStep(E, V, C, h) == V(h))
        || (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h));
  }
}

lemma VerificationAt<O(!new)>(E: Env<O>, V: Hist<O> -> real, sg: Hist<O> -> real, h: Hist<O>)
  requires ValidEnv(E) && Supersolution(E, V) && Attains(E, sg, V)
  ensures BestReply(E, sg, h, V(h))
  ensures HasBestReplyValue(E, sg, h)
{
  AttainsIsValid(E, sg, V);
  forall T: nat ensures Val(E, sg, h, T, E.lo) <= V(h) <= Val(E, sg, h, T, E.hi) {
    NoStrategyBeats(E, V, sg, h, T);
    FollowerAttains(E, V, sg, h, T);
  }
  forall sg': Hist<O> -> real, T: nat | ValidStrategy(sg')
    ensures Val(E, sg', h, T, E.lo) <= V(h)
  {
    NoStrategyBeats(E, V, sg', h, T);
  }
}

lemma Verification<O(!new)>(E: Env<O>, V: Hist<O> -> real, sg: Hist<O> -> real)
  requires ValidEnv(E) && Supersolution(E, V) && Attains(E, sg, V)
  ensures forall h: Hist<O> :: BestReply(E, sg, h, V(h))
  ensures BestReplyEverywhere(E, sg)
{
  forall h: Hist<O> ensures BestReply(E, sg, h, V(h)) && HasBestReplyValue(E, sg, h) {
    VerificationAt(E, V, sg, h);
  }
}

// -----------------------------------------------------------------------------
//  Two exact computations used for necessity.
// -----------------------------------------------------------------------------

// (1) Along a set `On` of histories on which the strategy cooperates, the
// stage payoff is R and the next observation is surely oC (leading again into
// On), every truncated value is  R + delta^T (term - R).
ghost predicate CooperativePath<O(!new)>(E: Env<O>, sg: Hist<O> -> real, R: real,
                                         On: Hist<O> -> bool, oC: O)
{
  forall h: Hist<O> :: On(h) ==>
    sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, oC)] && On(h + [(C, oC)])
}

lemma PathValue<O(!new)>(E: Env<O>, sg: Hist<O> -> real, R: real, On: Hist<O> -> bool, oC: O,
                         h: Hist<O>, T: nat, term: real)
  requires CooperativePath(E, sg, R, On, oC) && On(h)
  ensures Val(E, sg, h, T, term) == R + Decay(E.delta, term - R, T)
  decreases T
{
  if T > 0 {
    var d := E.delta;
    PathValue(E, sg, R, On, oC, h + [(C, oC)], T - 1, term);
    Cont1(E, sg, h, C, T - 1, term, oC);
    var x := Decay(d, term - R, T - 1);
    assert Branch(E, sg, h, C, T, term) == Disc(d, R, R + x);
    DiscShift(d, R, R, x);
    DiscConst(d, R);
    MixZero(Branch(E, sg, h, C, T, term), Branch(E, sg, h, D, T, term));
  }
}

// (2) On a set `Bad` of histories closed under continuation, on which the
// strategy defects and defecting yields at least P per period, every lower
// truncation is at least  P - delta^T (P - lo).
ghost predicate DefectionFloor<O(!new)>(E: Env<O>, sg: Hist<O> -> real, P: real,
                                        Bad: Hist<O> -> bool)
{
  (forall h: Hist<O> :: Bad(h) ==> sg(h) == 1.0 && E.payoff(D, h) >= P) &&
  (forall h: Hist<O>, o: O :: Bad(h) ==> Bad(h + [(D, o)]))
}

lemma FloorValue<O(!new)>(E: Env<O>, sg: Hist<O> -> real, P: real, Bad: Hist<O> -> bool,
                          h: Hist<O>, T: nat)
  requires ValidEnv(E)
  requires DefectionFloor(E, sg, P, Bad) && Bad(h)
  ensures Val(E, sg, h, T, E.lo) >= P - Decay(E.delta, P - E.lo, T)
  decreases T
{
  if T > 0 {
    var d := E.delta;
    var l := E.dist(D, h);
    assert IsDist(l);
    var x := Decay(d, P - E.lo, T - 1);
    var b := P - x;
    forall j | 0 <= j < |l| ensures Val(E, sg, h + [(D, l[j].1)], T - 1, E.lo) >= b {
      FloorValue(E, sg, P, Bad, h + [(D, l[j].1)], T - 1);
    }
    ContLowerConst(E, sg, h, D, T - 1, E.lo, l, b);
    WtOne(b);
    var c := Cont(E, sg, h, D, T - 1, E.lo, l);
    assert c >= b;
    DiscMono(d, P, E.payoff(D, h), b, c);
    // Disc(d, P, P - x) = P - d x.
    DiscShift(d, P, P, -x);
    DiscConst(d, P);
    WtNeg(d, x);
    assert Disc(d, P, b) == P - Decay(d, P - E.lo, T);
    MixOne(Branch(E, sg, h, C, T, E.lo), Branch(E, sg, h, D, T, E.lo));
  }
}

// -----------------------------------------------------------------------------
//  The contradiction used in every necessity argument.  If the equilibrium
//  strategy has value at most R + delta^T K for every T, some deviation has a
//  lower truncation of at least Wdev - delta^T K for every T >= 1, and the
//  equilibrium strategy is a best reply, then Wdev <= R.
// -----------------------------------------------------------------------------

lemma NoGainFromDeviation<O(!new)>(E: Env<O>, sg: Hist<O> -> real, dev: Hist<O> -> real,
                                   h: Hist<O>, W: real, R: real, Wdev: real, K: real)
  requires 0.0 <= E.delta < 1.0 && K >= 0.0
  requires BestReply(E, sg, h, W) && ValidStrategy(dev)
  requires forall T: nat :: Val(E, sg, h, T, E.hi) <= R + Decay(E.delta, K, T)
  requires forall T: nat :: T >= 1 ==> Val(E, dev, h, T, E.lo) >= Wdev - Decay(E.delta, K, T)
  ensures Wdev <= R
{
  if Wdev > R {
    var T := DecayVanishes(E.delta, K, (Wdev - R) / 2.0);
    var x := Decay(E.delta, K, T);
    var vs := Val(E, sg, h, T, E.hi);
    var vd := Val(E, dev, h, T, E.lo);
    assert W <= vs;
    assert vs <= R + x;
    assert vd <= W;
    assert vd >= Wdev - x;
    assert false;
  }
}
