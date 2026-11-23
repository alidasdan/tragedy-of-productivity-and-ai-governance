// =============================================================================
//  PublicMonitoring.dfy -- Proposition 8(i) and 8(ii) of the paper.
//
//    8(i)   The trigger arrangement is a perfect public equilibrium
//           <==>  (1 - delta) G_i <= delta psi_i v_i  for every player i
//           (equivalently  tau_i <= psi_i delta / (1 - delta)).
//    8(ii)  If U_i(D, s_-i) >= P_i for every i and s_-i, a perfect public
//           equilibrium in which s^C is played in every period exists
//           <==>  the same inequality holds for every player.
//
//  Run:   dafny verify PublicMonitoring.dfy
//
//  MODEL (the repeated game "just described" before Proposition 8).
//    * Stage game: n players, payoff function U, as in Games.dfy.
//    * After each period a public signal is realized: alarm (true) or no
//      alarm (false).  Its distribution depends only on the action profile
//      of that period: pi(s) is the probability of an alarm after s, with
//      pi(s^C) = 0 (no false alarms) and pi(D_i, s^C_-i) = psi_i in (0, 1].
//    * A public strategy profile sp maps every public history (the sequence
//      of signals so far) to a mixed action profile.
//    * Given sp, player i faces the environment InducedPub: the expected
//      stage payoff and the alarm probability at each history are expectations
//      over the others' mixed actions (EU from Games.dfy).  Player i's own
//      strategy in sp is OwnPub.
//    * sp is a perfect public equilibrium (IsPPE) when, for every player and
//      after every history, the player's own strategy is a best reply in the
//      induced environment, against all strategies of that player: mixed or
//      pure, public or dependent on the player's own past actions.
//    * The trigger arrangement: s^C while no alarm has occurred, s^D after.
// =============================================================================

include "Repeated.dfy"

// -----------------------------------------------------------------------------
//  The public signal.
// -----------------------------------------------------------------------------

// Distribution of the signal when the alarm probability is q.  Outcomes of
// probability zero are not listed.
ghost function Dist2(q: real): seq<(real, bool)>
{
  if q <= 0.0 then [(1.0, false)]
  else if q >= 1.0 then [(1.0, true)]
  else [(1.0 - q, false), (q, true)]
}

lemma Dist2Valid(q: real)
  ensures IsDist(Dist2(q))
{
  var l := Dist2(q);
  if q <= 0.0 || q >= 1.0 {
    assert l[1..] == [];
    assert SumW(l) == l[0].0 + SumW(l[1..]);
  } else {
    assert l[1..] == [(q, true)];
    assert l[1..][1..] == [];
    assert SumW(l[1..]) == q + SumW(l[1..][1..]);
    assert SumW(l) == (1.0 - q) + SumW(l[1..]);
  }
}

lemma EVDist2(V: Hist<bool> -> real, h: Hist<bool>, a: Action, q: real)
  requires 0.0 <= q <= 1.0
  ensures EV(V, h, a, Dist2(q))
       == Wt(1.0 - q, V(h + [(a, false)])) + Wt(q, V(h + [(a, true)]))
{
  var vf, vt := V(h + [(a, false)]), V(h + [(a, true)]);
  WtOne(vf); WtOne(vt); WtZero(vf); WtZero(vt);
  if q == 0.0 {
    EV1(V, h, a, false);
  } else if q == 1.0 {
    EV1(V, h, a, true);
  } else {
    EV2(V, h, a, 1.0 - q, false, q, true);
  }
}

lemma ContDist2(E: Env<bool>, sg: Hist<bool> -> real, h: Hist<bool>, a: Action, T: nat,
                term: real, q: real)
  requires 0.0 <= q <= 1.0
  ensures Cont(E, sg, h, a, T, term, Dist2(q))
       == Wt(1.0 - q, Val(E, sg, h + [(a, false)], T, term))
          + Wt(q, Val(E, sg, h + [(a, true)], T, term))
{
  var vf, vt := Val(E, sg, h + [(a, false)], T, term), Val(E, sg, h + [(a, true)], T, term);
  WtOne(vf); WtOne(vt); WtZero(vf); WtZero(vt);
  if q == 0.0 {
    Cont1(E, sg, h, a, T, term, false);
  } else if q == 1.0 {
    Cont1(E, sg, h, a, T, term, true);
  } else {
    Cont2(E, sg, h, a, T, term, 1.0 - q, false, q, true);
  }
}

// The public history: the signals observed so far.
ghost function Pub(h: Hist<bool>): seq<bool>
  ensures |Pub(h)| == |h|
  ensures forall k :: 0 <= k < |h| ==> Pub(h)[k] == h[k].1
{
  seq(|h|, k requires 0 <= k < |h| => h[k].1)
}

ghost predicate NoAlarm(hp: seq<bool>) { forall k :: 0 <= k < |hp| ==> !hp[k] }

// No alarm has occurred so far.
ghost predicate Quiet(h: Hist<bool>) { NoAlarm(Pub(h)) }

lemma QuietExtend(h: Hist<bool>, a: Action, o: bool)
  ensures Quiet(h + [(a, o)]) <==> (Quiet(h) && !o)
{
  var h' := h + [(a, o)];
  assert Pub(h') == Pub(h) + [o];
  if Quiet(h') {
    assert !Pub(h')[|h|];
    forall k | 0 <= k < |h| ensures !Pub(h)[k] { assert Pub(h')[k] == Pub(h)[k]; }
  }
}

// -----------------------------------------------------------------------------
//  The repeated game and perfect public equilibrium.
// -----------------------------------------------------------------------------

type PubProfile = seq<bool> -> seq<real>

ghost predicate ValidPubProfile(n: nat, sp: PubProfile)
{
  forall hp: seq<bool> :: IsMixed(n, sp(hp))
}

ghost predicate Bounded(n: nat, U: Game, lo: real, hi: real)
{
  forall i: nat, s: Profile :: i < n && |s| == n ==> lo <= U(i, s) <= hi
}

// The signal: no false alarms; a lone departure by i is detected with
// probability psi[i] in (0, 1].
ghost predicate SignalOK(n: nat, pi: Profile -> real, psi: seq<real>)
{
  |psi| == n &&
  (forall s: Profile :: |s| == n ==> 0.0 <= pi(s) <= 1.0) &&
  pi(AllC(n)) == 0.0 &&
  (forall i: nat :: i < n ==> 0.0 < psi[i] <= 1.0 && pi(AllC(n)[i := D]) == psi[i])
}

ghost function SetP(p: seq<real>, i: nat, x: real): seq<real>
{
  if i < |p| then p[i := x] else p
}

ghost function EUt(n: nat, U: Game, i: nat, p: seq<real>): real
{
  if |p| == n then EU(n, U, i, p) else 0.0
}

ghost function SigGame(pi: Profile -> real): Game
{
  (i: nat, s: Profile) => pi(s)
}

// What player i faces when the others follow sp.
ghost function InducedPub(n: nat, U: Game, pi: Profile -> real, delta: real, lo: real, hi: real,
                          sp: PubProfile, i: nat): Env<bool>
{
  Env(delta, lo, hi,
      (a: Action, h: Hist<bool>) => EUt(n, U, i, SetP(sp(Pub(h)), i, Prob(a))),
      (a: Action, h: Hist<bool>) =>
        Dist2(EUt(n, SigGame(pi), i, SetP(sp(Pub(h)), i, Prob(a)))))
}

// Player i's own strategy in sp.
ghost function OwnPub(sp: PubProfile, i: nat): Hist<bool> -> real
{
  (h: Hist<bool>) => if i < |sp(Pub(h))| then sp(Pub(h))[i] else 0.0
}

ghost predicate IsPPE(n: nat, U: Game, pi: Profile -> real, delta: real, lo: real, hi: real,
                      sp: PubProfile)
{
  ValidPubProfile(n, sp) &&
  forall i: nat :: i < n ==>
    BestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i))
}

// Payoff bounds always exist (the game is finite), so the hypothesis
// Bounded(n, U, lo, hi) of the results below is never vacuous.
ghost function MaxFrom(n: nat, U: Game, i: nat, s: Profile): real
  requires |s| <= n
  decreases n - |s|
{
  if |s| == n then U(i, s)
  else
    var a := MaxFrom(n, U, i, s + [C]);
    var b := MaxFrom(n, U, i, s + [D]);
    if a >= b then a else b
}

ghost function MinFrom(n: nat, U: Game, i: nat, s: Profile): real
  requires |s| <= n
  decreases n - |s|
{
  if |s| == n then U(i, s)
  else
    var a := MinFrom(n, U, i, s + [C]);
    var b := MinFrom(n, U, i, s + [D]);
    if a <= b then a else b
}

lemma MaxMinFromBound(n: nat, U: Game, i: nat, s: Profile, t: Profile)
  requires |t| == n && |s| <= n && s == t[..|s|]
  ensures MinFrom(n, U, i, s) <= U(i, t) <= MaxFrom(n, U, i, s)
  decreases n - |s|
{
  if |s| == n {
    assert s == t;
  } else {
    var k := |s|;
    if t[k] == C {
      assert s + [C] == t[..k + 1];
      MaxMinFromBound(n, U, i, s + [C], t);
    } else {
      assert s + [D] == t[..k + 1];
      MaxMinFromBound(n, U, i, s + [D], t);
    }
  }
}

lemma BoundsExistUpTo(n: nat, U: Game, k: nat) returns (lo: real, hi: real)
  requires k <= n
  ensures lo <= hi
  ensures forall i: nat, s: Profile :: i < k && |s| == n ==> lo <= U(i, s) <= hi
{
  if k == 0 {
    lo, hi := 0.0, 0.0;
  } else {
    var lo', hi' := BoundsExistUpTo(n, U, k - 1);
    var a, b := MinFrom(n, U, k - 1, []), MaxFrom(n, U, k - 1, []);
    lo := if a <= lo' then a else lo';
    hi := if b >= hi' then b else hi';
    forall i: nat, s: Profile | i < k && |s| == n ensures lo <= U(i, s) <= hi {
      if i == k - 1 {
        assert [] == s[..0];
        MaxMinFromBound(n, U, i, [], s);
      }
    }
  }
}

lemma BoundsExist(n: nat, U: Game) returns (lo: real, hi: real)
  ensures lo <= hi && Bounded(n, U, lo, hi)
{
  lo, hi := BoundsExistUpTo(n, U, n);
}

// The standing assumptions of the repeated game.
ghost predicate RepeatedGameOK(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                               delta: real, lo: real, hi: real)
{
  n >= 2 && 0.0 <= delta < 1.0 && lo <= hi &&
  Bounded(n, U, lo, hi) && SignalOK(n, pi, psi)
}

lemma InducedPubValid(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                      delta: real, lo: real, hi: real, sp: PubProfile, i: nat)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires ValidPubProfile(n, sp) && i < n
  ensures ValidEnv(InducedPub(n, U, pi, delta, lo, hi, sp, i))
{
  var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
  forall a: Action, h: Hist<bool>
    ensures E.lo <= E.payoff(a, h) <= E.hi && IsDist(E.dist(a, h))
  {
    var p := SetP(sp(Pub(h)), i, Prob(a));
    assert IsMixed(n, sp(Pub(h)));
    assert IsMixed(n, p);
    EUfromBounded(n, U, i, p, [], lo, hi);
    Dist2Valid(EUt(n, SigGame(pi), i, p));
  }
}

// When the profile prescribed at h is the pure profile t, player i's stage
// payoff from a is U_i(a, t_-i) and the alarm probability is pi(a, t_-i).
lemma InducedAtPure(n: nat, U: Game, pi: Profile -> real, delta: real, lo: real, hi: real,
                    sp: PubProfile, i: nat, h: Hist<bool>, t: Profile, a: Action)
  requires i < n && |t| == n && sp(Pub(h)) == Pure(t)
  ensures InducedPub(n, U, pi, delta, lo, hi, sp, i).payoff(a, h) == U(i, t[i := a])
  ensures InducedPub(n, U, pi, delta, lo, hi, sp, i).dist(a, h) == Dist2(pi(t[i := a]))
  ensures OwnPub(sp, i)(h) == Prob(t[i])
{
  assert SetP(Pure(t), i, Prob(a)) == Pure(t[i := a]);
  EUPure(n, U, i, t[i := a]);
  EUPure(n, SigGame(pi), i, t[i := a]);
}

// -----------------------------------------------------------------------------
//  The inequality of Proposition 8, and its algebra.
// -----------------------------------------------------------------------------

// (1 - delta) G_i <= delta psi v_i, with G_i = g_i(s^C_-i) and v_i = R_i - P_i.
ghost predicate TriggerIneq(n: nat, U: Game, i: nat, delta: real, psi: real)
  requires i < n
{
  (1.0 - delta) * Gain(U, i, AllC(n)) <= delta * psi * (U(i, AllC(n)) - U(i, AllD(n)))
}

// Value of a one-period departure in the cooperative phase, minus R:
//   (1-delta)(R+G) + delta[(1-psi) R + psi P] - R  =  (1-delta) G - delta psi (R - P).
lemma DepartureAlgebra(delta: real, R: real, G: real, P: real, psi: real)
  ensures Disc(delta, R + G, Wt(1.0 - psi, R) + Wt(psi, P)) - R
       == (1.0 - delta) * G - delta * psi * (R - P)
{
  reveal Disc();
  reveal Wt();
  var c := (1.0 - psi) * R + psi * P;
  assert c == R - psi * (R - P);
  assert delta * c == delta * R - delta * (psi * (R - P));
  assert delta * (psi * (R - P)) == delta * psi * (R - P);
  assert (1.0 - delta) * (R + G) == (1.0 - delta) * R + (1.0 - delta) * G;
  assert (1.0 - delta) * R + delta * R == R;
}

lemma TriggerIneqIffNoGain(n: nat, U: Game, i: nat, delta: real, psi: real)
  requires i < n
  ensures TriggerIneq(n, U, i, delta, psi)
     <==> Disc(delta, U(i, AllC(n)) + Gain(U, i, AllC(n)),
               Wt(1.0 - psi, U(i, AllC(n))) + Wt(psi, U(i, AllD(n)))) <= U(i, AllC(n))
{
  DepartureAlgebra(delta, U(i, AllC(n)), Gain(U, i, AllC(n)), U(i, AllD(n)), psi);
}

lemma WtConvexLower(q: real, x0: real, x1: real, y0: real, y1: real, e: real)
  requires 0.0 <= q <= 1.0 && x0 >= y0 - e && x1 >= y1 - e
  ensures Wt(1.0 - q, x0) + Wt(q, x1) >= Wt(1.0 - q, y0) + Wt(q, y1) - e
{
  reveal Wt();
  MulMono(1.0 - q, y0 - e, x0);
  MulMono(q, y1 - e, x1);
  assert (1.0 - q) * (y0 - e) + q * (y1 - e) == (1.0 - q) * y0 + q * y1 - e;
}

lemma WtSame(q: real, x: real)
  ensures Wt(1.0 - q, x) + Wt(q, x) == x
{
  WtAdd(1.0 - q, q, x);
  WtOne(x);
}

// The equivalent form with the temptation ratio tau = G / v.
lemma TauForm(G: real, v: real, delta: real, psi: real)
  requires v > 0.0 && 0.0 <= delta < 1.0
  ensures (1.0 - delta) * G <= delta * psi * v  <==>  G / v <= psi * delta / (1.0 - delta)
{
  var tau := G / v;
  var b := psi * delta / (1.0 - delta);
  assert tau * v == G;
  assert b * (1.0 - delta) == psi * delta;
  var m := (1.0 - delta) * v;
  MulPos(1.0 - delta, v);
  // (1 - delta) G = tau m   and   delta psi v = b m.
  assert (1.0 - delta) * G == tau * m by { assert (1.0 - delta) * (tau * v) == tau * ((1.0 - delta) * v); }
  assert delta * psi * v == b * m by { assert (b * (1.0 - delta)) * v == b * ((1.0 - delta) * v); }
  if tau <= b { MulMono(m, tau, b); }
  if tau > b { MulPos(tau - b, m); assert (tau - b) * m == tau * m - b * m; }
}

// A larger cooperative surplus v makes the inequality easier to satisfy
// (Section 3.6: "it can also make cooperation easier to sustain").
lemma LargerSurplusEasier(G: real, v: real, v': real, delta: real, psi: real)
  requires 0.0 <= delta && psi >= 0.0 && v <= v'
  requires (1.0 - delta) * G <= delta * psi * v
  ensures (1.0 - delta) * G <= delta * psi * v'
{
  MulNonneg(delta, psi);
  MulMono(delta * psi, v, v');
}

// -----------------------------------------------------------------------------
//  The trigger arrangement.
// -----------------------------------------------------------------------------

ghost function TriggerProfile(n: nat): PubProfile
{
  (hp: seq<bool>) => if NoAlarm(hp) then Pure(AllC(n)) else Pure(AllD(n))
}

lemma TriggerProfileValid(n: nat)
  ensures ValidPubProfile(n, TriggerProfile(n))
{
}

// The function V of the verification theorem: R_i in the cooperative phase,
// P_i after an alarm.
ghost function TriggerValue(n: nat, U: Game, i: nat): Hist<bool> -> real
{
  (h: Hist<bool>) => if Quiet(h) then U(i, AllC(n)) else U(i, AllD(n))
}

// One-step values under the trigger arrangement.
lemma TriggerOneStep(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                     delta: real, lo: real, hi: real, i: nat, h: Hist<bool>)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi) && i < n
  requires Gain(U, i, AllD(n)) >= 0.0                    // s^D is a stage equilibrium for i
  ensures var E := InducedPub(n, U, pi, delta, lo, hi, TriggerProfile(n), i);
          var V := TriggerValue(n, U, i);
          var sg := OwnPub(TriggerProfile(n), i);
          var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
          (Quiet(h) ==>
             sg(h) == 0.0 && OneStep(E, V, C, h) == R &&
             OneStep(E, V, D, h) == Disc(delta, R + G, Wt(1.0 - psi[i], R) + Wt(psi[i], P))) &&
          (!Quiet(h) ==>
             sg(h) == 1.0 && OneStep(E, V, D, h) == P && OneStep(E, V, C, h) <= P)
{
  var sp := TriggerProfile(n);
  var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
  var V := TriggerValue(n, U, i);
  var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
  var c, d := AllC(n), AllD(n);
  forall a: Action, o: bool
    ensures Quiet(h + [(a, o)]) <==> (Quiet(h) && !o)
  {
    QuietExtend(h, a, o);
  }
  if Quiet(h) {
    assert sp(Pub(h)) == Pure(c);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, c, C);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, c, D);
    assert c[i := C] == c;
    // Cooperating: payoff R, no alarm, the cooperative phase continues.
    assert E.dist(C, h) == [(1.0, false)];
    EV1(V, h, C, false);
    DiscConst(delta, R);
    // Departing: payoff R + G, alarm with probability psi_i.
    assert E.payoff(D, h) == R + G;
    EVDist2(V, h, D, psi[i]);
  } else {
    assert sp(Pub(h)) == Pure(d);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, d, C);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, d, D);
    assert d[i := D] == d;
    // After an alarm every continuation is worth P, whatever the signal.
    var qd, qc := pi(d[i := D]), pi(d[i := C]);
    EVDist2(V, h, D, qd);
    EVDist2(V, h, C, qc);
    WtSame(qd, P);
    WtSame(qc, P);
    DiscConst(delta, P);
    assert E.payoff(C, h) <= P;
    DiscMono(delta, E.payoff(C, h), P, P, P);
  }
}

// Sufficiency for one player: if the inequality holds, following the trigger
// arrangement is a best reply after every history.
lemma TriggerSufficient(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                        delta: real, lo: real, hi: real, i: nat)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi) && i < n
  requires Gain(U, i, AllD(n)) >= 0.0
  requires U(i, AllC(n)) >= U(i, AllD(n))
  requires TriggerIneq(n, U, i, delta, psi[i])
  ensures BestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, TriggerProfile(n), i),
                              OwnPub(TriggerProfile(n), i))
{
  var sp := TriggerProfile(n);
  var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
  var V := TriggerValue(n, U, i);
  var sg := OwnPub(sp, i);
  var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
  TriggerProfileValid(n);
  InducedPubValid(n, U, pi, psi, delta, lo, hi, sp, i);
  TriggerIneqIffNoGain(n, U, i, delta, psi[i]);
  assert Disc(delta, R + G, Wt(1.0 - psi[i], R) + Wt(psi[i], P)) <= R;
  forall h: Hist<bool>
    ensures E.lo <= V(h) <= E.hi
    ensures OneStep(E, V, C, h) <= V(h) && OneStep(E, V, D, h) <= V(h)
    ensures (sg(h) == 0.0 && OneStep(E, V, C, h) == V(h))
         || (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h))
  {
    TriggerOneStep(n, U, pi, psi, delta, lo, hi, i, h);
  }
  forall a: Action, h: Hist<bool> ensures OneStep(E, V, a, h) <= V(h) {
    if a == C {
      assert OneStep(E, V, C, h) <= V(h);
    } else {
      assert OneStep(E, V, D, h) <= V(h);
    }
  }
  assert Supersolution(E, V);
  Verification(E, V, sg);
}

// -----------------------------------------------------------------------------
//  Necessity, for any public strategy profile in which s^C is prescribed as
//  long as no alarm has occurred.
// -----------------------------------------------------------------------------

ghost predicate CooperatesWhileQuiet(n: nat, sp: PubProfile)
{
  forall hp: seq<bool> :: NoAlarm(hp) ==> sp(hp) == Pure(AllC(n))
}

// The deviation of the proof: depart once, then follow the arrangement while
// no alarm has occurred and defect forever after an alarm.
ghost function DepartOnce(): Hist<bool> -> real
{
  (h: Hist<bool>) => if |h| == 0 then 1.0 else if Quiet(h) then 0.0 else 1.0
}

// Abstract form: an environment with a cooperative path, a profitable-looking
// departure at the start, and a floor P on what defection yields after an alarm.
lemma PublicNecessity(E: Env<bool>, sg: Hist<bool> -> real, R: real, G: real, P: real,
                      psi: real, W: real)
  requires ValidEnv(E) && E.lo <= P <= R && 0.0 <= psi <= 1.0
  requires forall h: Hist<bool> :: Quiet(h) ==>
             sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, false)]
  requires E.payoff(D, []) == R + G && E.dist(D, []) == Dist2(psi)
  requires forall h: Hist<bool> :: !Quiet(h) ==> E.payoff(D, h) >= P
  requires BestReply(E, sg, [], W)
  ensures Disc(E.delta, R + G, Wt(1.0 - psi, R) + Wt(psi, P)) <= R
{
  var d := E.delta;
  var K := E.hi - E.lo;
  var dev := DepartOnce();
  var e0: Hist<bool> := [];
  assert E.lo <= E.payoff(C, e0) <= E.hi;
  assert R <= E.hi;
  forall h: Hist<bool>, a: Action, o: bool
    ensures Quiet(h + [(a, o)]) <==> (Quiet(h) && !o)
  {
    QuietExtend(h, a, o);
  }
  // The equilibrium strategy is worth at most R + delta^T K.
  var On := (h: Hist<bool>) => Quiet(h);
  assert CooperativePath(E, sg, R, On, false);
  forall T: nat ensures Val(E, sg, e0, T, E.hi) <= R + Decay(d, K, T) {
    PathValue(E, sg, R, On, false, e0, T, E.hi);
    DecayMono(d, E.hi - R, K, T);
  }
  // The deviation is worth at least Wdev - delta^T K.
  var Wdev := Disc(d, R + G, Wt(1.0 - psi, R) + Wt(psi, P));
  var On1 := (h: Hist<bool>) => |h| >= 1 && Quiet(h);
  var Bad := (h: Hist<bool>) => !Quiet(h);
  assert CooperativePath(E, dev, R, On1, false);
  assert DefectionFloor(E, dev, P, Bad);
  forall T: nat | T >= 1 ensures Val(E, dev, e0, T, E.lo) >= Wdev - Decay(d, K, T) {
    var hq: Hist<bool> := e0 + [(D, false)];
    var ha: Hist<bool> := e0 + [(D, true)];
    var x0 := Val(E, dev, hq, T - 1, E.lo);
    var x1 := Val(E, dev, ha, T - 1, E.lo);
    var e := Decay(d, K, T - 1);
    // No alarm: the arrangement continues, worth R - delta^(T-1) (R - lo).
    assert On1(hq);
    PathValue(E, dev, R, On1, false, hq, T - 1, E.lo);
    DecayNeg(d, R - E.lo, T - 1);
    assert E.lo - R == -(R - E.lo);
    DecayMono(d, R - E.lo, K, T - 1);
    assert x0 >= R - e;
    // Alarm: defecting forever is worth at least P - delta^(T-1) (P - lo).
    assert Bad(ha);
    FloorValue(E, dev, P, Bad, ha, T - 1);
    DecayMono(d, P - E.lo, K, T - 1);
    assert x1 >= P - e;
    // Combine.
    ContDist2(E, dev, e0, D, T - 1, E.lo, psi);
    var cont := Cont(E, dev, e0, D, T - 1, E.lo, Dist2(psi));
    var base := Wt(1.0 - psi, R) + Wt(psi, P);
    WtConvexLower(psi, x0, x1, R, P, e);
    assert cont >= base - e;
    DiscMono(d, R + G, R + G, base - e, cont);
    DiscShift(d, R + G, base, -e);
    WtNeg(d, e);
    assert Disc(d, R + G, base - e) == Wdev - Decay(d, K, T);
    assert Branch(E, dev, e0, D, T, E.lo) == Disc(d, R + G, cont);
    MixOne(Branch(E, dev, e0, C, T, E.lo), Branch(E, dev, e0, D, T, E.lo));
  }
  NoGainFromDeviation(E, sg, dev, e0, W, R, Wdev, K);
}

// Necessity for one player of the n-player game.
lemma PublicNecessary(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                      delta: real, lo: real, hi: real, sp: PubProfile, i: nat)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi) && i < n
  requires U(i, AllC(n)) >= U(i, AllD(n))
  requires ValidPubProfile(n, sp) && CooperatesWhileQuiet(n, sp)
  requires forall h: Hist<bool> :: !Quiet(h) ==>
             InducedPub(n, U, pi, delta, lo, hi, sp, i).payoff(D, h) >= U(i, AllD(n))
  requires HasBestReplyValue(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i), [])
  ensures TriggerIneq(n, U, i, delta, psi[i])
{
  var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
  var sg := OwnPub(sp, i);
  var c := AllC(n);
  var R, P, G := U(i, c), U(i, AllD(n)), Gain(U, i, c);
  InducedPubValid(n, U, pi, psi, delta, lo, hi, sp, i);
  assert c[i := C] == c;
  forall h: Hist<bool> | Quiet(h)
    ensures sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, false)]
    ensures E.payoff(D, h) == R + G && E.dist(D, h) == Dist2(psi[i])
  {
    assert sp(Pub(h)) == Pure(c);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, c, C);
    InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, c, D);
  }
  var e0: Hist<bool> := [];
  assert Quiet(e0);
  var W: real :| BestReply(E, sg, e0, W);
  PublicNecessity(E, sg, R, G, P, psi[i], W);
  TriggerIneqIffNoGain(n, U, i, delta, psi[i]);
}

// -----------------------------------------------------------------------------
//  PROPOSITION 8(i).
// -----------------------------------------------------------------------------

lemma Prop8_i(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
              delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n)))            // s^D is a Nash equilibrium of the stage game
  requires C4(n, U)                               // v_i > 0 for every player
  ensures IsPPE(n, U, pi, delta, lo, hi, TriggerProfile(n))
     <==> forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i])
{
  var sp := TriggerProfile(n);
  TriggerProfileValid(n);
  Thm7a_AllDefect(n, U);
  if IsPPE(n, U, pi, delta, lo, hi, sp) {
    forall i: nat | i < n ensures TriggerIneq(n, U, i, delta, psi[i]) {
      var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
      assert BestReplyEverywhere(E, OwnPub(sp, i));
      var e0: Hist<bool> := [];
      assert HasBestReplyValue(E, OwnPub(sp, i), e0);
      // After an alarm the others defect, so defecting yields exactly P_i.
      forall h: Hist<bool> | !Quiet(h) ensures E.payoff(D, h) >= U(i, AllD(n)) {
        assert sp(Pub(h)) == Pure(AllD(n));
        InducedAtPure(n, U, pi, delta, lo, hi, sp, i, h, AllD(n), D);
        assert AllD(n)[i := D] == AllD(n);
      }
      PublicNecessary(n, U, pi, psi, delta, lo, hi, sp, i);
    }
  }
  if forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i]) {
    forall i: nat | i < n
      ensures BestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i))
    {
      TriggerSufficient(n, U, pi, psi, delta, lo, hi, i);
    }
  }
}

// The equivalent statement with tau_i = G_i / v_i:
//   tau_i <= psi_i delta / (1 - delta).
ghost predicate TauIneq(n: nat, U: Game, i: nat, delta: real, psi: real)
  requires i < n && delta != 1.0 && U(i, AllC(n)) != U(i, AllD(n))
{
  Gain(U, i, AllC(n)) / (U(i, AllC(n)) - U(i, AllD(n))) <= psi * delta / (1.0 - delta)
}

lemma TriggerIneqIsTauIneq(n: nat, U: Game, i: nat, delta: real, psi: real)
  requires i < n && 0.0 <= delta < 1.0 && U(i, AllC(n)) > U(i, AllD(n))
  ensures TriggerIneq(n, U, i, delta, psi) <==> TauIneq(n, U, i, delta, psi)
{
  TauForm(Gain(U, i, AllC(n)), U(i, AllC(n)) - U(i, AllD(n)), delta, psi);
}

lemma Prop8_i_TauForm(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                      delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  ensures IsPPE(n, U, pi, delta, lo, hi, TriggerProfile(n))
     <==> forall i: nat :: i < n ==> TauIneq(n, U, i, delta, psi[i])
{
  Prop8_i(n, U, pi, psi, delta, lo, hi);
  forall i: nat | i < n
    ensures TriggerIneq(n, U, i, delta, psi[i]) <==> TauIneq(n, U, i, delta, psi[i])
  {
    TriggerIneqIsTauIneq(n, U, i, delta, psi[i]);
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 8(ii).
// -----------------------------------------------------------------------------

// A defector is never held below P_i:  U_i(D, s_-i) >= P_i for every s_-i.
ghost predicate DefectorFloor(n: nat, U: Game)
{
  forall i: nat, s: Profile :: i < n && |s| == n && s[i] == D ==> U(i, s) >= U(i, AllD(n))
}

// Condition 2's negative externalities imply the floor.
lemma ExternalitiesGiveDefectorFloor(n: nat, U: Game)
  requires NegativeExternalities(n, U)
  ensures DefectorFloor(n, U)
{
  forall i: nat, s: Profile | i < n && |s| == n && s[i] == D
    ensures U(i, s) >= U(i, AllD(n))
  {
    NegativeExternalitiesGiveFloor(n, U, i, s);
  }
}

// Under the floor, defecting yields at least P_i in expectation after any
// history, whatever the others' (possibly mixed) public strategies.
lemma FloorInEveryEnvironment(n: nat, U: Game, pi: Profile -> real, delta: real, lo: real, hi: real,
                              sp: PubProfile, i: nat, h: Hist<bool>)
  requires DefectorFloor(n, U) && ValidPubProfile(n, sp) && i < n
  ensures InducedPub(n, U, pi, delta, lo, hi, sp, i).payoff(D, h) >= U(i, AllD(n))
{
  var p := SetP(sp(Pub(h)), i, 1.0);
  assert IsMixed(n, sp(Pub(h)));
  assert IsMixed(n, p);
  EUfromFloorD(n, U, i, p, [], U(i, AllD(n)));
}

lemma Prop8_ii(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
               delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires DefectorFloor(n, U)
  ensures (exists sp: PubProfile ::
             CooperatesWhileQuiet(n, sp) && IsPPE(n, U, pi, delta, lo, hi, sp))
     <==> forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i])
{
  if sp: PubProfile :| CooperatesWhileQuiet(n, sp) && IsPPE(n, U, pi, delta, lo, hi, sp) {
    forall i: nat | i < n ensures TriggerIneq(n, U, i, delta, psi[i]) {
      var E := InducedPub(n, U, pi, delta, lo, hi, sp, i);
      assert BestReplyEverywhere(E, OwnPub(sp, i));
      var e0: Hist<bool> := [];
      assert HasBestReplyValue(E, OwnPub(sp, i), e0);
      forall h: Hist<bool> | !Quiet(h) ensures E.payoff(D, h) >= U(i, AllD(n)) {
        FloorInEveryEnvironment(n, U, pi, delta, lo, hi, sp, i, h);
      }
      PublicNecessary(n, U, pi, psi, delta, lo, hi, sp, i);
    }
  }
  if forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i]) {
    // Conversely, the trigger arrangement is such an equilibrium.
    Prop8_i(n, U, pi, psi, delta, lo, hi);
    var sp := TriggerProfile(n);
    assert CooperatesWhileQuiet(n, sp);
    assert CooperatesWhileQuiet(n, sp) && IsPPE(n, U, pi, delta, lo, hi, sp);
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 8(i) AND 8(ii) WITH THE TEXTBOOK DEFINITION OF EQUILIBRIUM.
//
//  IsPPE above is stated with truncated values.  The statements below use the
//  textbook definition -- each player's strategy has a discounted value after
//  every history and no strategy of that player has a higher one -- and hold
//  under one explicit hypothesis: discounted values exist.  That hypothesis is
//  a standard fact of real analysis (completeness), not proved in Dafny.
// -----------------------------------------------------------------------------

ghost predicate IsPPETextbook(n: nat, U: Game, pi: Profile -> real, delta: real, lo: real, hi: real,
                              sp: PubProfile)
{
  ValidPubProfile(n, sp) &&
  forall i: nat :: i < n ==>
    UsualBestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i))
}

ghost predicate DiscountedValuesExist(n: nat, U: Game, pi: Profile -> real,
                                      delta: real, lo: real, hi: real)
{
  forall sp: PubProfile, i: nat :: ValidPubProfile(n, sp) && i < n ==>
    ValuesExist(InducedPub(n, U, pi, delta, lo, hi, sp, i))
}

lemma PPEDefinitionsAgree(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                          delta: real, lo: real, hi: real, sp: PubProfile)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires DiscountedValuesExist(n, U, pi, delta, lo, hi)
  ensures IsPPE(n, U, pi, delta, lo, hi, sp) <==> IsPPETextbook(n, U, pi, delta, lo, hi, sp)
{
  if ValidPubProfile(n, sp) {
    forall i: nat | i < n
      ensures BestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i))
         <==> UsualBestReplyEverywhere(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i))
    {
      InducedPubValid(n, U, pi, psi, delta, lo, hi, sp, i);
      assert ValuesExist(InducedPub(n, U, pi, delta, lo, hi, sp, i));
      DefinitionsAgree(InducedPub(n, U, pi, delta, lo, hi, sp, i), OwnPub(sp, i));
    }
  }
}

lemma Prop8_i_Textbook(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                       delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires DiscountedValuesExist(n, U, pi, delta, lo, hi)
  ensures IsPPETextbook(n, U, pi, delta, lo, hi, TriggerProfile(n))
     <==> forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i])
{
  Prop8_i(n, U, pi, psi, delta, lo, hi);
  PPEDefinitionsAgree(n, U, pi, psi, delta, lo, hi, TriggerProfile(n));
}

lemma Prop8_ii_Textbook(n: nat, U: Game, pi: Profile -> real, psi: seq<real>,
                        delta: real, lo: real, hi: real)
  requires RepeatedGameOK(n, U, pi, psi, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires DefectorFloor(n, U)
  requires DiscountedValuesExist(n, U, pi, delta, lo, hi)
  ensures (exists sp: PubProfile ::
             CooperatesWhileQuiet(n, sp) && IsPPETextbook(n, U, pi, delta, lo, hi, sp))
     <==> forall i: nat :: i < n ==> TriggerIneq(n, U, i, delta, psi[i])
{
  Prop8_ii(n, U, pi, psi, delta, lo, hi);
  forall sp: PubProfile
    ensures IsPPE(n, U, pi, delta, lo, hi, sp) <==> IsPPETextbook(n, U, pi, delta, lo, hi, sp)
  {
    PPEDefinitionsAgree(n, U, pi, psi, delta, lo, hi, sp);
  }
  if sp: PubProfile :| CooperatesWhileQuiet(n, sp) && IsPPETextbook(n, U, pi, delta, lo, hi, sp) {
    assert CooperatesWhileQuiet(n, sp) && IsPPE(n, U, pi, delta, lo, hi, sp);
  }
  if sp: PubProfile :| CooperatesWhileQuiet(n, sp) && IsPPE(n, U, pi, delta, lo, hi, sp) {
    assert CooperatesWhileQuiet(n, sp) && IsPPETextbook(n, U, pi, delta, lo, hi, sp);
  }
}
