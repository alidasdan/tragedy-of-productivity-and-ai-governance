// =============================================================================
//  PerfectMonitoring.dfy -- Proposition 8(iii) of the paper.
//
//    8(iii)  Suppose the action profile itself is publicly observed after
//            every period, and U_i(D, s_-i) >= P_i for every i and s_-i.
//            Then a subgame-perfect equilibrium in which s^C is played in
//            every period exists
//            <==>  (1 - delta) G_i <= delta v_i  for every player i.
//
//  Run:   dafny verify PerfectMonitoring.dfy
//
//  MODEL.
//    * A strategy profile sp maps every history of observed action profiles
//      to a mixed action profile (players randomize independently).
//    * Given sp, player i faces the environment InducedPM: the observation
//      after each period is the realized action profile, drawn from the
//      product distribution PD of the prescribed mixed profile with player
//      i's own action fixed.
//    * sp is a subgame-perfect equilibrium (IsSPE) when, for every player and
//      after every history, the player's own strategy is a best reply in the
//      induced environment, against all strategies of that player.
//    * The arrangement of the proof ("grim trigger"): s^C as long as s^C has
//      been played in every past period, s^D forever otherwise.
// =============================================================================

include "PublicMonitoring.dfy"

// -----------------------------------------------------------------------------
//  The distribution of the realized action profile.
// -----------------------------------------------------------------------------

ghost function Times(c: real, w: real): real { c * w }

// The list l with every weight multiplied by c.
ghost function Scale(c: real, l: seq<(real, Profile)>): seq<(real, Profile)>
  ensures |Scale(c, l)| == |l|
  ensures forall j :: 0 <= j < |l| ==> Scale(c, l)[j] == (Times(c, l[j].0), l[j].1)
{
  seq(|l|, j requires 0 <= j < |l| => (Times(c, l[j].0), l[j].1))
}

// Product distribution over the completions of the prefix s, when players
// |s|, ..., n-1 draw independently from p.  Zero-probability branches are
// not listed.
ghost function PD(n: nat, p: seq<real>, s: Profile): seq<(real, Profile)>
  requires |p| == n && |s| <= n
  decreases n - |s|
{
  if |s| == n then [(1.0, s)]
  else if p[|s|] <= 0.0 then PD(n, p, s + [C])
  else if p[|s|] >= 1.0 then PD(n, p, s + [D])
  else Scale(1.0 - p[|s|], PD(n, p, s + [C])) + Scale(p[|s|], PD(n, p, s + [D]))
}

lemma SumWScale(c: real, l: seq<(real, Profile)>)
  ensures SumW(Scale(c, l)) == c * SumW(l)
  decreases |l|
{
  if |l| > 0 {
    var sl, tl := Scale(c, l), l[1..];
    assert forall j :: 0 <= j < |tl| ==> tl[j] == l[j + 1];
    assert forall j :: 0 <= j < |tl| ==> sl[1..][j] == sl[j + 1];
    assert sl[1..] == Scale(c, tl);
    SumWScale(c, tl);
    assert SumW(sl) == Times(c, l[0].0) + SumW(sl[1..]);
    assert c * SumW(l) == c * l[0].0 + c * SumW(tl);
  }
}

lemma SumWConcat(l1: seq<(real, Profile)>, l2: seq<(real, Profile)>)
  ensures SumW(l1 + l2) == SumW(l1) + SumW(l2)
  decreases |l1|
{
  if |l1| == 0 {
    assert l1 + l2 == l2;
  } else {
    assert (l1 + l2)[1..] == l1[1..] + l2;
    SumWConcat(l1[1..], l2);
  }
}

lemma ScaleNonneg(c: real, l: seq<(real, Profile)>)
  requires c >= 0.0 && forall j :: 0 <= j < |l| ==> l[j].0 >= 0.0
  ensures forall j :: 0 <= j < |l| ==> Scale(c, l)[j].0 >= 0.0
{
  forall j | 0 <= j < |l| ensures Scale(c, l)[j].0 >= 0.0 {
    MulNonneg(c, l[j].0);
  }
}

lemma PDValid(n: nat, p: seq<real>, s: Profile)
  requires |p| == n && |s| <= n
  ensures IsDist(PD(n, p, s))
  decreases n - |s|
{
  if |s| == n {
    var l := [(1.0, s)];
    assert l[1..] == [];
    assert SumW(l) == l[0].0 + SumW(l[1..]);
  } else {
    var q := p[|s|];
    PDValid(n, p, s + [C]);
    PDValid(n, p, s + [D]);
    if 0.0 < q < 1.0 {
      var lc, ld := PD(n, p, s + [C]), PD(n, p, s + [D]);
      var sc, sd := Scale(1.0 - q, lc), Scale(q, ld);
      ScaleNonneg(1.0 - q, lc);
      ScaleNonneg(q, ld);
      SumWScale(1.0 - q, lc);
      SumWScale(q, ld);
      SumWConcat(sc, sd);
      assert forall j :: 0 <= j < |sc + sd| ==>
               (sc + sd)[j] == (if j < |sc| then sc[j] else sd[j - |sc|]);
    }
  }
}

// At a pure profile the distribution is a point mass.
lemma PDPure(n: nat, t: Profile, s: Profile)
  requires |t| == n && |s| <= n && s == t[..|s|]
  ensures PD(n, Pure(t), s) == [(1.0, t)]
  decreases n - |s|
{
  if |s| == n {
    assert s == t;
  } else {
    var k := |s|;
    if t[k] == C {
      assert s + [C] == t[..k + 1];
      PDPure(n, t, s + [C]);
    } else {
      assert s + [D] == t[..k + 1];
      PDPure(n, t, s + [D]);
    }
  }
}

// -----------------------------------------------------------------------------
//  The repeated game with observed actions, and subgame-perfect equilibrium.
// -----------------------------------------------------------------------------

type PMProfile = seq<Profile> -> seq<real>

ghost predicate ValidPMProfile(n: nat, sp: PMProfile)
{
  forall hp: seq<Profile> :: IsMixed(n, sp(hp))
}

// The observed action profiles so far.
ghost function Obs(h: Hist<Profile>): seq<Profile>
  ensures |Obs(h)| == |h|
  ensures forall k :: 0 <= k < |h| ==> Obs(h)[k] == h[k].1
{
  seq(|h|, k requires 0 <= k < |h| => h[k].1)
}

ghost function PDt(n: nat, p: seq<real>): seq<(real, Profile)>
{
  if |p| == n then PD(n, p, []) else [(1.0, [])]
}

ghost function InducedPM(n: nat, U: Game, delta: real, lo: real, hi: real,
                         sp: PMProfile, i: nat): Env<Profile>
{
  Env(delta, lo, hi,
      (a: Action, h: Hist<Profile>) => EUt(n, U, i, SetP(sp(Obs(h)), i, Prob(a))),
      (a: Action, h: Hist<Profile>) => PDt(n, SetP(sp(Obs(h)), i, Prob(a))))
}

ghost function OwnPM(sp: PMProfile, i: nat): Hist<Profile> -> real
{
  (h: Hist<Profile>) => if i < |sp(Obs(h))| then sp(Obs(h))[i] else 0.0
}

ghost predicate IsSPE(n: nat, U: Game, delta: real, lo: real, hi: real, sp: PMProfile)
{
  ValidPMProfile(n, sp) &&
  forall i: nat :: i < n ==>
    BestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
}

ghost predicate PerfectGameOK(n: nat, U: Game, delta: real, lo: real, hi: real)
{
  n >= 2 && 0.0 <= delta < 1.0 && lo <= hi && Bounded(n, U, lo, hi)
}

lemma InducedPMValid(n: nat, U: Game, delta: real, lo: real, hi: real, sp: PMProfile, i: nat)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires ValidPMProfile(n, sp) && i < n
  ensures ValidEnv(InducedPM(n, U, delta, lo, hi, sp, i))
{
  var E := InducedPM(n, U, delta, lo, hi, sp, i);
  forall a: Action, h: Hist<Profile>
    ensures E.lo <= E.payoff(a, h) <= E.hi && IsDist(E.dist(a, h))
  {
    var p := SetP(sp(Obs(h)), i, Prob(a));
    assert IsMixed(n, sp(Obs(h)));
    assert IsMixed(n, p);
    EUfromBounded(n, U, i, p, [], lo, hi);
    PDValid(n, p, []);
  }
}

// When the profile prescribed at h is the pure profile t, player i's stage
// payoff from a is U_i(a, t_-i) and the profile (a, t_-i) is observed.
lemma InducedPMAtPure(n: nat, U: Game, delta: real, lo: real, hi: real,
                      sp: PMProfile, i: nat, h: Hist<Profile>, t: Profile, a: Action)
  requires i < n && |t| == n && sp(Obs(h)) == Pure(t)
  ensures InducedPM(n, U, delta, lo, hi, sp, i).payoff(a, h) == U(i, t[i := a])
  ensures InducedPM(n, U, delta, lo, hi, sp, i).dist(a, h) == [(1.0, t[i := a])]
  ensures OwnPM(sp, i)(h) == Prob(t[i])
{
  var ta := t[i := a];
  assert SetP(Pure(t), i, Prob(a)) == Pure(ta);
  EUPure(n, U, i, ta);
  assert [] == ta[..0];
  PDPure(n, ta, []);
}

// s^C has been played in every past period.
ghost predicate AllCoop(n: nat, hp: seq<Profile>)
{
  forall k :: 0 <= k < |hp| ==> hp[k] == AllC(n)
}

ghost predicate OnPath(n: nat, h: Hist<Profile>) { AllCoop(n, Obs(h)) }

lemma OnPathExtend(n: nat, h: Hist<Profile>, a: Action, o: Profile)
  ensures OnPath(n, h + [(a, o)]) <==> (OnPath(n, h) && o == AllC(n))
{
  var h' := h + [(a, o)];
  assert Obs(h') == Obs(h) + [o];
  if OnPath(n, h') {
    assert Obs(h')[|h|] == AllC(n);
    forall k | 0 <= k < |h| ensures Obs(h)[k] == AllC(n) { assert Obs(h')[k] == Obs(h)[k]; }
  }
}

// -----------------------------------------------------------------------------
//  The inequality of part (iii) and its algebra.
// -----------------------------------------------------------------------------

// (1 - delta) G_i <= delta v_i.
ghost predicate PerfectIneq(n: nat, U: Game, i: nat, delta: real)
  requires i < n
{
  (1.0 - delta) * Gain(U, i, AllC(n)) <= delta * (U(i, AllC(n)) - U(i, AllD(n)))
}

// (1-delta)(R+G) + delta P - R = (1-delta) G - delta (R - P).
lemma DepartureAlgebraPerfect(delta: real, R: real, G: real, P: real)
  ensures Disc(delta, R + G, P) - R == (1.0 - delta) * G - delta * (R - P)
{
  DepartureAlgebra(delta, R, G, P, 1.0);
  WtZero(R);
  WtOne(P);
  assert delta * 1.0 * (R - P) == delta * (R - P);
}

lemma PerfectIneqIffNoGain(n: nat, U: Game, i: nat, delta: real)
  requires i < n
  ensures PerfectIneq(n, U, i, delta)
     <==> Disc(delta, U(i, AllC(n)) + Gain(U, i, AllC(n)), U(i, AllD(n))) <= U(i, AllC(n))
{
  DepartureAlgebraPerfect(delta, U(i, AllC(n)), Gain(U, i, AllC(n)), U(i, AllD(n)));
}

// -----------------------------------------------------------------------------
//  Sufficiency: the grim-trigger arrangement.
// -----------------------------------------------------------------------------

ghost function GrimProfile(n: nat): PMProfile
{
  (hp: seq<Profile>) => if AllCoop(n, hp) then Pure(AllC(n)) else Pure(AllD(n))
}

lemma GrimProfileValid(n: nat)
  ensures ValidPMProfile(n, GrimProfile(n))
{
}

ghost function GrimValue(n: nat, U: Game, i: nat): Hist<Profile> -> real
{
  (h: Hist<Profile>) => if OnPath(n, h) then U(i, AllC(n)) else U(i, AllD(n))
}

lemma GrimOneStep(n: nat, U: Game, delta: real, lo: real, hi: real, i: nat, h: Hist<Profile>)
  requires PerfectGameOK(n, U, delta, lo, hi) && i < n
  requires Gain(U, i, AllD(n)) >= 0.0
  ensures var E := InducedPM(n, U, delta, lo, hi, GrimProfile(n), i);
          var V := GrimValue(n, U, i);
          var sg := OwnPM(GrimProfile(n), i);
          var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
          (OnPath(n, h) ==>
             sg(h) == 0.0 && OneStep(E, V, C, h) == R &&
             OneStep(E, V, D, h) == Disc(delta, R + G, P)) &&
          (!OnPath(n, h) ==>
             sg(h) == 1.0 && OneStep(E, V, D, h) == P && OneStep(E, V, C, h) <= P)
{
  var sp := GrimProfile(n);
  var E := InducedPM(n, U, delta, lo, hi, sp, i);
  var V := GrimValue(n, U, i);
  var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
  var c, d := AllC(n), AllD(n);
  forall a: Action, o: Profile
    ensures OnPath(n, h + [(a, o)]) <==> (OnPath(n, h) && o == AllC(n))
  {
    OnPathExtend(n, h, a, o);
  }
  if OnPath(n, h) {
    assert sp(Obs(h)) == Pure(c);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, C);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, D);
    assert c[i := C] == c;
    // Cooperating: s^C is observed and the cooperative phase continues.
    EV1(V, h, C, c);
    DiscConst(delta, R);
    // Departing: the departure is observed for sure.
    assert c[i := D][i] == D && c[i] == C;
    assert c[i := D] != c;
    EV1(V, h, D, c[i := D]);
    assert E.payoff(D, h) == R + G;
  } else {
    assert sp(Obs(h)) == Pure(d);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, d, C);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, d, D);
    assert d[i := D] == d;
    EV1(V, h, C, d[i := C]);
    EV1(V, h, D, d[i := D]);
    DiscConst(delta, P);
    assert E.payoff(C, h) <= P;
    DiscMono(delta, E.payoff(C, h), P, P, P);
  }
}

lemma GrimSufficient(n: nat, U: Game, delta: real, lo: real, hi: real, i: nat)
  requires PerfectGameOK(n, U, delta, lo, hi) && i < n
  requires Gain(U, i, AllD(n)) >= 0.0
  requires U(i, AllC(n)) >= U(i, AllD(n))
  requires PerfectIneq(n, U, i, delta)
  ensures BestReplyEverywhere(InducedPM(n, U, delta, lo, hi, GrimProfile(n), i),
                              OwnPM(GrimProfile(n), i))
{
  var sp := GrimProfile(n);
  var E := InducedPM(n, U, delta, lo, hi, sp, i);
  var V := GrimValue(n, U, i);
  var sg := OwnPM(sp, i);
  var R, P, G := U(i, AllC(n)), U(i, AllD(n)), Gain(U, i, AllC(n));
  GrimProfileValid(n);
  InducedPMValid(n, U, delta, lo, hi, sp, i);
  PerfectIneqIffNoGain(n, U, i, delta);
  assert Disc(delta, R + G, P) <= R;
  forall h: Hist<Profile>
    ensures E.lo <= V(h) <= E.hi
    ensures OneStep(E, V, C, h) <= V(h) && OneStep(E, V, D, h) <= V(h)
    ensures (sg(h) == 0.0 && OneStep(E, V, C, h) == V(h))
         || (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h))
  {
    GrimOneStep(n, U, delta, lo, hi, i, h);
  }
  forall a: Action, h: Hist<Profile> ensures OneStep(E, V, a, h) <= V(h) {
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
//  Necessity, for any strategy profile in which s^C is prescribed as long as
//  s^C has been played.
// -----------------------------------------------------------------------------

ghost predicate CooperatesOnPath(n: nat, sp: PMProfile)
{
  forall hp: seq<Profile> :: AllCoop(n, hp) ==> sp(hp) == Pure(AllC(n))
}

// The deviation of the proof: defect in every period.
ghost function AlwaysDefect(): Hist<Profile> -> real
{
  (h: Hist<Profile>) => 1.0
}

// `Bad` is a set of histories, closed under continuation, that contains every
// history reached by defecting at the start, and on which defecting yields at
// least P per period.
lemma PerfectNecessity(n: nat, E: Env<Profile>, sg: Hist<Profile> -> real,
                       R: real, G: real, P: real, W: real, Bad: Hist<Profile> -> bool)
  requires ValidEnv(E) && E.lo <= P <= R
  requires forall h: Hist<Profile> :: OnPath(n, h) ==>
             sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, AllC(n))]
  requires E.payoff(D, []) == R + G
  requires forall h: Hist<Profile> :: Bad(h) ==> E.payoff(D, h) >= P
  requires forall h: Hist<Profile>, o: Profile :: Bad(h) ==> Bad(h + [(D, o)])
  requires forall j :: 0 <= j < |E.dist(D, [])| ==> Bad([(D, E.dist(D, [])[j].1)])
  requires BestReply(E, sg, [], W)
  ensures Disc(E.delta, R + G, P) <= R
{
  var d := E.delta;
  var K := E.hi - E.lo;
  var dev := AlwaysDefect();
  var e0: Hist<Profile> := [];
  assert E.lo <= E.payoff(C, e0) <= E.hi;
  assert R <= E.hi;
  forall h: Hist<Profile>, a: Action, o: Profile
    ensures OnPath(n, h + [(a, o)]) <==> (OnPath(n, h) && o == AllC(n))
  {
    OnPathExtend(n, h, a, o);
  }
  // The equilibrium strategy is worth at most R + delta^T K.
  var On := (h: Hist<Profile>) => OnPath(n, h);
  assert CooperativePath(E, sg, R, On, AllC(n));
  forall T: nat ensures Val(E, sg, e0, T, E.hi) <= R + Decay(d, K, T) {
    PathValue(E, sg, R, On, AllC(n), e0, T, E.hi);
    DecayMono(d, E.hi - R, K, T);
  }
  // Defecting forever is worth at least (1-delta)(R+G) + delta P - delta^T K.
  var Wdev := Disc(d, R + G, P);
  assert DefectionFloor(E, dev, P, Bad);
  forall T: nat | T >= 1 ensures Val(E, dev, e0, T, E.lo) >= Wdev - Decay(d, K, T) {
    var l := E.dist(D, e0);
    assert IsDist(l);
    var e := Decay(d, K, T - 1);
    var b := P - e;
    forall j | 0 <= j < |l| ensures Val(E, dev, e0 + [(D, l[j].1)], T - 1, E.lo) >= b {
      assert e0 + [(D, l[j].1)] == [(D, l[j].1)];
      FloorValue(E, dev, P, Bad, e0 + [(D, l[j].1)], T - 1);
      DecayMono(d, P - E.lo, K, T - 1);
    }
    ContLowerConst(E, dev, e0, D, T - 1, E.lo, l, b);
    WtOne(b);
    var cont := Cont(E, dev, e0, D, T - 1, E.lo, l);
    assert cont >= b;
    DiscMono(d, R + G, R + G, b, cont);
    DiscShift(d, R + G, P, -e);
    WtNeg(d, e);
    assert Disc(d, R + G, b) == Wdev - Decay(d, K, T);
    assert Branch(E, dev, e0, D, T, E.lo) == Disc(d, R + G, cont);
    MixOne(Branch(E, dev, e0, C, T, E.lo), Branch(E, dev, e0, D, T, E.lo));
  }
  NoGainFromDeviation(E, sg, dev, e0, W, R, Wdev, K);
}

lemma PerfectNecessary(n: nat, U: Game, delta: real, lo: real, hi: real, sp: PMProfile, i: nat)
  requires PerfectGameOK(n, U, delta, lo, hi) && i < n
  requires U(i, AllC(n)) >= U(i, AllD(n))
  requires DefectorFloor(n, U)
  requires ValidPMProfile(n, sp) && CooperatesOnPath(n, sp)
  requires HasBestReplyValue(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i), [])
  ensures PerfectIneq(n, U, i, delta)
{
  var E := InducedPM(n, U, delta, lo, hi, sp, i);
  var sg := OwnPM(sp, i);
  var c := AllC(n);
  var R, P, G := U(i, c), U(i, AllD(n)), Gain(U, i, c);
  InducedPMValid(n, U, delta, lo, hi, sp, i);
  assert c[i := C] == c;
  forall h: Hist<Profile> | OnPath(n, h)
    ensures sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, c)]
    ensures E.payoff(D, h) == R + G
  {
    assert sp(Obs(h)) == Pure(c);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, C);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, D);
  }
  // Every continuation gives a defector at least P_i, whatever the others do.
  forall h: Hist<Profile> ensures E.payoff(D, h) >= P {
    var p := SetP(sp(Obs(h)), i, 1.0);
    assert IsMixed(n, sp(Obs(h)));
    assert IsMixed(n, p);
    EUfromFloorD(n, U, i, p, [], P);
  }
  var e0: Hist<Profile> := [];
  assert OnPath(n, e0);
  var W: real :| BestReply(E, sg, e0, W);
  var Bad := (h: Hist<Profile>) => true;
  PerfectNecessity(n, E, sg, R, G, P, W, Bad);
  PerfectIneqIffNoGain(n, U, i, delta);
}

// -----------------------------------------------------------------------------
//  PROPOSITION 8(iii).
// -----------------------------------------------------------------------------

lemma Prop8_iii(n: nat, U: Game, delta: real, lo: real, hi: real)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires DefectorFloor(n, U)
  ensures (exists sp: PMProfile :: CooperatesOnPath(n, sp) && IsSPE(n, U, delta, lo, hi, sp))
     <==> forall i: nat :: i < n ==> PerfectIneq(n, U, i, delta)
{
  Thm7a_AllDefect(n, U);
  if sp: PMProfile :| CooperatesOnPath(n, sp) && IsSPE(n, U, delta, lo, hi, sp) {
    forall i: nat | i < n ensures PerfectIneq(n, U, i, delta) {
      var E := InducedPM(n, U, delta, lo, hi, sp, i);
      assert BestReplyEverywhere(E, OwnPM(sp, i));
      var e0: Hist<Profile> := [];
      assert HasBestReplyValue(E, OwnPM(sp, i), e0);
      PerfectNecessary(n, U, delta, lo, hi, sp, i);
    }
  }
  if forall i: nat :: i < n ==> PerfectIneq(n, U, i, delta) {
    var sp := GrimProfile(n);
    GrimProfileValid(n);
    forall i: nat | i < n
      ensures BestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
    {
      GrimSufficient(n, U, delta, lo, hi, i);
    }
    assert CooperatesOnPath(n, sp);
    assert CooperatesOnPath(n, sp) && IsSPE(n, U, delta, lo, hi, sp);
  }
}

// Necessity for the grim-trigger arrangement itself, WITHOUT the floor
// assumption: after a departure the others defect, so a defector obtains
// exactly P_i from then on.
lemma GrimNecessary(n: nat, U: Game, delta: real, lo: real, hi: real, i: nat)
  requires PerfectGameOK(n, U, delta, lo, hi) && i < n
  requires U(i, AllC(n)) >= U(i, AllD(n))
  requires HasBestReplyValue(InducedPM(n, U, delta, lo, hi, GrimProfile(n), i),
                             OwnPM(GrimProfile(n), i), [])
  ensures PerfectIneq(n, U, i, delta)
{
  var sp := GrimProfile(n);
  var E := InducedPM(n, U, delta, lo, hi, sp, i);
  var sg := OwnPM(sp, i);
  var c, d := AllC(n), AllD(n);
  var R, P, G := U(i, c), U(i, d), Gain(U, i, c);
  GrimProfileValid(n);
  InducedPMValid(n, U, delta, lo, hi, sp, i);
  assert c[i := C] == c;
  assert d[i := D] == d;
  forall h: Hist<Profile>, a: Action, o: Profile
    ensures OnPath(n, h + [(a, o)]) <==> (OnPath(n, h) && o == AllC(n))
  {
    OnPathExtend(n, h, a, o);
  }
  forall h: Hist<Profile> | OnPath(n, h)
    ensures sg(h) == 0.0 && E.payoff(C, h) == R && E.dist(C, h) == [(1.0, c)]
    ensures E.payoff(D, h) == R + G && E.dist(D, h) == [(1.0, c[i := D])]
  {
    assert sp(Obs(h)) == Pure(c);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, C);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, c, D);
  }
  // Off the cooperative path the others defect: defecting yields exactly P_i.
  var Bad := (h: Hist<Profile>) => !OnPath(n, h);
  forall h: Hist<Profile> | Bad(h) ensures E.payoff(D, h) >= P {
    assert sp(Obs(h)) == Pure(d);
    InducedPMAtPure(n, U, delta, lo, hi, sp, i, h, d, D);
  }
  var e0: Hist<Profile> := [];
  assert OnPath(n, e0);
  // A departure at the start is observed: the next history is off the path.
  assert c[i := D][i] == D && c[i] == C;
  assert c[i := D] != c;
  var l := E.dist(D, e0);
  assert l == [(1.0, c[i := D])];
  forall j | 0 <= j < |l| ensures Bad([(D, l[j].1)]) {
    OnPathExtend(n, e0, D, l[j].1);
    assert e0 + [(D, l[j].1)] == [(D, l[j].1)];
  }
  var W: real :| BestReply(E, sg, e0, W);
  PerfectNecessity(n, E, sg, R, G, P, W, Bad);
  PerfectIneqIffNoGain(n, U, i, delta);
}

// With observed actions the grim-trigger arrangement itself is a subgame-
// perfect equilibrium exactly under the same inequality.  The floor assumption
// is not needed for this statement, since the arrangement holds a defector to
// exactly P_i.
lemma GrimIsSPEIff(n: nat, U: Game, delta: real, lo: real, hi: real)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  ensures IsSPE(n, U, delta, lo, hi, GrimProfile(n))
     <==> forall i: nat :: i < n ==> PerfectIneq(n, U, i, delta)
{
  var sp := GrimProfile(n);
  GrimProfileValid(n);
  Thm7a_AllDefect(n, U);
  if IsSPE(n, U, delta, lo, hi, sp) {
    forall i: nat | i < n ensures PerfectIneq(n, U, i, delta) {
      var E := InducedPM(n, U, delta, lo, hi, sp, i);
      assert BestReplyEverywhere(E, OwnPM(sp, i));
      var e0: Hist<Profile> := [];
      assert HasBestReplyValue(E, OwnPM(sp, i), e0);
      GrimNecessary(n, U, delta, lo, hi, i);
    }
  }
  if forall i: nat :: i < n ==> PerfectIneq(n, U, i, delta) {
    forall i: nat | i < n
      ensures BestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
    {
      GrimSufficient(n, U, delta, lo, hi, i);
    }
  }
}

// -----------------------------------------------------------------------------
//  PROPOSITION 8(iii) WITH THE TEXTBOOK DEFINITION OF EQUILIBRIUM, under the
//  explicit hypothesis that discounted values exist (see PublicMonitoring.dfy).
// -----------------------------------------------------------------------------

ghost predicate IsSPETextbook(n: nat, U: Game, delta: real, lo: real, hi: real, sp: PMProfile)
{
  ValidPMProfile(n, sp) &&
  forall i: nat :: i < n ==>
    UsualBestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
}

ghost predicate DiscountedValuesExistPM(n: nat, U: Game, delta: real, lo: real, hi: real)
{
  forall sp: PMProfile, i: nat :: ValidPMProfile(n, sp) && i < n ==>
    ValuesExist(InducedPM(n, U, delta, lo, hi, sp, i))
}

lemma SPEDefinitionsAgree(n: nat, U: Game, delta: real, lo: real, hi: real, sp: PMProfile)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires DiscountedValuesExistPM(n, U, delta, lo, hi)
  ensures IsSPE(n, U, delta, lo, hi, sp) <==> IsSPETextbook(n, U, delta, lo, hi, sp)
{
  if ValidPMProfile(n, sp) {
    forall i: nat | i < n
      ensures BestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
         <==> UsualBestReplyEverywhere(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i))
    {
      InducedPMValid(n, U, delta, lo, hi, sp, i);
      assert ValuesExist(InducedPM(n, U, delta, lo, hi, sp, i));
      DefinitionsAgree(InducedPM(n, U, delta, lo, hi, sp, i), OwnPM(sp, i));
    }
  }
}

lemma Prop8_iii_Textbook(n: nat, U: Game, delta: real, lo: real, hi: real)
  requires PerfectGameOK(n, U, delta, lo, hi)
  requires IsNash(n, U, Pure(AllD(n))) && C4(n, U)
  requires DefectorFloor(n, U)
  requires DiscountedValuesExistPM(n, U, delta, lo, hi)
  ensures (exists sp: PMProfile ::
             CooperatesOnPath(n, sp) && IsSPETextbook(n, U, delta, lo, hi, sp))
     <==> forall i: nat :: i < n ==> PerfectIneq(n, U, i, delta)
{
  Prop8_iii(n, U, delta, lo, hi);
  forall sp: PMProfile
    ensures IsSPE(n, U, delta, lo, hi, sp) <==> IsSPETextbook(n, U, delta, lo, hi, sp)
  {
    SPEDefinitionsAgree(n, U, delta, lo, hi, sp);
  }
  if sp: PMProfile :| CooperatesOnPath(n, sp) && IsSPETextbook(n, U, delta, lo, hi, sp) {
    assert CooperatesOnPath(n, sp) && IsSPE(n, U, delta, lo, hi, sp);
  }
  if sp: PMProfile :| CooperatesOnPath(n, sp) && IsSPE(n, U, delta, lo, hi, sp) {
    assert CooperatesOnPath(n, sp) && IsSPETextbook(n, U, delta, lo, hi, sp);
  }
}
