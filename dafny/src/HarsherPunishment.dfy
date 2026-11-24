// =============================================================================
//  HarsherPunishment.dfy -- the sentence after Proposition 8 of the paper:
//
//    "Without that assumption, punishments harsher than a return to s^D may
//     sustain cooperation where the trigger arrangement does not."
//
//  ("That assumption" is the floor U_i(D, s_-i) >= P_i of Proposition 8(ii).)
//
//  This is an existence claim, proved here by an exact example.  The example
//  is due to Codex.
//
//  Stage game: three identical players.  Payoffs by the number of defectors:
//
//      no defector     every player 3
//      one defector    the defector 4, each cooperator 0
//      two defectors   each defector 0, the cooperator 1
//      three           every player 1
//
//  So R = 3, P = 1, G = 1, v = 2; s^D is a Nash equilibrium (weakly), and the
//  floor fails: a defector at a profile with two defectors gets 0 < P.
//
//  Repeated game: delta = 7/10; an alarm with probability 1/5 after every
//  profile other than s^C, none after s^C.
//
//    * The trigger arrangement is NOT a perfect public equilibrium:
//        (1 - delta) G = 3/10  >  delta psi v = 7/25.
//    * Another arrangement IS one, with s^C played in every period on its
//      path: cooperate until the first alarm; afterwards cycle forever through
//      (C,D,D), (D,C,D), (D,D,C), ignoring later signals.  Each of the three
//      profiles is a stage-game equilibrium, and the punishment is worth at
//      most 100/219 < P = 1 to a player.
//
//  Run:   dafny verify HarsherPunishment.dfy
// =============================================================================

include "PublicMonitoring.dfy"

// -----------------------------------------------------------------------------
//  The stage game and the signal.
// -----------------------------------------------------------------------------

ghost function CoopCount(a: Action): nat { if a == C then 1 else 0 }

ghost function H3(i: nat, s: Profile): real
{
  if |s| != 3 || i >= 3 then 0.0
  else
    // k = number of the other two players who cooperate
    var k := CoopCount(s[(i + 1) % 3]) + CoopCount(s[(i + 2) % 3]);
    if s[i] == C then (if k == 2 then 3.0 else if k == 1 then 0.0 else 1.0)
    else (if k == 2 then 4.0 else if k == 1 then 0.0 else 1.0)
}

ghost function Alarm3(s: Profile): real
{
  if s == AllC(3) then 0.0 else 0.2
}

ghost function Psi3(): seq<real> { [0.2, 0.2, 0.2] }

lemma H3Facts()
  ensures forall i: nat :: i < 3 ==> H3(i, AllC(3)) == 3.0 && H3(i, AllD(3)) == 1.0
  ensures forall i: nat :: i < 3 ==> Gain(H3, i, AllC(3)) == 1.0 && Gain(H3, i, AllD(3)) == 0.0
  ensures RepeatedGameOK(3, H3, Alarm3, Psi3(), 0.7, 0.0, 4.0)
  ensures C4(3, H3) && IsNash(3, H3, Pure(AllD(3)))
{
  var c, d := AllC(3), AllD(3);
  assert c == [C, C, C] && d == [D, D, D];
  forall i: nat | i < 3
    ensures H3(i, c) == 3.0 && H3(i, d) == 1.0
    ensures Gain(H3, i, c) == 1.0 && Gain(H3, i, d) == 0.0
    ensures c[i := D] != c && Alarm3(c[i := D]) == Psi3()[i] && 0.0 < Psi3()[i] <= 1.0
  {
    assert Psi3()[i] == 0.2;
    assert c[i := C] == c && d[i := D] == d;
    assert c[i := D][i] == D && c[i] == C;
    assert H3(i, c[i := D]) == 4.0;
    assert H3(i, d[i := C]) == 1.0;
  }
  Thm7a_AllDefect(3, H3);
  forall i: nat, t: Profile | i < 3 && |t| == 3 ensures 0.0 <= H3(i, t) <= 4.0 { }
  assert Bounded(3, H3, 0.0, 4.0);
  assert SignalOK(3, Alarm3, Psi3());
}

// The floor of Proposition 8(ii) fails in this game.
lemma H3FloorFails()
  ensures !DefectorFloor(3, H3)
{
  var s := [D, D, C];
  assert AllD(3) == [D, D, D];
  assert H3(0, s) == 0.0 && H3(0, AllD(3)) == 1.0;
  assert |s| == 3 && s[0] == D && !(H3(0, s) >= H3(0, AllD(3)));
}

// -----------------------------------------------------------------------------
//  The arrangement.
// -----------------------------------------------------------------------------

// The public state: -1 while no alarm has occurred; afterwards the number of
// periods elapsed since the first alarm.
ghost function St(hp: seq<bool>): int
  decreases |hp|
{
  if |hp| == 0 then -1
  else
    var p := St(hp[..|hp| - 1]);
    if p >= 0 then p + 1 else if hp[|hp| - 1] then 0 else -1
}

lemma StExtend(hp: seq<bool>, o: bool)
  ensures St(hp) >= -1
  ensures St(hp + [o]) == (if St(hp) >= 0 then St(hp) + 1 else if o then 0 else -1)
  decreases |hp|
{
  if |hp| > 0 { StExtend(hp[..|hp| - 1], hp[|hp| - 1]); }
  var hq := hp + [o];
  assert hq[..|hq| - 1] == hp;
}

lemma StQuiet(hp: seq<bool>)
  ensures NoAlarm(hp) <==> St(hp) == -1
  decreases |hp|
{
  if |hp| > 0 {
    var pre := hp[..|hp| - 1];
    StQuiet(pre);
    StExtend(pre, hp[|hp| - 1]);
    assert pre + [hp[|hp| - 1]] == hp;
    if NoAlarm(hp) {
      forall k | 0 <= k < |pre| ensures !pre[k] { assert pre[k] == hp[k]; }
    }
    if NoAlarm(pre) && !hp[|hp| - 1] {
      forall k | 0 <= k < |hp| ensures !hp[k] {
        if k < |pre| { assert hp[k] == pre[k]; }
      }
    }
  }
}

// The profile of the punishment cycle in which player (k mod 3) cooperates.
ghost function Cyc(k: int): Profile
  requires k >= 0
  ensures |Cyc(k)| == 3
  ensures forall j :: 0 <= j < 3 ==> Cyc(k)[j] == (if j == k % 3 then C else D)
{
  seq(3, j => if j == k % 3 then C else D)
}

ghost function PunishProfile(): PubProfile
{
  (hp: seq<bool>) => if St(hp) < 0 then Pure(AllC(3)) else Pure(Cyc(St(hp)))
}

// Values in the punishment cycle: 100/219 for the player who cooperates now,
// 70/219 for the one who cooperates next, 49/219 for the third.
ghost function CycVal(r: int): real
{
  if r == 0 then 100.0 / 219.0 else if r == 1 then 70.0 / 219.0 else 49.0 / 219.0
}

// Position of player i relative to the current cooperator.
ghost function Turn(i: nat, k: int): int
  requires k >= 0
{
  (i + 3 - k % 3) % 3
}

ghost function PunishValue(i: nat): Hist<bool> -> real
{
  (h: Hist<bool>) => if St(Pub(h)) < 0 then 3.0 else CycVal(Turn(i, St(Pub(h))))
}

// -----------------------------------------------------------------------------
//  Numbers.
// -----------------------------------------------------------------------------

// The cycle values solve their recursion:  V_0 = 0.3 * 1 + 0.7 V_2,
// V_1 = 0.7 V_0,  V_2 = 0.7 V_1.
lemma CycleNumbers()
  ensures Disc(0.7, 1.0, 49.0 / 219.0) == 100.0 / 219.0
  ensures Disc(0.7, 0.0, 100.0 / 219.0) == 70.0 / 219.0
  ensures Disc(0.7, 0.0, 70.0 / 219.0) == 49.0 / 219.0
  ensures 100.0 / 219.0 < 1.0
{
  reveal Disc();
}

// Departing in the cooperative phase is not profitable, whatever the player's
// place in the cycle that an alarm would start:
//   0.3 * 4 + 0.7 (0.8 * 3 + 0.2 x) <= 3   for x <= 100/219.
lemma QuietDeparture(x: real)
  requires x <= 100.0 / 219.0
  ensures Disc(0.7, 4.0, Wt(0.8, 3.0) + Wt(0.2, x)) <= 3.0
{
  reveal Disc();
  reveal Wt();
}

// Stage payoffs in the cycle: the current cooperator gets 1 whether it
// cooperates or defects; the other two get 0 whether they defect or cooperate.
// Every profile of the cycle is therefore a stage-game equilibrium.
lemma CyclePayoffs(i: nat, k: int, a: Action)
  requires i < 3 && k >= 0
  ensures H3(i, Cyc(k)[i := a]) == (if Turn(i, k) == 0 then 1.0 else 0.0)
  ensures Cyc(k)[i] == (if Turn(i, k) == 0 then C else D)
  ensures 0.0 <= Alarm3(Cyc(k)[i := a]) <= 1.0
{
  var t := Cyc(k)[i := a];
  var j1, j2 := (i + 1) % 3, (i + 2) % 3;
  assert t[j1] == Cyc(k)[j1] && t[j2] == Cyc(k)[j2];
  assert t[i] == a;
}

// One period later a player's turn moves one step closer: 0 -> 2 -> 1 -> 0.
lemma TurnNext(i: nat, k: int)
  requires i < 3 && k >= 0
  ensures 0 <= Turn(i, k) <= 2
  ensures Turn(i, k + 1) == (if Turn(i, k) == 0 then 2 else Turn(i, k) - 1)
{
  var c := k % 3;
  assert (k + 1) % 3 == (if c == 2 then 0 else c + 1);
}

// -----------------------------------------------------------------------------
//  The arrangement is a perfect public equilibrium.
// -----------------------------------------------------------------------------

lemma PunishOneStep(i: nat, h: Hist<bool>)
  requires i < 3
  ensures var E := InducedPub(3, H3, Alarm3, 0.7, 0.0, 4.0, PunishProfile(), i);
          var V := PunishValue(i);
          var sg := OwnPub(PunishProfile(), i);
          0.0 <= V(h) <= 4.0 &&
          OneStep(E, V, C, h) <= V(h) && OneStep(E, V, D, h) <= V(h) &&
          ((sg(h) == 0.0 && OneStep(E, V, C, h) == V(h)) ||
           (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h)))
{
  var sp := PunishProfile();
  var E := InducedPub(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i);
  var V := PunishValue(i);
  var k := St(Pub(h));
  H3Facts();
  CycleNumbers();
  // The state after one more period, for either action and either signal.
  forall a: Action, o: bool
    ensures St(Pub(h + [(a, o)])) == (if k >= 0 then k + 1 else if o then 0 else -1)
  {
    assert Pub(h + [(a, o)]) == Pub(h) + [o];
    StExtend(Pub(h), o);
  }
  StExtend(Pub(h), false);
  if k < 0 {
    // Cooperative phase.
    var c := AllC(3);
    assert sp(Pub(h)) == Pure(c);
    InducedAtPure(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i, h, c, C);
    InducedAtPure(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i, h, c, D);
    assert c[i := C] == c;
    assert c[i := D][i] == D && c[i] == C;
    assert c[i := D] != c;
    assert H3(i, c[i := D]) == 4.0;
    // Cooperating keeps the cooperative phase.
    assert E.dist(C, h) == [(1.0, false)];
    EV1(V, h, C, false);
    DiscConst(0.7, 3.0);
    // Departing: an alarm with probability 1/5 starts the cycle at state 0.
    EVDist2(V, h, D, 0.2);
    assert V(h + [(D, false)]) == 3.0;
    var x := V(h + [(D, true)]);
    assert x == CycVal(Turn(i, 0));
    QuietDeparture(x);
    assert OneStep(E, V, D, h) == Disc(0.7, 4.0, Wt(0.8, 3.0) + Wt(0.2, x));
  } else {
    // Punishment cycle: the next state is k + 1 whatever happens.
    var t := Cyc(k);
    assert sp(Pub(h)) == Pure(t);
    var r := Turn(i, k);
    var vnext := CycVal(Turn(i, k + 1));
    forall a: Action ensures OneStep(E, V, a, h) == Disc(0.7, (if r == 0 then 1.0 else 0.0), vnext) {
      InducedAtPure(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i, h, t, a);
      CyclePayoffs(i, k, a);
      var q := Alarm3(t[i := a]);
      EVDist2(V, h, a, q);
      assert V(h + [(a, false)]) == vnext && V(h + [(a, true)]) == vnext;
      WtSame(q, vnext);
    }
    CyclePayoffs(i, k, C);
    InducedAtPure(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i, h, t, C);
    TurnNext(i, k);
    assert OneStep(E, V, C, h) == V(h) && OneStep(E, V, D, h) == V(h);
  }
}

lemma PunishIsBestReply(i: nat)
  requires i < 3
  ensures BestReplyEverywhere(InducedPub(3, H3, Alarm3, 0.7, 0.0, 4.0, PunishProfile(), i),
                              OwnPub(PunishProfile(), i))
{
  var sp := PunishProfile();
  var E := InducedPub(3, H3, Alarm3, 0.7, 0.0, 4.0, sp, i);
  var V := PunishValue(i);
  var sg := OwnPub(sp, i);
  H3Facts();
  PunishProfileValid();
  InducedPubValid(3, H3, Alarm3, Psi3(), 0.7, 0.0, 4.0, sp, i);
  forall h: Hist<bool>
    ensures E.lo <= V(h) <= E.hi
    ensures OneStep(E, V, C, h) <= V(h) && OneStep(E, V, D, h) <= V(h)
    ensures (sg(h) == 0.0 && OneStep(E, V, C, h) == V(h))
         || (sg(h) == 1.0 && OneStep(E, V, D, h) == V(h))
  {
    PunishOneStep(i, h);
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

lemma PunishProfileValid()
  ensures ValidPubProfile(3, PunishProfile())
  ensures CooperatesWhileQuiet(3, PunishProfile())
{
  var sp := PunishProfile();
  forall hp: seq<bool> ensures IsMixed(3, sp(hp)) {
    StExtend(hp, false);
  }
  forall hp: seq<bool> | NoAlarm(hp) ensures sp(hp) == Pure(AllC(3)) {
    StQuiet(hp);
  }
}

// -----------------------------------------------------------------------------
//  THE STATEMENT.
// -----------------------------------------------------------------------------

lemma HarsherPunishmentSustainsCooperation()
  // the game satisfies the hypotheses of Proposition 8 ...
  ensures RepeatedGameOK(3, H3, Alarm3, Psi3(), 0.7, 0.0, 4.0)
  ensures IsNash(3, H3, Pure(AllD(3))) && C4(3, H3)
  // ... but not the floor of part (ii)
  ensures !DefectorFloor(3, H3)
  // the trigger arrangement is not a perfect public equilibrium
  ensures !IsPPE(3, H3, Alarm3, 0.7, 0.0, 4.0, TriggerProfile(3))
  // yet a perfect public equilibrium with s^C in every period exists
  ensures CooperatesWhileQuiet(3, PunishProfile())
  ensures IsPPE(3, H3, Alarm3, 0.7, 0.0, 4.0, PunishProfile())
  ensures exists sp: PubProfile ::
            CooperatesWhileQuiet(3, sp) && IsPPE(3, H3, Alarm3, 0.7, 0.0, 4.0, sp)
{
  H3Facts();
  H3FloorFails();
  // (1 - delta) G = 0.3 > delta psi v = 0.28.
  Prop8_i(3, H3, Alarm3, Psi3(), 0.7, 0.0, 4.0);
  assert !TriggerIneq(3, H3, 0, 0.7, Psi3()[0]);
  PunishProfileValid();
  forall i: nat | i < 3
    ensures BestReplyEverywhere(InducedPub(3, H3, Alarm3, 0.7, 0.0, 4.0, PunishProfile(), i),
                                OwnPub(PunishProfile(), i))
  {
    PunishIsBestReply(i);
  }
  var sp := PunishProfile();
  assert CooperatesWhileQuiet(3, sp) && IsPPE(3, H3, Alarm3, 0.7, 0.0, 4.0, sp);
}
