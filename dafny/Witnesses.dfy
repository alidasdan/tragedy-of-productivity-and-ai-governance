// =============================================================================
//  Witnesses.dfy -- the hypotheses of Proposition 8 are satisfiable, and both
//  outcomes occur.
//
//  A theorem of the form "under hypotheses H, A <==> B" says nothing if H can
//  never hold.  This file exhibits one concrete repeated game that satisfies
//  every hypothesis of Proposition 8(i)-(iii), in which the trigger
//  arrangement is an equilibrium for a patient discount factor and is not one
//  for an impatient discount factor.
//
//  Stage game: the two-player prisoner's dilemma with T = 4, R = 3, P = 1,
//  S = 0.  Signal: no alarm after (C, C); an alarm with probability 1/2 after
//  any other profile.
//
//  Run:   dafny verify Witnesses.dfy
// =============================================================================

include "PerfectMonitoring.dfy"

ghost function PD2(i: nat, s: Profile): real
{
  if |s| != 2 then 0.0
  else if s[0] == C && s[1] == C then 3.0
  else if s[0] == C && s[1] == D then (if i == 0 then 0.0 else 4.0)
  else if s[0] == D && s[1] == C then (if i == 0 then 4.0 else 0.0)
  else 1.0
}

ghost function HalfAlarm(s: Profile): real
{
  if s == AllC(2) then 0.0 else 0.5
}

lemma PD2Facts()
  ensures forall i: nat :: i < 2 ==> PD2(i, AllC(2)) == 3.0 && PD2(i, AllD(2)) == 1.0
  ensures forall i: nat :: i < 2 ==> Gain(PD2, i, AllC(2)) == 1.0 && Gain(PD2, i, AllD(2)) == 1.0
  ensures Bounded(2, PD2, 0.0, 4.0)
  ensures C4(2, PD2) && IsNash(2, PD2, Pure(AllD(2)))
  ensures DefectorFloor(2, PD2)
  ensures SignalOK(2, HalfAlarm, [0.5, 0.5])
{
  var c, d := AllC(2), AllD(2);
  assert c == [C, C] && d == [D, D];
  assert c[0 := D] == [D, C] && c[1 := D] == [C, D] && c[0 := C] == c && c[1 := C] == c;
  assert d[0 := C] == [C, D] && d[1 := C] == [D, C] && d[0 := D] == d && d[1 := D] == d;
  assert c[0 := D] != c && c[1 := D] != c;
  Thm7a_AllDefect(2, PD2);
}

// Proposition 8(i) and 8(ii) are not vacuous: with delta = 0.9 the trigger
// arrangement is a perfect public equilibrium, with delta = 0.1 it is not.
lemma PublicWitness()
  ensures RepeatedGameOK(2, PD2, HalfAlarm, [0.5, 0.5], 0.9, 0.0, 4.0)
  ensures IsPPE(2, PD2, HalfAlarm, 0.9, 0.0, 4.0, TriggerProfile(2))
  ensures RepeatedGameOK(2, PD2, HalfAlarm, [0.5, 0.5], 0.1, 0.0, 4.0)
  ensures !IsPPE(2, PD2, HalfAlarm, 0.1, 0.0, 4.0, TriggerProfile(2))
  ensures !exists sp: PubProfile ::
            CooperatesWhileQuiet(2, sp) && IsPPE(2, PD2, HalfAlarm, 0.1, 0.0, 4.0, sp)
{
  PD2Facts();
  var psi := [0.5, 0.5];
  Prop8_i(2, PD2, HalfAlarm, psi, 0.9, 0.0, 4.0);
  Prop8_i(2, PD2, HalfAlarm, psi, 0.1, 0.0, 4.0);
  Prop8_ii(2, PD2, HalfAlarm, psi, 0.1, 0.0, 4.0);
  // delta = 0.9:  0.1 * 1 <= 0.9 * 0.5 * 2.
  forall i: nat | i < 2 ensures TriggerIneq(2, PD2, i, 0.9, psi[i]) { }
  // delta = 0.1:  0.9 * 1 >  0.1 * 0.5 * 2.
  assert !TriggerIneq(2, PD2, 0, 0.1, psi[0]);
}

// The detection probability cannot be dropped from Proposition 8(i): at
// delta = 0.4 the inequality without psi, (1 - delta) G_i <= delta v_i, holds
// for both players, yet the trigger arrangement is not an equilibrium.  (This
// is a proof that negative control NC06 is false, not merely unprovable.)
lemma DetectionProbabilityMatters()
  ensures RepeatedGameOK(2, PD2, HalfAlarm, [0.5, 0.5], 0.4, 0.0, 4.0)
  ensures forall i: nat :: i < 2 ==> TriggerIneq(2, PD2, i, 0.4, 1.0)
  ensures !IsPPE(2, PD2, HalfAlarm, 0.4, 0.0, 4.0, TriggerProfile(2))
{
  PD2Facts();
  var psi := [0.5, 0.5];
  Prop8_i(2, PD2, HalfAlarm, psi, 0.4, 0.0, 4.0);
  // 0.6 * 1 <= 0.4 * 1 * 2, but 0.6 * 1 > 0.4 * 0.5 * 2.
  forall i: nat | i < 2 ensures TriggerIneq(2, PD2, i, 0.4, 1.0) { }
  assert !TriggerIneq(2, PD2, 0, 0.4, psi[0]);
}

// Proposition 8(iii) is not vacuous: with observed actions permanent
// cooperation is a subgame-perfect outcome for delta = 0.5 and not for 0.2.
lemma PerfectWitness()
  ensures PerfectGameOK(2, PD2, 0.5, 0.0, 4.0)
  ensures exists sp: PMProfile :: CooperatesOnPath(2, sp) && IsSPE(2, PD2, 0.5, 0.0, 4.0, sp)
  ensures !exists sp: PMProfile :: CooperatesOnPath(2, sp) && IsSPE(2, PD2, 0.2, 0.0, 4.0, sp)
{
  PD2Facts();
  Prop8_iii(2, PD2, 0.5, 0.0, 4.0);
  Prop8_iii(2, PD2, 0.2, 0.0, 4.0);
  // delta = 0.5:  0.5 * 1 <= 0.5 * 2.
  forall i: nat | i < 2 ensures PerfectIneq(2, PD2, i, 0.5) { }
  // delta = 0.2:  0.8 * 1 >  0.2 * 2.
  assert !PerfectIneq(2, PD2, 0, 0.2);
}

// Condition 4 does not make s^C an equilibrium, and a non-negative gain from
// defecting is the opposite of what Theorem 7(a) requires: in the prisoner's
// dilemma every player gains 1 by defecting from s^C, and s^C is not an
// equilibrium.  (Refutes control NC05.)
lemma PositiveGainBreaksCooperation()
  ensures forall i: nat :: i < 2 ==> Gain(PD2, i, AllC(2)) >= 0.0
  ensures !IsNash(2, PD2, Pure(AllC(2)))
{
  PD2Facts();
  Thm7a_AllCooperate(2, PD2);
  assert !(Gain(PD2, 0, AllC(2)) <= 0.0);
}

// Observed actions sustain cooperation where a half-reliable signal does
// not: at delta = 0.4 the grim-trigger arrangement is a subgame-perfect
// equilibrium, while (1 - delta) G_i <= delta (1/2) v_i fails.  (Refutes
// control NC08; the example is Codex's.)
lemma ObservedActionsDoBetter()
  ensures PerfectGameOK(2, PD2, 0.4, 0.0, 4.0)
  ensures IsSPE(2, PD2, 0.4, 0.0, 4.0, GrimProfile(2))
  ensures !TriggerIneq(2, PD2, 0, 0.4, 0.5)
{
  PD2Facts();
  GrimIsSPEIff(2, PD2, 0.4, 0.0, 4.0);
  // 0.6 * 1 <= 0.4 * 2, but 0.6 * 1 > 0.4 * 0.5 * 2.
  forall i: nat | i < 2 ensures PerfectIneq(2, PD2, i, 0.4) { }
}
