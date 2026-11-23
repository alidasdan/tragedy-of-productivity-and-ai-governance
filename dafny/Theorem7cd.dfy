// =============================================================================
//  Theorem7cd.dfy -- Theorem 7(c) and 7(d) of the paper, and the related
//  statements about identical players.
//
//    Theorem 7(c)   level 2 can hold without Condition 3 (a two-player game)
//    Theorem 7(d)   identical players (symmetric anonymous game):
//                   s^D the unique pure Nash equilibrium  ==>  Condition 3;
//                   level 2  <==>  Conditions 3 and 4
//    Section 3.7    symmetric two-player game: C3 and C4  <==>  T > R > P > S
//    Section 5      "With more than two actors, comparing only the two
//                   uniform profiles does not establish Condition 3"
//
//  Run:   dafny verify Theorem7cd.dfy
// =============================================================================

include "Games.dfy"

// -----------------------------------------------------------------------------
//  THEOREM 7(c).  The two-player game of the proof:
//
//                 column C    column D
//     row C        (3, 3)      (0, 4)
//     row D        (2, 0)      (1, 1)
//
//  Player 0 is row, player 1 is column.
// -----------------------------------------------------------------------------

ghost function G2(i: nat, s: Profile): real
{
  if |s| != 2 then 0.0
  else if s[0] == C && s[1] == C then 3.0
  else if s[0] == C && s[1] == D then (if i == 0 then 0.0 else 4.0)
  else if s[0] == D && s[1] == C then (if i == 0 then 2.0 else 0.0)
  else 1.0
}

// Defection is dominant for the column player.
lemma G2_ColumnDominant()
  ensures GainPositive(2, G2, 1) && GainNonneg(2, G2, 1)
{
  forall s: Profile | |s| == 2 ensures Gain(G2, 1, s) > 0.0 {
    if s[0] == C {
      assert s[1 := D] == [C, D] && s[1 := C] == [C, C];
    } else {
      assert s[1 := D] == [D, D] && s[1 := C] == [D, C];
    }
  }
}

// It is not dominant for the row player, who prefers C against a cooperator.
lemma G2_RowNotDominant()
  ensures Gain(G2, 0, [C, C]) < 0.0
  ensures !C3(2, G2)
{
  var s := [C, C];
  assert s[0 := D] == [D, C] && s[0 := C] == [C, C];
  assert Gain(G2, 0, s) == 2.0 - 3.0;
}

lemma G2_AllDefectIsNash()
  ensures IsNash(2, G2, Pure(AllD(2)))
{
  var d := AllD(2);
  assert d == [D, D];
  assert d[0 := D] == [D, D] && d[0 := C] == [C, D];
  assert d[1 := D] == [D, D] && d[1 := C] == [D, C];
  assert Gain(G2, 0, d) == 1.0 && Gain(G2, 1, d) == 1.0;
  Thm7a_AllDefect(2, G2);
}

// s^D is the only equilibrium, in pure or mixed strategies.
lemma G2_Unique(p: seq<real>)
  requires IsNash(2, G2, p)
  ensures p == Pure(AllD(2))
{
  var d := AllD(2);
  assert d == [D, D];
  // The column player defects for sure, because defection is dominant for it.
  G2_ColumnDominant();
  EGainPositive(2, G2, 1, p);
  PositiveGainPlaysD(2, G2, 1, p);
  // Against a defecting column player, the row player gains 1 - 0 by defecting.
  EGainOthersPure(2, G2, 0, p, d);
  assert d[0 := D] == [D, D] && d[0 := C] == [C, D];
  assert Gain(G2, 0, d) == 1.0;
  PositiveGainPlaysD(2, G2, 0, p);
  assert p == Pure(d);
}

lemma G2_C4()
  ensures C4(2, G2)
{
  assert AllC(2) == [C, C] && AllD(2) == [D, D];
}

// The game satisfies Condition 2 of the theorem's premise: a player's
// defection lowers the other player's payoff, at every profile (strictly).
lemma G2_NegativeExternalities()
  ensures NegativeExternalities(2, G2)
  ensures forall i: nat, j: nat, s: Profile {:trigger G2(i, s[j := D]), G2(i, s[j := C])} ::
            i < 2 && j < 2 && i != j && |s| == 2 ==> G2(i, s[j := D]) < G2(i, s[j := C])
{
  forall i: nat, j: nat, s: Profile {:trigger G2(i, s[j := D]), G2(i, s[j := C])}
    | i < 2 && j < 2 && i != j && |s| == 2
    ensures G2(i, s[j := D]) < G2(i, s[j := C])
  {
    if j == 0 {
      assert s[0 := D] == [D, s[1]] && s[0 := C] == [C, s[1]];
    } else {
      assert s[1 := D] == [s[0], D] && s[1 := C] == [s[0], C];
    }
  }
}

// Theorem 7(c): level 2 holds in a game in which defection is not dominant
// for every player.  The game is within the theorem's premise: two players
// (Condition 1) and negative externalities (Condition 2).
lemma Thm7c()
  ensures NegativeExternalities(2, G2)
  ensures Level2(2, G2)
  ensures !C3(2, G2)
{
  G2_NegativeExternalities();
  G2_AllDefectIsNash();
  forall p: seq<real> | IsNash(2, G2, p) ensures p == Pure(AllD(2)) {
    G2_Unique(p);
  }
  G2_C4();
  G2_RowNotDominant();
}

// -----------------------------------------------------------------------------
//  Symmetric anonymous games (identical players).
//
//  There are two functions uC and uD, the same for all players: a player who
//  cooperates receives uC(k) and a player who defects receives uD(k) when k of
//  the other players cooperate.
// -----------------------------------------------------------------------------

// Number of cooperators among players 0..k-1 other than player i.
ghost function CoopExcept(s: Profile, i: nat, k: nat): nat
  requires k <= |s|
{
  if k == 0 then 0
  else CoopExcept(s, i, k - 1) + (if k - 1 != i && s[k - 1] == C then 1 else 0)
}

// Number of the OTHER players who cooperate.
ghost function OthersC(s: Profile, i: nat): nat
{
  CoopExcept(s, i, |s|)
}

ghost predicate IsSymAnon(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
{
  forall i: nat, s: Profile :: i < n && |s| == n ==>
    U(i, s) == (if s[i] == C then uC(OthersC(s, i)) else uD(OthersC(s, i)))
}

// A player's own action does not change the number of other cooperators.
lemma CoopExceptOwn(s: Profile, i: nat, a: Action, k: nat)
  requires i < |s| && k <= |s|
  ensures CoopExcept(s[i := a], i, k) == CoopExcept(s, i, k)
{
  if k > 0 { CoopExceptOwn(s, i, a, k - 1); }
}

lemma CoopExceptBound(s: Profile, i: nat, k: nat)
  requires i < |s| && k <= |s|
  ensures CoopExcept(s, i, k) <= (if i < k then k - 1 else k)
{
  if k > 0 { CoopExceptBound(s, i, k - 1); }
}

// The profile in which exactly players 0..m-1 cooperate.
ghost function Step(n: nat, m: nat): Profile
  ensures |Step(n, m)| == n
  ensures forall j :: 0 <= j < n ==> Step(n, m)[j] == (if j < m then C else D)
{
  seq(n, j => if j < m then C else D)
}

lemma CoopExceptStep(n: nat, m: nat, i: nat, k: nat)
  requires i < n && k <= n && m <= n
  ensures CoopExcept(Step(n, m), i, k)
       == (if k <= m then k else m) - (if i < k && i < m then 1 else 0)
{
  if k > 0 { CoopExceptStep(n, m, i, k - 1); }
}

// In a symmetric anonymous game the gain from defecting depends only on the
// number k of other cooperators: it is d(k) = uD(k) - uC(k).
lemma SymGain(n: nat, U: Game, uC: nat -> real, uD: nat -> real, i: nat, s: Profile)
  requires IsSymAnon(n, U, uC, uD) && i < n && |s| == n
  ensures OthersC(s, i) <= n - 1
  ensures Gain(U, i, s) == uD(OthersC(s, i)) - uC(OthersC(s, i))
{
  CoopExceptBound(s, i, n);
  CoopExceptOwn(s, i, D, n);
  CoopExceptOwn(s, i, C, n);
  assert OthersC(s[i := D], i) == OthersC(s, i);
  assert OthersC(s[i := C], i) == OthersC(s, i);
  assert U(i, s[i := D]) == uD(OthersC(s[i := D], i));
  assert U(i, s[i := C]) == uC(OthersC(s[i := C], i));
}

// Condition 3 for identical players is: d(k) > 0 for every k = 0, ..., n-1.
lemma SymC3Iff(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
  requires n >= 1 && IsSymAnon(n, U, uC, uD)
  ensures C3(n, U) <==> forall k: nat :: k < n ==> uD(k) > uC(k)
{
  if C3(n, U) {
    forall k: nat | k < n ensures uD(k) > uC(k) {
      // Players 0..k-1 cooperate; the last player sees exactly k cooperators.
      var s := Step(n, k);
      CoopExceptStep(n, k, n - 1, n);
      assert OthersC(s, n - 1) == k;
      SymGain(n, U, uC, uD, n - 1, s);
      assert Gain(U, n - 1, s) > 0.0;
    }
  }
  if forall k: nat :: k < n ==> uD(k) > uC(k) {
    forall i: nat, s: Profile | i < n && |s| == n ensures Gain(U, i, s) > 0.0 {
      SymGain(n, U, uC, uD, i, s);
    }
  }
}

// Condition 4 for identical players is: uC(n-1) > uD(0), that is, R > P.
lemma SymUniformPayoffs(n: nat, U: Game, uC: nat -> real, uD: nat -> real, i: nat)
  requires n >= 1 && IsSymAnon(n, U, uC, uD) && i < n
  ensures U(i, AllC(n)) == uC(n - 1)
  ensures U(i, AllD(n)) == uD(0)
  ensures U(i, AllC(n)[i := D]) == uD(n - 1)
  ensures U(i, AllD(n)[i := C]) == uC(0)
{
  assert AllC(n) == Step(n, n);
  assert AllD(n) == Step(n, 0);
  CoopExceptStep(n, n, i, n);
  CoopExceptStep(n, 0, i, n);
  CoopExceptOwn(AllC(n), i, D, n);
  CoopExceptOwn(AllD(n), i, C, n);
  assert OthersC(AllC(n), i) == n - 1;
  assert OthersC(AllD(n), i) == 0;
  assert OthersC(AllC(n)[i := D], i) == n - 1;
  assert OthersC(AllD(n)[i := C], i) == 0;
}

lemma SymC4Iff(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
  requires n >= 1 && IsSymAnon(n, U, uC, uD)
  ensures C4(n, U) <==> uC(n - 1) > uD(0)
{
  forall i: nat | i < n
    ensures U(i, AllC(n)) == uC(n - 1) && U(i, AllD(n)) == uD(0)
  {
    SymUniformPayoffs(n, U, uC, uD, i);
  }
  if C4(n, U) {
    assert U(0, AllC(n)) > U(0, AllD(n));
  }
}

// -----------------------------------------------------------------------------
//  THEOREM 7(d).
// -----------------------------------------------------------------------------

// s^D is a pure Nash equilibrium and no other pure profile is one.
ghost predicate UniquePureNashAllD(n: nat, U: Game)
{
  IsPureNash(n, U, AllD(n)) &&
  forall s: Profile :: IsPureNash(n, U, s) ==> s == AllD(n)
}

// The induction of the proof, downward from k = n-1: d(k) > 0 for every k.
lemma Thm7d_GainPositiveAt(n: nat, U: Game, uC: nat -> real, uD: nat -> real, k: nat)
  requires n >= 2 && IsSymAnon(n, U, uC, uD)
  requires UniquePureNashAllD(n, U)
  requires k < n
  ensures uD(k) > uC(k)
  decreases n - k
{
  if k == n - 1 {
    // s^C is not an equilibrium, so some player gains by defecting when all
    // n-1 others cooperate.
    var c := AllC(n);
    assert c[0] == C && AllD(n)[0] == D;
    assert !IsPureNash(n, U, c);
    var i: nat, a: Action :| i < n && U(i, c) < U(i, c[i := a]);
    if a == C { assert c[i := C] == c; }
    SymUniformPayoffs(n, U, uC, uD, i);
  } else {
    // Induction hypothesis at m = k+1.
    var m := k + 1;
    Thm7d_GainPositiveAt(n, U, uC, uD, m);
    // The profile with exactly m cooperators is not an equilibrium.
    var s := Step(n, m);
    assert s[0] == C && AllD(n)[0] == D;
    assert !IsPureNash(n, U, s);
    var i: nat, a: Action :| i < n && U(i, s) < U(i, s[i := a]);
    CoopExceptStep(n, m, i, n);
    CoopExceptOwn(s, i, a, n);
    assert OthersC(s[i := a], i) == OthersC(s, i);
    if s[i] == D {
      // A defector faces m cooperators and does not gain by cooperating.
      assert OthersC(s, i) == m;
      if a == D { assert s[i := D] == s; }
      assert U(i, s) == uD(m);
      assert U(i, s[i := C]) == uC(m);
      assert false;
    } else {
      // So a cooperator gains by defecting; it faces m-1 = k other cooperators.
      assert OthersC(s, i) == k;
      if a == C { assert s[i := C] == s; }
      assert U(i, s) == uC(k);
      assert U(i, s[i := D]) == uD(k);
    }
  }
}

// Theorem 7(d), first statement: for identical players, if s^D is the unique
// Nash equilibrium in pure strategies, then Condition 3 holds.
lemma Thm7d(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
  requires n >= 2 && IsSymAnon(n, U, uC, uD)
  requires UniquePureNashAllD(n, U)
  ensures C3(n, U)
{
  forall k: nat | k < n ensures uD(k) > uC(k) {
    Thm7d_GainPositiveAt(n, U, uC, uD, k);
  }
  SymC3Iff(n, U, uC, uD);
}

// Theorem 7(d), second statement: for identical players, level 2 holds if and
// only if Conditions 3 and 4 hold.  (Level 2 allows mixed equilibria.)
lemma Thm7d_Iff(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
  requires n >= 2 && IsSymAnon(n, U, uC, uD)
  ensures Level2(n, U) <==> (C3(n, U) && C4(n, U))
{
  if Level2(n, U) {
    NashPure(n, U, AllD(n));
    forall s: Profile | IsPureNash(n, U, s) ensures s == AllD(n) {
      UniqueAmongPure(n, U, s);
    }
    Thm7d(n, U, uC, uD);
  }
  if C3(n, U) && C4(n, U) {
    Thm7b(n, U);
  }
}

// The same with pure equilibria only: uniqueness among pure profiles is
// already equivalent to Condition 3.
lemma Thm7d_PureIff(n: nat, U: Game, uC: nat -> real, uD: nat -> real)
  requires n >= 2 && IsSymAnon(n, U, uC, uD)
  ensures UniquePureNashAllD(n, U) <==> C3(n, U)
{
  if UniquePureNashAllD(n, U) {
    Thm7d(n, U, uC, uD);
  }
  if C3(n, U) {
    Thm7b_Unique(n, U);
    NashPure(n, U, AllD(n));
    forall s: Profile | IsPureNash(n, U, s) ensures s == AllD(n) {
      UniqueAmongPure(n, U, s);
    }
  }
}

// -----------------------------------------------------------------------------
//  Section 3.7: "In a symmetric two-player game, Conditions 3 and 4 together
//  are the prisoner's dilemma ordering T > R > P > S."
//  Section 5:   "for two identical actors this holds exactly when T > R,
//  P > S and R > P."
//
//  T = uD(1) (defect against a cooperator),  R = uC(1) (both cooperate),
//  P = uD(0) (both defect),                  S = uC(0) (cooperate against D).
// -----------------------------------------------------------------------------

lemma TwoPlayerPDOrdering(U: Game, uC: nat -> real, uD: nat -> real)
  requires IsSymAnon(2, U, uC, uD)
  ensures C3(2, U) <==> (uD(1) > uC(1) && uD(0) > uC(0))                   // T > R and P > S
  ensures (C3(2, U) && C4(2, U)) <==> (uD(1) > uC(1) > uD(0) > uC(0))      // T > R > P > S
{
  SymC3Iff(2, U, uC, uD);
  SymC4Iff(2, U, uC, uD);
  if uD(1) > uC(1) && uD(0) > uC(0) {
    forall k: nat | k < 2 ensures uD(k) > uC(k) { }
  }
}

// -----------------------------------------------------------------------------
//  Section 5: with more than two actors, comparing only the two uniform
//  profiles does not establish Condition 3.  A three-player witness:
//
//     other cooperators k :   0    1    2
//     uC(k)               :   0    5    3
//     uD(k)               :   1    4    6
//
//  T > R (6 > 3), P > S (1 > 0) and R > P (3 > 1), yet with exactly one other
//  cooperator a player prefers to cooperate (5 > 4).
// -----------------------------------------------------------------------------

ghost function SymGame(n: nat, uC: nat -> real, uD: nat -> real): Game
{
  (i: nat, s: Profile) =>
    if i < |s| then (if s[i] == C then uC(OthersC(s, i)) else uD(OthersC(s, i))) else 0.0
}

lemma SymGameIsSymAnon(n: nat, uC: nat -> real, uD: nat -> real)
  ensures IsSymAnon(n, SymGame(n, uC, uD), uC, uD)
{
}

ghost function W3C(k: nat): real { if k == 0 then 0.0 else if k == 1 then 5.0 else 3.0 }
ghost function W3D(k: nat): real { if k == 0 then 1.0 else if k == 1 then 4.0 else 6.0 }

lemma ThreePlayerWitness()
  ensures IsSymAnon(3, SymGame(3, W3C, W3D), W3C, W3D)
  ensures forall i: nat :: i < 3 ==> Gain(SymGame(3, W3C, W3D), i, AllC(3)) > 0.0   // T > R
  ensures forall i: nat :: i < 3 ==> Gain(SymGame(3, W3C, W3D), i, AllD(3)) > 0.0   // P > S
  ensures C4(3, SymGame(3, W3C, W3D))                                               // R > P
  ensures !C3(3, SymGame(3, W3C, W3D))
{
  var U := SymGame(3, W3C, W3D);
  SymGameIsSymAnon(3, W3C, W3D);
  forall i: nat | i < 3
    ensures Gain(U, i, AllC(3)) > 0.0 && Gain(U, i, AllD(3)) > 0.0
  {
    SymUniformPayoffs(3, U, W3C, W3D, i);
    assert AllC(3)[i := C] == AllC(3);
    assert AllD(3)[i := D] == AllD(3);
  }
  SymC4Iff(3, U, W3C, W3D);
  SymC3Iff(3, U, W3C, W3D);
  assert !(W3D(1) > W3C(1));
}

// -----------------------------------------------------------------------------
//  Without identical players, uniqueness among pure profiles does not give
//  Condition 3 either: the game of Theorem 7(c).  (Refutes control NC02.)
// -----------------------------------------------------------------------------

lemma UniquePureWithoutC3()
  ensures UniquePureNashAllD(2, G2) && !C3(2, G2)
{
  Thm7c();
  NashPure(2, G2, AllD(2));
  forall s: Profile | IsPureNash(2, G2, s) ensures s == AllD(2) {
    UniqueAmongPure(2, G2, s);
  }
}
