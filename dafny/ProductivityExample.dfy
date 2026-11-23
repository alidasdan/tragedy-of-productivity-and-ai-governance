// =============================================================================
//  ProductivityExample.dfy -- Example 10 of the paper ("Uniqueness without
//  Dominance") and two further witnesses for statements in Section 4.2.
//
//    Example: n = 2, Q = (3, 1), H = (1, 1/2), alpha = 2, r = 100, c = 25.
//      * Firm 2 prefers to expand against either action of firm 1.
//      * Firm 1 prefers to restrain if firm 2 restrains and to expand if
//        firm 2 expands.
//      * Universal expansion is the unique equilibrium (pure or mixed).
//      * Both firms would be better off under universal restraint.
//
//    "When it fails for a firm ... this does not mean that restraint is
//    dominant for that firm": a market in which (E) fails for a firm that
//    nevertheless gains by expanding when its rival restrains.
//
//  Run:   dafny verify ProductivityExample.dfy
//
//  Firms are indexed from 0: "firm 1" of the paper is index 0.
// =============================================================================

include "ProductivityModel.dfy"

ghost function ExampleMarket(): Market
{
  Market([3.0, 1.0], [1.0, 0.5], 2.0, 100.0, 25.0)
}

lemma ExampleValid()
  ensures ValidMarket(ExampleMarket())
  ensures |ExampleMarket().Q| == 2
{
}

lemma ExampleBases()
  ensures Base(ExampleMarket(), 0) == 1.0 && Top(ExampleMarket(), 0) == 2.0
  ensures Base(ExampleMarket(), 1) == 3.0 && Top(ExampleMarket(), 1) == 6.0
  ensures CostBill(ExampleMarket(), 0) == 25.0 && CostBill(ExampleMarket(), 1) == 12.5
{
  var M := ExampleMarket();
  assert BaseUpTo(M, 0, 0) == 0.0;
  assert BaseUpTo(M, 0, 1) == 0.0;
  assert BaseUpTo(M, 0, 2) == 1.0;
  assert BaseUpTo(M, 1, 0) == 0.0;
  assert BaseUpTo(M, 1, 1) == 3.0;
  assert BaseUpTo(M, 1, 2) == 3.0;
}

// The sign polynomial at the four points that matter.
lemma ExamplePhi()
  ensures Phi(3.0, 25.0, 2.0, 100.0, 1.0) == -100.0     // firm 1, rival restrains
  ensures Phi(3.0, 25.0, 2.0, 100.0, 2.0) == 200.0      // firm 1, rival expands
  ensures Phi(1.0, 12.5, 2.0, 100.0, 3.0) == 350.0      // firm 2, rival restrains
  ensures Phi(1.0, 12.5, 2.0, 100.0, 6.0) == 500.0      // firm 2, rival expands
{
  reveal Phi();
  reveal Den();
}

lemma ExampleExtremeGains()
  ensures GainC(ExampleMarket(), 0) < 0.0 && GainD(ExampleMarket(), 0) > 0.0
  ensures GainC(ExampleMarket(), 1) > 0.0 && GainD(ExampleMarket(), 1) > 0.0
{
  var M := ExampleMarket();
  ExampleValid();
  ExampleBases();
  ExamplePhi();
  ExtremeGains(M, 0);
  ExtremeGains(M, 1);
}

// Rivals' output in a two-firm market is the other firm's output.
lemma ExampleRivals(s: Profile)
  requires |s| == 2
  ensures Rivals(ExampleMarket(), s, 0) == (if s[1] == D then 2.0 else 1.0)
  ensures Rivals(ExampleMarket(), s, 1) == (if s[0] == D then 6.0 else 3.0)
{
  var M := ExampleMarket();
  assert RivalsUpTo(M, s, 0, 0) == 0.0;
  assert RivalsUpTo(M, s, 0, 1) == 0.0;
  assert RivalsUpTo(M, s, 0, 2) == Out(M, s, 1);
  assert RivalsUpTo(M, s, 1, 0) == 0.0;
  assert RivalsUpTo(M, s, 1, 1) == Out(M, s, 0);
  assert RivalsUpTo(M, s, 1, 2) == Out(M, s, 0);
}

// Firm 1 prefers to restrain if firm 2 restrains and to expand if firm 2
// expands; firm 2 prefers to expand against either action of firm 1.
lemma ExamplePreferences(s: Profile)
  requires |s| == 2
  ensures s[1] == C ==> Gain(PGame(ExampleMarket()), 0, s) < 0.0
  ensures s[1] == D ==> Gain(PGame(ExampleMarket()), 0, s) > 0.0
  ensures Gain(PGame(ExampleMarket()), 1, s) > 0.0
{
  var M := ExampleMarket();
  ExampleValid();
  ExampleBases();
  ExamplePhi();
  ExampleRivals(s);
  GainAt(M, 0, s);
  GainAt(M, 1, s);
}

// EXAMPLE 10.
lemma Example10()
  // (E) holds strictly for both firms
  ensures ValidMarket(ExampleMarket()) && AllStrict(ExampleMarket())
  // universal expansion is the unique equilibrium, in pure or mixed strategies
  ensures UniqueNashAllD(2, PGame(ExampleMarket()))
  // both firms would be better off under universal restraint
  ensures C4(2, PGame(ExampleMarket()))
  // so level 2 holds
  ensures Level2(2, PGame(ExampleMarket()))
  // yet expansion is dominant for firm 2 and not for firm 1: Condition 3 fails
  ensures ExpansionDominant(ExampleMarket(), 1)
  ensures !ExpansionDominant(ExampleMarket(), 0)
  ensures !C3(2, PGame(ExampleMarket()))
{
  var M := ExampleMarket();
  ExampleValid();
  ExampleExtremeGains();
  forall i: nat | i < 2 ensures CondEStrict(M, i) {
    ConditionsAsGains(M, i);
  }
  Prop9_iii(M);
  Prop12(M, 1.0, 0.0);
  Prop9_iv(M, 0);
  Prop9_iv(M, 1);
  // Condition 3 would make expansion dominant for firm 1.
  if C3(2, PGame(M)) {
    assert Gain(PGame(M), 0, AllC(2)) > 0.0;
  }
}

// -----------------------------------------------------------------------------
//  "When it [condition (E)] fails for a firm, that firm gains by restraining
//  alone against expanding rivals ...; this does not mean that restraint is
//  dominant for that firm."
//
//  Witness: Q = (1, 3), H = (1, 1), alpha = 2, r = 100, c = 24.  For the small
//  firm (index 0) condition (E) fails, yet it gains by expanding when its
//  rival restrains.
// -----------------------------------------------------------------------------

ghost function FailureMarket(): Market
{
  Market([1.0, 3.0], [1.0, 1.0], 2.0, 100.0, 24.0)
}

lemma FailureWitness()
  ensures ValidMarket(FailureMarket())
  ensures !CondE(FailureMarket(), 0)                 // (E) fails for firm 0
  ensures GainD(FailureMarket(), 0) < 0.0            // it gains by restraining alone
  ensures GainC(FailureMarket(), 0) > 0.0            // but restraint is not dominant
{
  var M := FailureMarket();
  assert ValidMarket(M);
  assert BaseUpTo(M, 0, 0) == 0.0;
  assert BaseUpTo(M, 0, 1) == 0.0;
  assert BaseUpTo(M, 0, 2) == 3.0;
  assert Base(M, 0) == 3.0 && Top(M, 0) == 6.0 && CostBill(M, 0) == 24.0;
  assert Phi(1.0, 24.0, 2.0, 100.0, 3.0) == 120.0 && Phi(1.0, 24.0, 2.0, 100.0, 6.0) == -144.0 by {
    reveal Phi();
    reveal Den();
  }
  ExtremeGains(M, 0);
  ConditionsAsGains(M, 0);
}

// In the same market Condition 4 holds (Proposition 12) and universal
// expansion is not an equilibrium: Condition 4 alone does not give level 1.
// (Refutes control NC04.)
lemma C4WithoutLevel1()
  ensures C4(2, PGame(FailureMarket())) && !Level1(2, PGame(FailureMarket()))
{
  var M := FailureMarket();
  FailureWitness();
  Prop12(M, 1.0, 0.0);
  FailureOfE(M, 0);
}

// -----------------------------------------------------------------------------
//  The weak form of (E) does not give uniqueness.  Two identical firms,
//  Q = H = (1, 1), alpha = 2, r = 3, c = 1: (E) holds with equality for both,
//  so universal expansion is an equilibrium but not the only one.  (Refutes
//  control NC09; the example is Codex's.)
// -----------------------------------------------------------------------------

ghost function BoundaryMarket(): Market
{
  Market([1.0, 1.0], [1.0, 1.0], 2.0, 3.0, 1.0)
}

lemma WeakEWithoutUniqueness()
  ensures ValidMarket(BoundaryMarket()) && AllWeak(BoundaryMarket())
  ensures IsNash(2, PGame(BoundaryMarket()), Pure(AllD(2)))
  ensures !UniqueNashAllD(2, PGame(BoundaryMarket()))
{
  var M := BoundaryMarket();
  assert ValidMarket(M);
  forall i: nat | i < 2 ensures GainD(M, i) == 0.0 && CondE(M, i) && !CondEStrict(M, i) {
    assert BaseUpTo(M, i, 0) == 0.0;
    assert BaseUpTo(M, i, 1) == (if i == 0 then 0.0 else 1.0);
    assert BaseUpTo(M, i, 2) == 1.0;
    assert Base(M, i) == 1.0 && Top(M, i) == 2.0 && CostBill(M, i) == 1.0;
    // Phi(alpha a) = r alpha Q x - cH (alpha Q + x)(Q + x) = 12 - 12 = 0 at x = 2.
    assert Phi(1.0, 1.0, 2.0, 3.0, 2.0) == 0.0 by { reveal Phi(); reveal Den(); }
    GainAt(M, i, AllD(2));
    ExtremeRivals(M, i);
    ConditionsAsGains(M, i);
  }
  Prop9_ii(M);
  Prop9_iii(M);
  assert !CondEStrict(M, 0);
}
