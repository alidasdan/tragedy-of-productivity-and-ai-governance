// =============================================================================
//  Measures.dfy -- the arithmetic claims of Sections 3.7 and 3.8 of
//  the paper.
//
//  Section 3.6 (Tragedy Index).  With grades Low = 1, Medium = 2, High = 3,
//  Extreme = 4 and intensities 10^grade, the Index is the fifth root of the
//  product of five intensities: the positive number x with x^5 = 10^S, where
//  S is the sum of the five grades.  Dafny has no roots, so the Index is
//  characterized by that equation (predicate IsIndex), and each printed value
//  is checked as a rounding:  (v - 1/2)^5 <= 10^S < (v + 1/2)^5.
//
//    * every Index value in Table 3, and the illustrative profile (H,H,H,H,E)
//    * five Mediums give exactly 100
//    * one grade up multiplies the Index by a factor between 1.58 and 1.59
//    * equal grade sums give equal Indexes; a larger sum gives a larger Index
//    * AI governance is between 3.98 and 3.99 times the next-highest cases
//    * one Extreme with four Lows: Index about 40, arithmetic mean 2,008
//    * an Absent dimension (intensity 0) gives Index 0
//
//  Section 3.7 (game-theoretic measures).
//    * the Price of Anarchy example: T = 10, R = 3, P = 1, S = 0
//    * 1 - 1/PoA is the fraction of the optimal welfare lost
//    * for identical players tau = (T - R)/(R - P) = G / v
//    * a temptation ratio below one does not by itself make the trigger
//      arrangement an equilibrium
//
//  Run:   dafny verify Measures.dfy
// =============================================================================

include "Theorem7cd.dfy"

// -----------------------------------------------------------------------------
//  Fifth powers.
// -----------------------------------------------------------------------------

// The product a * b, opaque: the solver is unreliable with squares, so the
// facts needed about products are proved once, for distinct arguments.
opaque ghost function Prod(a: real, b: real): real { a * b }

lemma ProdPos(a: real, b: real)
  requires a > 0.0 && b > 0.0
  ensures Prod(a, b) > 0.0
{
  reveal Prod();
  MulPos(a, b);
}

lemma DistribLeft(b: real, d: real, c: real)
  ensures b * (d - c) == b * d - b * c
{
}

lemma DistribRight(b: real, a: real, c: real)
  ensures (b - a) * c == b * c - a * c
{
}

lemma ProdLt(a: real, b: real, c: real, d: real)
  requires 0.0 < a < b && 0.0 < c < d
  ensures Prod(a, c) < Prod(b, d)
{
  reveal Prod();
  var p := b * (d - c);
  var q := (b - a) * c;
  MulPos(b, d - c);
  MulPos(b - a, c);
  DistribLeft(b, d, c);
  DistribRight(b, a, c);
  var bd, bc, ac := b * d, b * c, a * c;
  assert p == bd - bc && q == bc - ac;
  assert p > 0.0 && q > 0.0;
  assert ac < bd;
}

ghost function Sq(x: real): real { Prod(x, x) }

ghost function P5(x: real): real { Prod(Sq(Sq(x)), x) }

lemma P5Positive(x: real)
  requires x > 0.0
  ensures P5(x) > 0.0
{
  ProdPos(x, x);
  ProdPos(Sq(x), Sq(x));
  ProdPos(Sq(Sq(x)), x);
}

lemma P5Monotone(x: real, y: real)
  requires 0.0 < x < y
  ensures P5(x) < P5(y)
{
  ProdPos(x, x);
  ProdLt(x, y, x, y);
  var sx, sy := Sq(x), Sq(y);
  ProdPos(sx, sx);
  ProdLt(sx, sy, sx, sy);
  ProdLt(Sq(sx), Sq(sy), x, y);
}

lemma FifthPowerOf(x: real)
  ensures P5(x) == x * x * x * x * x
{
  reveal Prod();
  var s := x * x;
  assert Sq(x) == s;
  assert Sq(s) == s * s;
  assert (s * s) * x == x * x * x * x * x;
}

// P5(c x) = P5(c) P5(x).
lemma P5Product(c: real, x: real, cx: real)
  requires cx == c * x
  ensures P5(cx) == P5(c) * P5(x)
{
  FifthPowerOf(cx);
  FifthPowerOf(c);
  FifthPowerOf(x);
  var c2, x2 := c * c, x * x;
  assert cx * cx == c2 * x2;
  assert (cx * cx) * (cx * cx) == (c2 * c2) * (x2 * x2);
  assert cx * cx * cx * cx * cx == ((cx * cx) * (cx * cx)) * cx;
  assert ((c2 * c2) * (x2 * x2)) * (c * x) == ((c2 * c2) * c) * ((x2 * x2) * x);
  assert c * c * c * c * c == (c2 * c2) * c;
  assert x * x * x * x * x == (x2 * x2) * x;
}

ghost function Pow10(k: nat): real
{
  if k == 0 then 1.0 else 10.0 * Pow10(k - 1)
}

lemma Pow10Increasing(a: nat, b: nat)
  requires a < b
  ensures 0.0 < Pow10(a) < Pow10(b)
  decreases b
{
  if a > 0 { Pow10Increasing(a - 1, b - 1); }
  else {
    if b > 1 { Pow10Increasing(0, b - 1); }
  }
}

// x is the Index of a profile whose five grades sum to S.
ghost predicate IsIndex(x: real, S: nat)
{
  x > 0.0 && P5(x) == Pow10(S)
}

// The Index is determined by the grade sum ("profiles with the same average
// grade receive the same index").
lemma IndexUnique(x: real, y: real, S: nat)
  requires IsIndex(x, S) && IsIndex(y, S)
  ensures x == y
{
  if x < y { P5Monotone(x, y); }
  if y < x { P5Monotone(y, x); }
}

// A larger grade sum gives a larger Index, and conversely: any increasing
// function of the grade sum (such as the sum itself) ranks domains alike.
lemma IndexOrder(x: real, Sx: nat, y: real, Sy: nat)
  requires IsIndex(x, Sx) && IsIndex(y, Sy)
  ensures Sx < Sy <==> x < y
{
  if Sx < Sy {
    Pow10Increasing(Sx, Sy);
    if y < x { P5Monotone(y, x); }
  }
  if Sy < Sx {
    Pow10Increasing(Sy, Sx);
    if x < y { P5Monotone(x, y); }
  }
  if Sx == Sy { IndexUnique(x, y, Sx); }
}

// Rounding: if lo^5 <= 10^S < hi^5 then lo <= Index < hi.
lemma IndexBetween(x: real, S: nat, lo: real, hi: real)
  requires IsIndex(x, S) && 0.0 < lo < hi
  requires P5(lo) <= Pow10(S) < P5(hi)
  ensures lo <= x < hi
{
  if x < lo { P5Monotone(x, lo); }
  if x > hi { P5Monotone(hi, x); }
}

// -----------------------------------------------------------------------------
//  Table 3.
// -----------------------------------------------------------------------------

datatype Grade = Low | Medium | High | Extreme

ghost function G(g: Grade): nat
{
  match g
  case Low => 1
  case Medium => 2
  case High => 3
  case Extreme => 4
}

ghost function GradeSum(c1: Grade, c2: Grade, c3: Grade, c4: Grade, c5: Grade): nat
{
  G(c1) + G(c2) + G(c3) + G(c4) + G(c5)
}

lemma Pow10Values()
  ensures Pow10(1) == 10.0 && Pow10(2) == 100.0 && Pow10(3) == 1000.0 && Pow10(4) == 10000.0
  ensures Pow10(6) == 1000000.0
  ensures Pow10(8) == 100000000.0
  ensures Pow10(10) == 10000000000.0
  ensures Pow10(11) == 100000000000.0
  ensures Pow10(12) == 1000000000000.0
  ensures Pow10(13) == 10000000000000.0
  ensures Pow10(15) == 1000000000000000.0
  ensures Pow10(16) == 10000000000000000.0
  ensures Pow10(18) == 1000000000000000000.0
{
  assert Pow10(0) == 1.0;
  assert Pow10(1) == 10.0;
  assert Pow10(2) == 100.0;
  assert Pow10(3) == 1000.0;
  assert Pow10(4) == 10000.0;
  assert Pow10(5) == 100000.0;
  assert Pow10(6) == 1000000.0;
  assert Pow10(7) == 10000000.0;
  assert Pow10(8) == 100000000.0;
  assert Pow10(9) == 1000000000.0;
  assert Pow10(10) == 10000000000.0;
  assert Pow10(11) == 100000000000.0;
  assert Pow10(12) == 1000000000000.0;
  assert Pow10(13) == 10000000000000.0;
  assert Pow10(14) == 100000000000000.0;
  assert Pow10(15) == 1000000000000000.0;
  assert Pow10(16) == 10000000000000000.0;
  assert Pow10(17) == 100000000000000000.0;
  assert Pow10(18) == 1000000000000000000.0;
}

// The intensity of a grade is 10^grade: 10, 100, 1,000, 10,000.
lemma Intensities()
  ensures Pow10(G(Low)) == 10.0 && Pow10(G(Medium)) == 100.0
  ensures Pow10(G(High)) == 1000.0 && Pow10(G(Extreme)) == 10000.0
{
  Pow10Values();
}

// 10^(a+b) = 10^a 10^b, stated with the product as a parameter.
lemma Pow10Add(a: nat, b: nat, prod: real)
  requires prod == Pow10(a) * Pow10(b)
  ensures prod == Pow10(a + b)
{
  if a > 0 {
    var q := Pow10(a - 1) * Pow10(b);
    Pow10Add(a - 1, b, q);
    assert Pow10(a + b) == 10.0 * Pow10(a - 1 + b);
    assert Pow10(a) == 10.0 * Pow10(a - 1);
    assert (10.0 * Pow10(a - 1)) * Pow10(b) == 10.0 * q;
  }
}

// A chain of four products of powers of ten.
lemma {:fuel Pow10, 0} ProductChain(g1: nat, g2: nat, g3: nat, g4: nat, g5: nat,
                                    p2: real, p3: real, p4: real, p5: real)
  requires p2 == Pow10(g1) * Pow10(g2) && p3 == p2 * Pow10(g3)
  requires p4 == p3 * Pow10(g4) && p5 == p4 * Pow10(g5)
  ensures p5 == Pow10(g1 + g2 + g3 + g4 + g5)
{
  Pow10Add(g1, g2, p2);
  Pow10Add(g1 + g2, g3, p3);
  Pow10Add(g1 + g2 + g3, g4, p4);
  Pow10Add(g1 + g2 + g3 + g4, g5, p5);
}

// The product of the five intensities is 10^(sum of the grades): "the index
// equals ten raised to the average grade".
lemma {:fuel Pow10, 0} ProductOfIntensities(c1: Grade, c2: Grade, c3: Grade, c4: Grade, c5: Grade)
  ensures Pow10(G(c1)) * Pow10(G(c2)) * Pow10(G(c3)) * Pow10(G(c4)) * Pow10(G(c5))
       == Pow10(GradeSum(c1, c2, c3, c4, c5))
{
  var g1, g2, g3, g4, g5 := G(c1), G(c2), G(c3), G(c4), G(c5);
  var p2 := Pow10(g1) * Pow10(g2);
  var p3 := p2 * Pow10(g3);
  var p4 := p3 * Pow10(g4);
  var p5 := p4 * Pow10(g5);
  ProductChain(g1, g2, g3, g4, g5, p2, p3, p4, p5);
}

// The grade sums of the ten rows of Table 3 and of the illustrative profile.
lemma IndexTable_GradeSums()
  ensures GradeSum(Medium, Medium, Medium, Medium, Medium) == 10      // Commons
  ensures GradeSum(Low, Extreme, High, Extreme, High) == 15           // Security
  ensures GradeSum(Extreme, High, High, Medium, High) == 15           // Bank Runs
  ensures GradeSum(Medium, Medium, Medium, Medium, High) == 11        // Space Debris
  ensures GradeSum(Extreme, Medium, Medium, Medium, High) == 13       // Antibiotics
  ensures GradeSum(Medium, Low, Low, Medium, Medium) == 8             // Public Goods
  ensures GradeSum(Low, Low, Low, Low, Medium) == 6                   // Hockey Helmets
  ensures GradeSum(High, High, Medium, Extreme, High) == 15           // Climate Change
  ensures GradeSum(High, Medium, Medium, Medium, High) == 12          // Productivity
  ensures GradeSum(High, High, Extreme, Extreme, Extreme) == 18       // AI Governance
  ensures GradeSum(High, High, High, High, Extreme) == 16             // illustrative profile
  ensures GradeSum(Extreme, Low, Low, Low, Low) == 8                  // one Extreme, four Low
{
}

// Exact values: grade sums 10 and 15.
lemma IndexTable_Exact()
  ensures IsIndex(100.0, 10)      // Commons; "five conditions all rated Medium give 100"
  ensures IsIndex(1000.0, 15)     // Security, Bank Runs, Climate Change
{
  Pow10Values();
  FifthPowerOf(100.0);
  FifthPowerOf(1000.0);
}

// The fifth powers of the rounding bounds, against the powers of ten.
lemma FifthPowers()
  ensures P5(157.5) <= 100000000000.0 < P5(158.5)
  ensures P5(397.5) <= 10000000000000.0 < P5(398.5)
  ensures P5(39.5) <= 100000000.0 < P5(40.5)
  ensures P5(15.5) <= 1000000.0 < P5(16.5)
  ensures P5(250.5) <= 1000000000000.0 < P5(251.5)
  ensures P5(3980.5) <= 1000000000000000000.0 < P5(3981.5)
  ensures P5(1584.5) <= 10000000000000000.0 < P5(1585.5)
{
  FifthPowerOf(157.5); FifthPowerOf(158.5);
  FifthPowerOf(397.5); FifthPowerOf(398.5);
  FifthPowerOf(39.5); FifthPowerOf(40.5);
  FifthPowerOf(15.5); FifthPowerOf(16.5);
  FifthPowerOf(250.5); FifthPowerOf(251.5);
  FifthPowerOf(3980.5); FifthPowerOf(3981.5);
  FifthPowerOf(1584.5); FifthPowerOf(1585.5);
}

// Rounded values: v - 1/2 <= Index < v + 1/2 for the printed v.
lemma IndexTable_Rounded(x: real, S: nat)
  requires IsIndex(x, S)
  ensures S == 11 ==> 157.5 <= x < 158.5        // Space Debris     158
  ensures S == 13 ==> 397.5 <= x < 398.5        // Antibiotics      398
  ensures S == 8 ==> 39.5 <= x < 40.5           // Public Goods      40; one Extreme and four Low
  ensures S == 6 ==> 15.5 <= x < 16.5           // Hockey Helmets    16
  ensures S == 12 ==> 250.5 <= x < 251.5        // Productivity     251
  ensures S == 18 ==> 3980.5 <= x < 3981.5      // AI Governance  3,981
  ensures S == 16 ==> 1584.5 <= x < 1585.5      // (H,H,H,H,E)    1,585
  ensures S == 10 ==> x == 100.0                // Commons          100
  ensures S == 15 ==> x == 1000.0               // Security, Bank Runs, Climate Change  1,000
{
  Pow10Values();
  IndexTable_Exact();
  FifthPowers();
  if S == 10 { IndexUnique(x, 100.0, 10); }
  if S == 15 { IndexUnique(x, 1000.0, 15); }
  if S == 11 { IndexBetween(x, S, 157.5, 158.5); }
  if S == 13 { IndexBetween(x, S, 397.5, 398.5); }
  if S == 8 { IndexBetween(x, S, 39.5, 40.5); }
  if S == 6 { IndexBetween(x, S, 15.5, 16.5); }
  if S == 12 { IndexBetween(x, S, 250.5, 251.5); }
  if S == 18 { IndexBetween(x, S, 3980.5, 3981.5); }
  if S == 16 { IndexBetween(x, S, 1584.5, 1585.5); }
}

// -----------------------------------------------------------------------------
//  Statements about the Index in the text of Section 3.6.
// -----------------------------------------------------------------------------

// If P5(y) = k P5(x) and lo^5 < k < hi^5, then lo x < y < hi x.
lemma RatioBetween(x: real, y: real, k: real, lo: real, hi: real)
  requires x > 0.0 && y > 0.0 && 0.0 < lo < hi
  requires P5(y) == k * P5(x)
  requires P5(lo) < k < P5(hi)
  ensures lo * x < y < hi * x
{
  var lx, hx := lo * x, hi * x;
  MulPos(lo, x);
  MulPos(hi, x);
  P5Product(lo, x, lx);
  P5Product(hi, x, hx);
  P5Positive(x);
  var px := P5(x);
  MulPos(k - P5(lo), px);
  MulPos(P5(hi) - k, px);
  assert (k - P5(lo)) * px == k * px - P5(lo) * px;
  assert (P5(hi) - k) * px == P5(hi) * px - k * px;
  assert P5(lx) < P5(y) < P5(hx);
  if y < lx { P5Monotone(y, lx); }
  if y > hx { P5Monotone(hx, y); }
}

// "Raising any one condition by one grade multiplies the index by
// 10^(1/5), about 1.58."
lemma OneGradeUp(x: real, y: real, S: nat)
  requires IsIndex(x, S) && IsIndex(y, S + 1)
  ensures P5(y) == 10.0 * P5(x)
  ensures 1.58 * x < y < 1.59 * x
{
  FifthPowerOf(1.58);
  FifthPowerOf(1.59);
  RatioBetween(x, y, 10.0, 1.58, 1.59);
}

// "AI Governance receives an index of 3,981, about four times that of the
// next-highest cases (a difference of 0.6 in the average grade)": grade sums
// 18 and 15, a difference of 3 in the sum, 3/5 in the average.
lemma AIAgainstNextHighest(x: real, y: real)
  requires IsIndex(x, 18) && IsIndex(y, 15)
  ensures 3.98 * y < x < 3.99 * y
  ensures (18.0 - 15.0) / 5.0 == 0.6
{
  Pow10Values();
  FifthPowerOf(3.98);
  FifthPowerOf(3.99);
  RatioBetween(y, x, 1000.0, 3.98, 3.99);
}

// "One Extreme condition with four Low ones gives an index of about 40, below
// the 100 of five Medium conditions, whereas the arithmetic mean of the same
// intensities would be about 2,000."
lemma OneExtremeFourLow(x: real)
  requires IsIndex(x, GradeSum(Extreme, Low, Low, Low, Low))
  ensures 39.5 <= x < 40.5 && x < 100.0
  ensures (10000.0 + 10.0 + 10.0 + 10.0 + 10.0) / 5.0 == 2008.0
{
  IndexTable_Rounded(x, 8);
}

// "If any dimension has intensity zero (Absent), the index is zero": the
// fifth root of a zero product is zero.
lemma AbsentGivesZero(x: real)
  requires x >= 0.0 && P5(x) == 0.0
  ensures x == 0.0
{
  if x > 0.0 { P5Positive(x); }
}

// The ranking of Section 3.6: AI governance has the highest composite score
// among the cases assessed.
lemma IndexTable_Ranking(ai: real, next: real, prod: real, anti: real, pub: real, helmets: real,
                     debris: real, commons: real)
  requires IsIndex(ai, 18) && IsIndex(next, 15) && IsIndex(prod, 12) && IsIndex(anti, 13)
  requires IsIndex(pub, 8) && IsIndex(helmets, 6) && IsIndex(debris, 11) && IsIndex(commons, 10)
  ensures ai > next > anti > prod > debris > commons > pub > helmets
{
  IndexOrder(next, 15, ai, 18);
  IndexOrder(anti, 13, next, 15);
  IndexOrder(prod, 12, anti, 13);
  IndexOrder(debris, 11, prod, 12);
  IndexOrder(commons, 10, debris, 11);
  IndexOrder(pub, 8, commons, 10);
  IndexOrder(helmets, 6, pub, 8);
}

// -----------------------------------------------------------------------------
//  Section 3.7: the Price of Anarchy example.
//
//  Symmetric two-player game with T = 10, R = 3, P = 1, S = 0.
// -----------------------------------------------------------------------------

ghost function PoAC(k: nat): real { if k == 0 then 0.0 else 3.0 }     // S, R
ghost function PoAD(k: nat): real { if k == 0 then 1.0 else 10.0 }    // P, T

ghost function PoAGame(): Game { SymGame(2, PoAC, PoAD) }

// Total welfare: the sum of the two players' payoffs.
ghost function Welfare(U: Game, s: Profile): real { U(0, s) + U(1, s) }

// In a two-player game the number of other cooperators is 1 or 0 according
// to the other player's action.
lemma TwoPlayerOthers(s: Profile)
  requires |s| == 2
  ensures OthersC(s, 0) == (if s[1] == C then 1 else 0)
  ensures OthersC(s, 1) == (if s[0] == C then 1 else 0)
{
  assert CoopExcept(s, 0, 0) == 0 && CoopExcept(s, 1, 0) == 0;
  assert CoopExcept(s, 0, 1) == CoopExcept(s, 0, 0);
  assert CoopExcept(s, 0, 2) == CoopExcept(s, 0, 1) + (if s[1] == C then 1 else 0);
  assert CoopExcept(s, 1, 1) == CoopExcept(s, 1, 0) + (if s[0] == C then 1 else 0);
  assert CoopExcept(s, 1, 2) == CoopExcept(s, 1, 1);
}

lemma PoAWelfare(s: Profile)
  requires |s| == 2
  ensures s[0] == C && s[1] == C ==> Welfare(PoAGame(), s) == 6.0
  ensures s[0] == C && s[1] == D ==> Welfare(PoAGame(), s) == 10.0
  ensures s[0] == D && s[1] == C ==> Welfare(PoAGame(), s) == 10.0
  ensures s[0] == D && s[1] == D ==> Welfare(PoAGame(), s) == 2.0
  ensures Welfare(PoAGame(), s) <= 10.0
{
  TwoPlayerOthers(s);
  var U := PoAGame();
  assert U(0, s) == (if s[0] == C then PoAC(OthersC(s, 0)) else PoAD(OthersC(s, 0)));
  assert U(1, s) == (if s[1] == C then PoAC(OthersC(s, 1)) else PoAD(OthersC(s, 1)));
}

// "Condition 4 alone does not make universal cooperation the welfare maximum:
// ... total welfare is 6 under mutual cooperation and 10 when exactly one
// player defects, so U_coop / U_nash = 3 while the Price of Anarchy is 5."
lemma PriceOfAnarchyExample()
  // Conditions 3 and 4 hold, so s^D is the only equilibrium (pure or mixed)
  ensures C3(2, PoAGame()) && C4(2, PoAGame()) && UniqueNashAllD(2, PoAGame())
  // welfare 6 under mutual cooperation, 10 when exactly one player defects,
  // 2 at the (only) equilibrium
  ensures Welfare(PoAGame(), AllC(2)) == 6.0
  ensures Welfare(PoAGame(), [C, D]) == 10.0 && Welfare(PoAGame(), [D, C]) == 10.0
  ensures Welfare(PoAGame(), AllD(2)) == 2.0
  // the largest total welfare over all profiles is 10
  ensures forall s: Profile :: |s| == 2 ==> Welfare(PoAGame(), s) <= 10.0
  // U_coop / U_nash = 3, Price of Anarchy = 5
  ensures Welfare(PoAGame(), AllC(2)) / Welfare(PoAGame(), AllD(2)) == 3.0
  ensures 10.0 / Welfare(PoAGame(), AllD(2)) == 5.0
{
  var U := PoAGame();
  SymGameIsSymAnon(2, PoAC, PoAD);
  TwoPlayerPDOrdering(U, PoAC, PoAD);
  Thm7b(2, U);
  PoAWelfare(AllC(2));
  PoAWelfare(AllD(2));
  PoAWelfare([C, D]);
  PoAWelfare([D, C]);
  forall s: Profile | |s| == 2 ensures Welfare(U, s) <= 10.0 {
    PoAWelfare(s);
  }
}

// The same bound for mixed profiles: expected total welfare never exceeds 10,
// so the maximum in the Price of Anarchy is 10 whether or not mixing is allowed.
ghost function WelfareGame(U: Game): Game
{
  (i: nat, s: Profile) => U(0, s) + U(1, s)
}

lemma MixAdd(w: real, x1: real, y1: real, x2: real, y2: real)
  ensures Mix(w, x1 + x2, y1 + y2) == Mix(w, x1, y1) + Mix(w, x2, y2)
{
  reveal Mix();
}

// The expectation of the sum is the sum of the expectations.
lemma ExpectedWelfare(n: nat, U: Game, p: seq<real>, s: Profile)
  requires |p| == n && |s| <= n
  ensures EUfrom(n, WelfareGame(U), 0, p, s) == EUfrom(n, U, 0, p, s) + EUfrom(n, U, 1, p, s)
  decreases n - |s|
{
  if |s| < n {
    ExpectedWelfare(n, U, p, s + [C]);
    ExpectedWelfare(n, U, p, s + [D]);
    MixAdd(p[|s|], EUfrom(n, U, 0, p, s + [C]), EUfrom(n, U, 0, p, s + [D]),
           EUfrom(n, U, 1, p, s + [C]), EUfrom(n, U, 1, p, s + [D]));
  }
}

lemma PriceOfAnarchyMixed(p: seq<real>)
  requires IsMixed(2, p)
  ensures EU(2, PoAGame(), 0, p) + EU(2, PoAGame(), 1, p) <= 10.0
{
  var U := PoAGame();
  var W := WelfareGame(U);
  ExpectedWelfare(2, U, p, []);
  forall t: Profile | |t| == 2 ensures 0.0 <= W(0, t) <= 10.0 {
    PoAWelfare(t);
    TwoPlayerOthers(t);
  }
  EUfromBounded(2, W, 0, p, [], 0.0, 10.0);
}

lemma DivMulM(a: real, b: real)
  requires b != 0.0
  ensures (a / b) * b == a
{
}

lemma CancelEq(a: real, b: real, m: real)
  requires m > 0.0 && a * m == b * m
  ensures a == b
{
  var d := a - b;
  assert d * m == a * m - b * m;
  if d > 0.0 { MulPos(d, m); }
  if d < 0.0 { MulPos(-d, m); assert (-d) * m == -(d * m); }
}

lemma QuotientPositive(a: real, b: real)
  requires a > 0.0 && b > 0.0
  ensures a / b > 0.0
{
  var q := a / b;
  DivMulM(a, b);
  if q <= 0.0 {
    MulNonneg(-q, b);
    assert (-q) * b == -(q * b);
  }
}

lemma InverseStep(inv: real, poa: real, Wne: real, Wopt: real)
  requires inv * poa == 1.0 && poa * Wne == Wopt
  ensures inv * Wopt == Wne
{
  assert inv * (poa * Wne) == (inv * poa) * Wne;
}

// "1 - 1/PoA is the fraction of the optimal welfare that is lost at the
// worst equilibrium."
lemma FractionLost(Wopt: real, Wne: real)
  requires Wopt > 0.0 && Wne > 0.0
  ensures Wopt / Wne > 0.0
  ensures (Wopt - Wne) / Wopt == 1.0 - 1.0 / (Wopt / Wne)
{
  var poa := Wopt / Wne;
  QuotientPositive(Wopt, Wne);
  DivMulM(Wopt, Wne);
  var inv := 1.0 / poa;
  DivMulM(1.0, poa);
  InverseStep(inv, poa, Wne, Wopt);
  var f := (Wopt - Wne) / Wopt;
  DivMulM(Wopt - Wne, Wopt);
  assert (1.0 - inv) * Wopt == Wopt - inv * Wopt;
  CancelEq(f, 1.0 - inv, Wopt);
}

// "When s^D is the only equilibrium and universal cooperation maximizes total
// welfare, this is U_coop / U_nash, which equals R / P in the symmetric case
// with additive welfare": n R / (n P) = R / P.
lemma SymmetricWelfareRatio(n: real, R: real, P: real)
  requires n > 0.0 && P > 0.0
  ensures n * P > 0.0
  ensures (n * R) / (n * P) == R / P
{
  MulPos(n, P);
  var nP := n * P;
  var a, b := (n * R) / nP, R / P;
  DivMulM(n * R, nP);
  DivMulM(R, P);
  assert b * nP == n * (b * P);
  CancelEq(a, b, nP);
}

// "For identical players tau = G / v": T - R is the gain from defecting when
// all others cooperate, and R - P is the surplus from cooperation.
lemma TauIsGainOverSurplus(n: nat, U: Game, uC: nat -> real, uD: nat -> real, i: nat)
  requires n >= 1 && IsSymAnon(n, U, uC, uD) && i < n
  ensures Gain(U, i, AllC(n)) == uD(n - 1) - uC(n - 1)          // G = T - R
  ensures U(i, AllC(n)) - U(i, AllD(n)) == uC(n - 1) - uD(0)    // v = R - P
{
  SymUniformPayoffs(n, U, uC, uD, i);
  assert AllC(n)[i := C] == AllC(n);
}

// "A value of tau below one is therefore not by itself a criterion that
// coordination is feasible": with tau = 1/2, psi = 1/10 and delta = 1/2 the
// trigger condition tau <= psi delta / (1 - delta) fails.
lemma TauBelowOneIsNotEnough()
  ensures 0.5 < 1.0 && !(0.5 <= 0.1 * 0.5 / (1.0 - 0.5))
{
}
