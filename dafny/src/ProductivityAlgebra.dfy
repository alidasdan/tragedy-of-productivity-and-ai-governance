// =============================================================================
//  ProductivityAlgebra.dfy -- the real-number algebra behind Proposition 9 of
//  the paper (Section 4.2, "Formalization: The N-Firm Game").
//
//  Everything here is about one firm with output Q, hourly-cost bill cH = c H,
//  productivity factor alpha, market revenue r, and rivals' total output x.
//  No games appear; ProductivityModel.dfy connects these facts to the N-firm
//  game.
//
//    GainF       the firm's gain from expanding, as a difference of payoffs
//    Phi         a polynomial with the same sign as the gain
//    GainDisplayed   the formula for g_i(x) displayed before Proposition 9
//    PhiInterval     the smallest gain on [a, alpha a] is at an endpoint
//    PhiSmallFirm / PhiBigFirm   which endpoint, by market share
//    SigmaFormAllD / SigmaFormAllC   the conditions in terms of the share
//
//  Run:   dafny verify ProductivityAlgebra.dfy
// =============================================================================

include "Games.dfy"

// -----------------------------------------------------------------------------
//  Fractions and signs.
// -----------------------------------------------------------------------------

lemma DivMul(a: real, b: real)
  requires b != 0.0
  ensures (a / b) * b == a
{
}

lemma ProductSign(p: real, q: real)
  requires q > 0.0
  ensures (p * q > 0.0 <==> p > 0.0) && (p * q >= 0.0 <==> p >= 0.0) && (p * q == 0.0 <==> p == 0.0)
{
  if p > 0.0 { MulPos(p, q); }
  if p < 0.0 { MulPos(-p, q); assert (-p) * q == -(p * q); }
}

// x <= num / den  <==>  x den <= num, for den > 0; and the strict form.
lemma LeDivIff(x: real, num: real, den: real)
  requires den > 0.0
  ensures (x <= num / den <==> x * den <= num) && (x < num / den <==> x * den < num)
{
  var f := num / den;
  DivMul(num, den);
  ProductSign(f - x, den);
  assert (f - x) * den == num - x * den;
}

// a / b compared with c / d by cross-multiplication, for b, d > 0.
lemma FracCompare(a: real, b: real, c: real, d: real)
  requires b > 0.0 && d > 0.0
  ensures (a / b < c / d <==> a * d < c * b)
  ensures (a / b <= c / d <==> a * d <= c * b)
  ensures (a / b == c / d <==> a * d == c * b)
{
  var u, w := a / b, c / d;
  DivMul(a, b);
  DivMul(c, d);
  MulPos(b, d);
  ProductSign(w - u, b * d);
  assert (w - u) * (b * d) == (w * d) * b - (u * b) * d;
}

// If g W = a phi with W > 0 and a > 0, then g and phi have the same sign.
lemma SameSign(g: real, W: real, a: real, phi: real)
  requires W > 0.0 && a > 0.0 && g * W == a * phi
  ensures (g > 0.0 <==> phi > 0.0) && (g >= 0.0 <==> phi >= 0.0) && (g == 0.0 <==> phi == 0.0)
{
  ProductSign(g, W);
  ProductSign(phi, a);
  assert a * phi == phi * a;
}

// -----------------------------------------------------------------------------
//  The gain from expanding.
// -----------------------------------------------------------------------------

// Payoff from expanding (output alpha Q, full hours) and from restraining
// (output Q, hours H / alpha), given rivals' output x.
ghost function PayD(Q: real, cH: real, alpha: real, r: real, x: real): real
  requires alpha * Q + x != 0.0
{
  r * (alpha * Q / (alpha * Q + x)) - cH
}

ghost function PayC(Q: real, cH: real, alpha: real, r: real, x: real): real
  requires Q + x != 0.0 && alpha != 0.0
{
  r * (Q / (Q + x)) - cH / alpha
}

ghost predicate FirmOK(Q: real, cH: real, alpha: real, r: real)
{
  Q > 0.0 && cH >= 0.0 && alpha > 1.0 && r > 0.0
}

ghost function GainF(Q: real, cH: real, alpha: real, r: real, x: real): real
  requires FirmOK(Q, cH, alpha, r) && x > 0.0
{
  PayD(Q, cH, alpha, r, x) - PayC(Q, cH, alpha, r, x)
}

// (alpha Q + x)(Q + x).
opaque ghost function Den(Q: real, alpha: real, x: real): real
{
  (alpha * Q + x) * (Q + x)
}

// r alpha Q x - cH (alpha Q + x)(Q + x): it has the sign of the gain.
opaque ghost function Phi(Q: real, cH: real, alpha: real, r: real, x: real): real
{
  r * alpha * Q * x - cH * Den(Q, alpha, x)
}

lemma DenPositive(Q: real, alpha: real, x: real)
  requires Q > 0.0 && alpha > 1.0 && x > 0.0
  ensures alpha * Q > 0.0 && Den(Q, alpha, x) > 0.0
{
  reveal Den();
  MulPos(alpha, Q);
  MulPos(alpha * Q + x, Q + x);
}

// Proposition 9(i): expanding yields a strictly higher market share.
lemma ShareHigher(Q: real, alpha: real, x: real)
  requires Q > 0.0 && alpha > 1.0 && x > 0.0
  ensures alpha * Q + x > 0.0 && Q + x > 0.0
  ensures alpha * Q / (alpha * Q + x) > Q / (Q + x)
{
  MulPos(alpha, Q);
  FracCompare(Q, Q + x, alpha * Q, alpha * Q + x);
  // Q (alpha Q + x) < alpha Q (Q + x)  <==>  Q x < alpha Q x.
  MulPos(Q, x);
  MulPos(alpha - 1.0, Q * x);
  assert (alpha * Q) * (Q + x) - Q * (alpha * Q + x) == (alpha - 1.0) * (Q * x);
}

// The polynomial identity behind the sign of the gain, with the three
// quotients named: u = alpha Q / (alpha Q + x), w = Q / (Q + x), k = cH / alpha.
lemma GainPoly(Q: real, cH: real, alpha: real, r: real, x: real, u: real, w: real, k: real)
  requires u * (alpha * Q + x) == alpha * Q
  requires w * (Q + x) == Q
  requires k * alpha == cH
  ensures ((r * u - cH) - (r * w - k)) * (alpha * Den(Q, alpha, x))
       == (alpha - 1.0) * Phi(Q, cH, alpha, r, x)
{
  reveal Den();
  reveal Phi();
  var D1, D2 := alpha * Q + x, Q + x;
  var DD := D1 * D2;
  var W := alpha * DD;
  assert Den(Q, alpha, x) == DD;
  // Term by term.
  var tA := (r * u) * W;
  assert tA == (r * alpha * D2) * (u * D1);
  assert tA == (r * alpha * D2) * (alpha * Q);
  var tB := (r * w) * W;
  assert tB == (r * alpha * D1) * (w * D2);
  assert tB == (r * alpha * D1) * Q;
  var tC := k * W;
  assert tC == (k * alpha) * DD;
  assert tC == cH * DD;
  var tD := cH * W;
  assert tD == alpha * (cH * DD);
  assert ((r * u - cH) - (r * w - k)) * W == tA - tD - tB + tC;
  // tA - tB = r alpha Q (alpha D2 - D1) = r alpha Q (alpha - 1) x.
  assert alpha * D2 - D1 == (alpha - 1.0) * x;
  assert tA - tB == (r * alpha * Q) * (alpha * D2 - D1);
  assert tA - tB == (r * alpha * Q) * ((alpha - 1.0) * x);
  assert (r * alpha * Q) * ((alpha - 1.0) * x) == (alpha - 1.0) * (r * alpha * Q * x);
  // tC - tD = -(alpha - 1) cH DD.
  assert tC - tD == -((alpha - 1.0) * (cH * DD));
  assert (alpha - 1.0) * Phi(Q, cH, alpha, r, x)
      == (alpha - 1.0) * (r * alpha * Q * x) - (alpha - 1.0) * (cH * DD);
}

// gain * alpha (alpha Q + x)(Q + x) = (alpha - 1) Phi.
lemma GainTimesDen(Q: real, cH: real, alpha: real, r: real, x: real)
  requires FirmOK(Q, cH, alpha, r) && x > 0.0
  ensures GainF(Q, cH, alpha, r, x) * (alpha * Den(Q, alpha, x))
       == (alpha - 1.0) * Phi(Q, cH, alpha, r, x)
{
  DenPositive(Q, alpha, x);
  var u := alpha * Q / (alpha * Q + x);
  var w := Q / (Q + x);
  var k := cH / alpha;
  DivMul(alpha * Q, alpha * Q + x);
  DivMul(Q, Q + x);
  DivMul(cH, alpha);
  GainPoly(Q, cH, alpha, r, x, u, w, k);
}

// The gain has the sign of Phi.
lemma GainSign(Q: real, cH: real, alpha: real, r: real, x: real)
  requires FirmOK(Q, cH, alpha, r) && x > 0.0
  ensures GainF(Q, cH, alpha, r, x) > 0.0 <==> Phi(Q, cH, alpha, r, x) > 0.0
  ensures GainF(Q, cH, alpha, r, x) >= 0.0 <==> Phi(Q, cH, alpha, r, x) >= 0.0
  ensures GainF(Q, cH, alpha, r, x) == 0.0 <==> Phi(Q, cH, alpha, r, x) == 0.0
{
  GainTimesDen(Q, cH, alpha, r, x);
  DenPositive(Q, alpha, x);
  MulPos(alpha, Den(Q, alpha, x));
  SameSign(GainF(Q, cH, alpha, r, x), alpha * Den(Q, alpha, x), alpha - 1.0,
           Phi(Q, cH, alpha, r, x));
}

// The formula displayed before Proposition 9:
//   g_i(x) = (alpha - 1) [ r Q x / ((alpha Q + x)(Q + x)) - c H / alpha ].
lemma GainDisplayed(Q: real, cH: real, alpha: real, r: real, x: real)
  requires FirmOK(Q, cH, alpha, r) && x > 0.0
  ensures Den(Q, alpha, x) > 0.0
  ensures GainF(Q, cH, alpha, r, x)
       == (alpha - 1.0) * (r * Q * x / Den(Q, alpha, x) - cH / alpha)
{
  DenPositive(Q, alpha, x);
  var DD := Den(Q, alpha, x);
  var W := alpha * DD;
  MulPos(alpha, DD);
  var f := r * Q * x / DD;
  var k := cH / alpha;
  DivMul(r * Q * x, DD);
  DivMul(cH, alpha);
  var rhs := (alpha - 1.0) * (f - k);
  // rhs * W = (alpha - 1)(alpha f DD - k alpha DD) = (alpha - 1) Phi.
  assert (f - k) * W == alpha * (f * DD) - (k * alpha) * DD;
  assert (f - k) * W == Phi(Q, cH, alpha, r, x) by {
    reveal Phi();
    assert alpha * (r * Q * x) == r * alpha * Q * x;
  }
  assert rhs * W == (alpha - 1.0) * ((f - k) * W);
  GainTimesDen(Q, cH, alpha, r, x);
  var g := GainF(Q, cH, alpha, r, x);
  assert (g - rhs) * W == g * W - rhs * W;
  ProductSign(g - rhs, W);
}

// -----------------------------------------------------------------------------
//  The endpoint argument: f(x) = x / ((alpha Q + x)(Q + x)) rises and then
//  falls, so on an interval its minimum is at an endpoint.  Proved without
//  calculus, by comparing two points directly.
// -----------------------------------------------------------------------------

// x Den(y) - y Den(x) = (x - y)(alpha Q^2 - x y).
lemma DenCross(Q: real, alpha: real, x: real, y: real)
  ensures x * Den(Q, alpha, y) - y * Den(Q, alpha, x) == (x - y) * (alpha * Q * Q - x * y)
{
  reveal Den();
  var aQ := alpha * Q;
  assert Den(Q, alpha, y) == aQ * Q + aQ * y + y * Q + y * y;
  assert Den(Q, alpha, x) == aQ * Q + aQ * x + x * Q + x * x;
  assert x * Den(Q, alpha, y) == x * (aQ * Q) + x * (aQ * y) + x * (y * Q) + x * (y * y);
  assert y * Den(Q, alpha, x) == y * (aQ * Q) + y * (aQ * x) + y * (x * Q) + y * (x * x);
  assert x * (aQ * y) == y * (aQ * x);
  assert x * (y * Q) == y * (x * Q);
  assert x * (y * y) - y * (x * x) == -((x - y) * (x * y));
  assert x * (aQ * Q) - y * (aQ * Q) == (x - y) * (aQ * Q);
  assert aQ * Q == alpha * Q * Q;
  assert (x - y) * (alpha * Q * Q - x * y) == (x - y) * (alpha * Q * Q) - (x - y) * (x * y);
}

// "f(x) >= f(y)" in cross-multiplied form.
ghost predicate ShareAtLeast(Q: real, alpha: real, x: real, y: real)
{
  x * Den(Q, alpha, y) >= y * Den(Q, alpha, x)
}

lemma ShareAtLeastFromSign(Q: real, alpha: real, x: real, y: real, p: real, q: real)
  requires p == x - y && q == alpha * Q * Q - x * y
  requires (p >= 0.0 && q >= 0.0) || (p <= 0.0 && q <= 0.0)
  ensures ShareAtLeast(Q, alpha, x, y)
{
  DenCross(Q, alpha, x, y);
  if p >= 0.0 && q >= 0.0 {
    MulNonneg(p, q);
  } else {
    MulNonneg(-p, -q);
    assert (-p) * (-q) == p * q;
  }
}

// If f(x) >= f(y), then py = k y - m Dy >= 0 implies px = k x - m Dx >= 0,
// and likewise with strict signs.
lemma Transfer(k: real, m: real, y: real, x: real, Dy: real, Dx: real, py: real, px: real)
  requires k >= 0.0 && Dy > 0.0 && Dx > 0.0
  requires x * Dy >= y * Dx
  requires py == k * y - m * Dy && px == k * x - m * Dx
  ensures py >= 0.0 ==> px >= 0.0
  ensures py > 0.0 ==> px > 0.0
{
  MulMono(k, y * Dx, x * Dy);
  assert px * Dy == k * (x * Dy) - m * (Dx * Dy);
  assert py * Dx == k * (y * Dx) - m * (Dx * Dy);
  assert px * Dy >= py * Dx;
  ProductSign(py, Dx);
  ProductSign(px, Dy);
}

// Phi(x) = k x - cH Den(x) with k = r alpha Q > 0.
opaque ghost function RevenueSlope(Q: real, alpha: real, r: real): real { r * alpha * Q }

lemma PhiForm(Q: real, cH: real, alpha: real, r: real, x: real)
  ensures Phi(Q, cH, alpha, r, x) == RevenueSlope(Q, alpha, r) * x - cH * Den(Q, alpha, x)
{
  reveal Phi();
  reveal RevenueSlope();
}

lemma RevenueSlopePositive(Q: real, alpha: real, r: real)
  requires Q > 0.0 && alpha > 1.0 && r > 0.0
  ensures RevenueSlope(Q, alpha, r) > 0.0
{
  reveal RevenueSlope();
  MulPos(r, alpha);
  MulPos(r * alpha, Q);
}

lemma PhiTransfer(Q: real, cH: real, alpha: real, r: real, y: real, x: real)
  requires FirmOK(Q, cH, alpha, r) && y > 0.0 && x > 0.0
  requires ShareAtLeast(Q, alpha, x, y)
  ensures Phi(Q, cH, alpha, r, y) >= 0.0 ==> Phi(Q, cH, alpha, r, x) >= 0.0
  ensures Phi(Q, cH, alpha, r, y) > 0.0 ==> Phi(Q, cH, alpha, r, x) > 0.0
{
  DenPositive(Q, alpha, x);
  DenPositive(Q, alpha, y);
  RevenueSlopePositive(Q, alpha, r);
  PhiForm(Q, cH, alpha, r, x);
  PhiForm(Q, cH, alpha, r, y);
  Transfer(RevenueSlope(Q, alpha, r), cH, y, x, Den(Q, alpha, y), Den(Q, alpha, x),
           Phi(Q, cH, alpha, r, y), Phi(Q, cH, alpha, r, x));
}

// For x in [a, b] with b = alpha a: f(x) >= f(a) or f(x) >= f(b).
lemma IntervalCases(Q: real, alpha: real, a: real, b: real, x: real)
  requires Q > 0.0 && alpha > 1.0 && a > 0.0 && b == alpha * a && a <= x <= b
  ensures ShareAtLeast(Q, alpha, x, a) || ShareAtLeast(Q, alpha, x, b)
{
  var q2 := alpha * Q * Q;
  if x * a <= q2 {
    ShareAtLeastFromSign(Q, alpha, x, a, x - a, q2 - x * a);
  } else {
    // x b = alpha (x a) > x a > alpha Q^2.
    MulPos(x, a);
    MulPos(alpha - 1.0, x * a);
    assert x * b == alpha * (x * a);
    assert (alpha - 1.0) * (x * a) == alpha * (x * a) - x * a;
    ShareAtLeastFromSign(Q, alpha, x, b, x - b, q2 - x * b);
  }
}

// The smallest gain on [a, b], b = alpha a, is at an endpoint.
lemma PhiInterval(Q: real, cH: real, alpha: real, r: real, a: real, b: real, x: real)
  requires FirmOK(Q, cH, alpha, r) && a > 0.0 && b == alpha * a && a <= x <= b
  ensures (Phi(Q, cH, alpha, r, a) >= 0.0 && Phi(Q, cH, alpha, r, b) >= 0.0)
          ==> Phi(Q, cH, alpha, r, x) >= 0.0
  ensures (Phi(Q, cH, alpha, r, a) > 0.0 && Phi(Q, cH, alpha, r, b) > 0.0)
          ==> Phi(Q, cH, alpha, r, x) > 0.0
{
  MulPos(alpha, a);
  IntervalCases(Q, alpha, a, b, x);
  if ShareAtLeast(Q, alpha, x, a) {
    PhiTransfer(Q, cH, alpha, r, a, x);
  } else {
    PhiTransfer(Q, cH, alpha, r, b, x);
  }
}

// alpha (a^2 - Q^2) and its sign.
lemma SquareOrder(Q: real, a: real)
  requires Q > 0.0 && a > 0.0
  ensures a >= Q ==> a * a >= Q * Q
  ensures a <= Q ==> a * a <= Q * Q
{
  if a >= Q {
    MulMono(a, Q, a);
    MulMono(Q, Q, a);
    assert a * Q == Q * a;
  }
  if a <= Q {
    MulMono(a, a, Q);
    MulMono(Q, a, Q);
    assert a * Q == Q * a;
  }
}

lemma ExpandedExceeds(alpha: real, a: real)
  requires alpha > 1.0 && a > 0.0
  ensures alpha * a - a > 0.0
{
  MulPos(alpha - 1.0, a);
  assert (alpha - 1.0) * a == alpha * a - a;
}

lemma EndpointProduct(Q: real, alpha: real, a: real)
  ensures alpha * Q * Q - a * (alpha * a) == alpha * (Q * Q - a * a)
{
}

lemma EndpointSigns(Q: real, alpha: real, a: real)
  requires Q > 0.0 && alpha > 1.0 && a > 0.0
  ensures alpha * a - a > 0.0
  ensures a >= Q ==> alpha * Q * Q - a * (alpha * a) <= 0.0
  ensures a <= Q ==> alpha * Q * Q - a * (alpha * a) >= 0.0
{
  ExpandedExceeds(alpha, a);
  SquareOrder(Q, a);
  EndpointProduct(Q, alpha, a);
  var d := Q * Q - a * a;
  if a >= Q { MulNonneg(alpha, -d); assert alpha * (-d) == -(alpha * d); }
  if a <= Q { MulNonneg(alpha, d); }
}

// A firm with at most half the market (rivals' baseline output a >= Q): the
// gain is smallest when all rivals expand (rivals' output b = alpha a).
lemma PhiSmallFirm(Q: real, cH: real, alpha: real, r: real, a: real, b: real)
  requires FirmOK(Q, cH, alpha, r) && a >= Q && b == alpha * a
  ensures Phi(Q, cH, alpha, r, b) >= 0.0 ==> Phi(Q, cH, alpha, r, a) >= 0.0
  ensures Phi(Q, cH, alpha, r, b) > 0.0 ==> Phi(Q, cH, alpha, r, a) > 0.0
{
  MulPos(alpha, a);
  EndpointSigns(Q, alpha, a);
  // f(a) >= f(b).
  ShareAtLeastFromSign(Q, alpha, a, b, a - b, alpha * Q * Q - a * b);
  PhiTransfer(Q, cH, alpha, r, b, a);
}

// A firm with more than half the market (a <= Q): the gain is smallest when
// all rivals restrain.
lemma PhiBigFirm(Q: real, cH: real, alpha: real, r: real, a: real, b: real)
  requires FirmOK(Q, cH, alpha, r) && 0.0 < a <= Q && b == alpha * a
  ensures Phi(Q, cH, alpha, r, a) >= 0.0 ==> Phi(Q, cH, alpha, r, b) >= 0.0
  ensures Phi(Q, cH, alpha, r, a) > 0.0 ==> Phi(Q, cH, alpha, r, b) > 0.0
{
  MulPos(alpha, a);
  EndpointSigns(Q, alpha, a);
  assert b * a == a * b;
  // f(b) >= f(a).
  ShareAtLeastFromSign(Q, alpha, b, a, b - a, alpha * Q * Q - b * a);
  PhiTransfer(Q, cH, alpha, r, a, b);
}

// -----------------------------------------------------------------------------
//  The conditions in terms of the market share sigma = Q / (Q + a).
// -----------------------------------------------------------------------------

// Right-hand side of condition (E):  r alpha sigma (1 - sigma) / (sigma + alpha (1 - sigma)).
ghost function ERhs(alpha: real, r: real, sigma: real): real
  requires sigma + alpha * (1.0 - sigma) != 0.0
{
  r * alpha * sigma * (1.0 - sigma) / (sigma + alpha * (1.0 - sigma))
}

// Right-hand side of the dominance condition of part (iv) for a large firm:
//   r alpha sigma (1 - sigma) / (alpha sigma + 1 - sigma).
ghost function BigRhs(alpha: real, r: real, sigma: real): real
  requires alpha * sigma + 1.0 - sigma != 0.0
{
  r * alpha * sigma * (1.0 - sigma) / (alpha * sigma + 1.0 - sigma)
}

lemma ShareBasics(Q: real, a: real, alpha: real)
  requires Q > 0.0 && a > 0.0 && alpha > 1.0
  ensures var sigma := Q / (Q + a);
          0.0 < sigma < 1.0 && sigma * (Q + a) == Q && (1.0 - sigma) * (Q + a) == a &&
          sigma + alpha * (1.0 - sigma) > 0.0 && alpha * sigma + 1.0 - sigma > 0.0
{
  var S := Q + a;
  var sigma := Q / S;
  DivMul(Q, S);
  ProductSign(sigma, S);
  ProductSign(1.0 - sigma, S);
  assert (1.0 - sigma) * S == S - sigma * S;
  MulPos(alpha, 1.0 - sigma);
  MulPos(alpha, sigma);
}

// sigma <= 1/2  <==>  Q <= a.
lemma ShareHalf(Q: real, a: real)
  requires Q > 0.0 && a > 0.0
  ensures Q / (Q + a) <= 0.5 <==> Q <= a
{
  var S := Q + a;
  var sigma := Q / S;
  DivMul(Q, S);
  ProductSign(0.5 - sigma, S);
  assert (0.5 - sigma) * S == 0.5 * S - Q;
}

// The polynomial identities, with Q = sigma S, rivals' baseline output
// a = (1 - sigma) S and x = alpha a.  The quantities are parameters tied by
// equations (not nested products), so that the solver can match them.
lemma SigmaProducts(Q: real, a: real, sigma: real, S: real, alpha: real, r: real)
  requires Q == sigma * S && a == (1.0 - sigma) * S
  ensures r * alpha * Q * a == (S * S) * (r * alpha * sigma * (1.0 - sigma))
{
  var t := sigma * (1.0 - sigma);
  var S2 := S * S;
  assert Q * a == t * S2 by {
    assert (sigma * S) * ((1.0 - sigma) * S) == (sigma * (1.0 - sigma)) * (S * S);
  }
  assert r * alpha * Q * a == (r * alpha) * (Q * a);
  assert (r * alpha) * (t * S2) == S2 * ((r * alpha) * t);
  assert (r * alpha) * t == r * alpha * sigma * (1.0 - sigma);
}

lemma DenAllC(Q: real, a: real, sigma: real, S: real, alpha: real)
  requires Q == sigma * S && a == (1.0 - sigma) * S
  ensures Den(Q, alpha, a) == (S * S) * (alpha * sigma + 1.0 - sigma)
{
  reveal Den();
  var den := alpha * sigma + 1.0 - sigma;
  assert alpha * Q == (alpha * sigma) * S by {
    assert alpha * (sigma * S) == (alpha * sigma) * S;
  }
  assert alpha * Q + a == S * den by {
    assert S * den == (alpha * sigma) * S + (1.0 - sigma) * S;
  }
  assert Q + a == S by {
    assert sigma * S + (1.0 - sigma) * S == S;
  }
  assert (S * den) * S == (S * S) * den;
}

lemma DenAllD(Q: real, a: real, x: real, sigma: real, S: real, alpha: real)
  requires Q == sigma * S && a == (1.0 - sigma) * S && x == alpha * a
  ensures Den(Q, alpha, x) == (alpha * (S * S)) * (sigma + alpha * (1.0 - sigma))
{
  reveal Den();
  var den := sigma + alpha * (1.0 - sigma);
  assert Q + a == S by {
    assert sigma * S + (1.0 - sigma) * S == S;
  }
  assert alpha * Q + x == alpha * S by {
    assert alpha * Q + alpha * a == alpha * (Q + a);
  }
  assert x == (alpha * (1.0 - sigma)) * S by {
    assert alpha * ((1.0 - sigma) * S) == (alpha * (1.0 - sigma)) * S;
  }
  assert Q + x == S * den by {
    assert S * den == sigma * S + (alpha * (1.0 - sigma)) * S;
  }
  assert (alpha * S) * (S * den) == (alpha * (S * S)) * den;
}

//   Phi(a) = S^2 [ r alpha sigma (1 - sigma) - cH (alpha sigma + 1 - sigma) ].
lemma PhiAllCAt(Q: real, a: real, sigma: real, S: real, cH: real, alpha: real, r: real)
  requires Q == sigma * S && a == (1.0 - sigma) * S
  ensures Phi(Q, cH, alpha, r, a)
       == (S * S) * (r * alpha * sigma * (1.0 - sigma) - cH * (alpha * sigma + 1.0 - sigma))
{
  var num := r * alpha * sigma * (1.0 - sigma);
  var den := alpha * sigma + 1.0 - sigma;
  var S2 := S * S;
  reveal Phi();
  SigmaProducts(Q, a, sigma, S, alpha, r);
  DenAllC(Q, a, sigma, S, alpha);
  assert cH * (S2 * den) == S2 * (cH * den);
  assert S2 * (num - cH * den) == S2 * num - S2 * (cH * den);
}

//   Phi(alpha a) = alpha S^2 [ r alpha sigma (1 - sigma) - cH (sigma + alpha (1 - sigma)) ].
lemma PhiAllDAt(Q: real, a: real, x: real, sigma: real, S: real, cH: real, alpha: real, r: real)
  requires Q == sigma * S && a == (1.0 - sigma) * S && x == alpha * a
  ensures Phi(Q, cH, alpha, r, x)
       == (alpha * (S * S)) * (r * alpha * sigma * (1.0 - sigma)
                               - cH * (sigma + alpha * (1.0 - sigma)))
{
  var num := r * alpha * sigma * (1.0 - sigma);
  var den := sigma + alpha * (1.0 - sigma);
  var W := alpha * (S * S);
  reveal Phi();
  SigmaProducts(Q, a, sigma, S, alpha, r);
  DenAllD(Q, a, x, sigma, S, alpha);
  assert r * alpha * Q * x == alpha * (r * alpha * Q * a);
  assert alpha * ((S * S) * num) == W * num;
  assert cH * (W * den) == W * (cH * den);
  assert W * (num - cH * den) == W * num - W * (cH * den);
}

// Sign transfers through the positive factors S^2 and alpha S^2.  They are
// done one factor at a time: the solver cannot use "S * S > 0" reliably.
lemma SignThroughFactor(S: real, X: real, y: real, phi: real)
  requires S > 0.0 && y == X * S && phi == y * S
  ensures (phi > 0.0 <==> X > 0.0) && (phi >= 0.0 <==> X >= 0.0)
{
  ProductSign(X, S);
  ProductSign(y, S);
}

lemma SignThroughSquare(S: real, X: real, phi: real)
  requires S > 0.0 && phi == (S * S) * X
  ensures (phi > 0.0 <==> X > 0.0) && (phi >= 0.0 <==> X >= 0.0)
{
  var y := X * S;
  assert (S * S) * X == y * S;
  SignThroughFactor(S, X, y, phi);
}

lemma SignThroughScaledSquare(alpha: real, S: real, X: real, phi: real)
  requires alpha > 0.0 && S > 0.0 && phi == (alpha * (S * S)) * X
  ensures (phi > 0.0 <==> X > 0.0) && (phi >= 0.0 <==> X >= 0.0)
{
  var z := (S * S) * X;
  assert (alpha * (S * S)) * X == z * alpha;
  SignThroughSquare(S, X, z);
  ProductSign(z, alpha);
}

// x <= num / den  <==>  num - x den >= 0, for den > 0; and the strict form.
lemma ThresholdGap(x: real, num: real, den: real)
  requires den > 0.0
  ensures (x <= num / den <==> num - x * den >= 0.0) && (x < num / den <==> num - x * den > 0.0)
{
  LeDivIff(x, num, den);
}

lemma ThresholdE(cH: real, alpha: real, r: real, sigma: real, S: real, phi: real)
  requires sigma + alpha * (1.0 - sigma) > 0.0 && alpha > 0.0 && S > 0.0
  requires phi == (alpha * (S * S))
                  * (r * alpha * sigma * (1.0 - sigma) - cH * (sigma + alpha * (1.0 - sigma)))
  ensures (cH <= ERhs(alpha, r, sigma) <==> phi >= 0.0) && (cH < ERhs(alpha, r, sigma) <==> phi > 0.0)
{
  var num := r * alpha * sigma * (1.0 - sigma);
  var den := sigma + alpha * (1.0 - sigma);
  ThresholdGap(cH, num, den);
  SignThroughScaledSquare(alpha, S, num - cH * den, phi);
}

lemma ThresholdBig(cH: real, alpha: real, r: real, sigma: real, S: real, phi: real)
  requires alpha * sigma + 1.0 - sigma > 0.0 && S > 0.0
  requires phi == (S * S)
                  * (r * alpha * sigma * (1.0 - sigma) - cH * (alpha * sigma + 1.0 - sigma))
  ensures (cH <= BigRhs(alpha, r, sigma) <==> phi >= 0.0) && (cH < BigRhs(alpha, r, sigma) <==> phi > 0.0)
{
  var num := r * alpha * sigma * (1.0 - sigma);
  var den := alpha * sigma + 1.0 - sigma;
  ThresholdGap(cH, num, den);
  SignThroughSquare(S, num - cH * den, phi);
}

// Condition (E) is "the gain is non-negative when all rivals expand":
// sigma is the firm's baseline share and b = alpha a the rivals' expanded output.
lemma SigmaFormAllD(Q: real, cH: real, alpha: real, r: real, a: real, b: real, sigma: real)
  requires FirmOK(Q, cH, alpha, r) && a > 0.0 && b == alpha * a && sigma == Q / (Q + a)
  ensures sigma + alpha * (1.0 - sigma) > 0.0
  ensures cH <= ERhs(alpha, r, sigma) <==> Phi(Q, cH, alpha, r, b) >= 0.0
  ensures cH < ERhs(alpha, r, sigma) <==> Phi(Q, cH, alpha, r, b) > 0.0
{
  var S := Q + a;
  ShareBasics(Q, a, alpha);
  PhiAllDAt(Q, a, b, sigma, S, cH, alpha, r);
  ThresholdE(cH, alpha, r, sigma, S, Phi(Q, cH, alpha, r, b));
}

// The large-firm condition of part (iv) is "the gain is positive when all
// rivals restrain".
lemma SigmaFormAllC(Q: real, cH: real, alpha: real, r: real, a: real, sigma: real)
  requires FirmOK(Q, cH, alpha, r) && a > 0.0 && sigma == Q / (Q + a)
  ensures alpha * sigma + 1.0 - sigma > 0.0
  ensures cH < BigRhs(alpha, r, sigma) <==> Phi(Q, cH, alpha, r, a) > 0.0
  ensures cH <= BigRhs(alpha, r, sigma) <==> Phi(Q, cH, alpha, r, a) >= 0.0
{
  var S := Q + a;
  ShareBasics(Q, a, alpha);
  PhiAllCAt(Q, a, sigma, S, cH, alpha, r);
  ThresholdBig(cH, alpha, r, sigma, S, Phi(Q, cH, alpha, r, a));
}
