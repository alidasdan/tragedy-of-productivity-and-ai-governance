// =============================================================================
//  ProductivityCorollary.dfy -- the remaining formal statements of Section 4
//  of the paper.
//
//    Corollary 11   equal output per hour: (E) strict for every firm  <==>
//                   kappa < 1 and the largest share is below
//                   alpha (1 - kappa) / (alpha (1 - kappa) + kappa);
//                   the two illustrative bounds (about 0.86 and 0.27)
//    Temptation ratio in the model (identical firms):
//                   tau = alpha (n - 1) / (kappa (alpha + n - 1)) - 1;
//                   it rises with n toward alpha / kappa - 1;
//                   tau <= psi delta / (1 - delta)  <==>  delta >= tau / (tau + psi);
//                   the example n = 10, alpha = 1.5, kappa = 0.2
//    Output-proportional cost m: the model is the base model with c H_i
//                   replaced by c H_i + alpha m Q_i
//    Section 4.3.4  the gains from universal restraint increase with alpha,
//                   toward c H_i (firm) and beta H_i (workers)
//
//  Run:   dafny verify ProductivityCorollary.dfy
// =============================================================================

include "ProductivityModel.dfy"
include "PublicMonitoring.dfy"

// -----------------------------------------------------------------------------
//  Sums.
// -----------------------------------------------------------------------------

ghost function SumUpTo(v: seq<real>, k: nat): real
  requires k <= |v|
{
  if k == 0 then 0.0 else SumUpTo(v, k - 1) + v[k - 1]
}

ghost function Sum(v: seq<real>): real { SumUpTo(v, |v|) }

// Q_i + Q^C_{-i} is total baseline output.
lemma BaseTotal(M: Market, i: nat, k: nat)
  requires i < |M.Q| && k <= |M.Q|
  ensures BaseUpTo(M, i, k) + (if i < k then M.Q[i] else 0.0) == SumUpTo(M.Q, k)
{
  if k > 0 { BaseTotal(M, i, k - 1); }
}

lemma SumScaled(Q: seq<real>, H: seq<real>, rho: real, k: nat)
  requires |Q| == |H| && k <= |Q|
  requires forall j :: 0 <= j < |Q| ==> Q[j] == rho * H[j]
  ensures SumUpTo(Q, k) == rho * SumUpTo(H, k)
{
  if k > 0 {
    SumScaled(Q, H, rho, k - 1);
    ScaleAdd(rho, SumUpTo(H, k - 1), H[k - 1]);
  }
}

lemma SumPositive(v: seq<real>, k: nat)
  requires 1 <= k <= |v| && forall j :: 0 <= j < |v| ==> v[j] > 0.0
  ensures SumUpTo(v, k) > 0.0
{
  if k > 1 { SumPositive(v, k - 1); }
}

// -----------------------------------------------------------------------------
//  COROLLARY 11 (Equal Output per Hour).
// -----------------------------------------------------------------------------

// All firms have the same output per hour rho.
ghost predicate EqualProductivity(M: Market, rho: real)
{
  rho > 0.0 && |M.H| == |M.Q| && forall j :: 0 <= j < |M.Q| ==> M.Q[j] == rho * M.H[j]
}

// kappa = c sum_j H_j / r: the industry's hourly-cost bill at the old hours,
// as a share of revenue.
ghost function Kappa(M: Market): real
  requires M.r != 0.0
{
  M.c * Sum(M.H) / M.r
}

// The bound on the largest share: alpha (1 - kappa) / (alpha (1 - kappa) + kappa).
// (The denominator is positive whenever 0 < kappa < 1 and alpha > 0; the
// function is made total so that statements need no side condition.)
ghost function ShareBound(alpha: real, kappa: real): real
{
  if alpha * (1.0 - kappa) + kappa == 0.0 then 0.0
  else alpha * (1.0 - kappa) / (alpha * (1.0 - kappa) + kappa)
}

lemma CancelFactor(sigma: real, rho: real, T: real, h: real)
  requires rho > 0.0 && sigma * (rho * T) == rho * h
  ensures sigma * T == h
{
  assert sigma * (rho * T) == (sigma * T) * rho;
  ProductSign(sigma * T - h, rho);
  assert (sigma * T - h) * rho == (sigma * T) * rho - h * rho;
}

// With equal output per hour, a firm's share of output is its share of hours:
// H_i = sigma_i sum_j H_j.
lemma ShareOfHours(M: Market, rho: real, i: nat)
  requires ValidMarket(M) && EqualProductivity(M, rho) && i < |M.Q|
  ensures 0.0 < Sigma(M, i) < 1.0
  ensures Sigma(M, i) * Sum(M.H) == M.H[i]
  ensures Sum(M.H) > 0.0
{
  var n := |M.Q|;
  BasePositive(M, i);
  ShareBasics(M.Q[i], Base(M, i), M.alpha);
  BaseTotal(M, i, n);
  SumScaled(M.Q, M.H, rho, n);
  SumPositive(M.H, n);
  var sigma := Sigma(M, i);
  var T := Sum(M.H);
  assert M.Q[i] + Base(M, i) == rho * T;
  assert sigma * (rho * T) == rho * M.H[i];
  CancelFactor(sigma, rho, T, M.H[i]);
}

// num - cH den = (sigma r) [alpha (1 - sigma) - kappa den], when cH = sigma kappa r.
lemma CorollaryPoly(sigma: real, alpha: real, r: real, kappa: real, cH: real)
  requires cH == sigma * (kappa * r)
  ensures r * alpha * sigma * (1.0 - sigma) - cH * (sigma + alpha * (1.0 - sigma))
       == (sigma * r) * (alpha * (1.0 - sigma) - kappa * (sigma + alpha * (1.0 - sigma)))
{
  var den := sigma + alpha * (1.0 - sigma);
  var w := sigma * r;
  assert r * alpha * sigma * (1.0 - sigma) == w * (alpha * (1.0 - sigma));
  assert cH == w * kappa;
  assert (w * kappa) * den == w * (kappa * den);
  assert w * (alpha * (1.0 - sigma) - kappa * den)
      == w * (alpha * (1.0 - sigma)) - w * (kappa * den);
}

// alpha (1 - sigma) - kappa (sigma + alpha (1 - sigma)) = alpha (1 - kappa)(1 - sigma) - kappa sigma.
lemma CorollaryRearrange(sigma: real, alpha: real, kappa: real)
  ensures alpha * (1.0 - sigma) - kappa * (sigma + alpha * (1.0 - sigma))
       == alpha * (1.0 - kappa) * (1.0 - sigma) - kappa * sigma
{
  var t := alpha * (1.0 - sigma);
  assert kappa * (sigma + t) == kappa * sigma + kappa * t;
  assert alpha * (1.0 - kappa) * (1.0 - sigma) == (1.0 - kappa) * t;
  assert (1.0 - kappa) * t == t - kappa * t;
}

// One firm: strict (E) reads  kappa sigma < alpha (1 - kappa)(1 - sigma).
lemma CorollaryFirm(cH: real, sigma: real, alpha: real, r: real, kappa: real)
  requires alpha > 1.0 && r > 0.0 && 0.0 < sigma < 1.0
  requires cH == sigma * (kappa * r)
  ensures sigma + alpha * (1.0 - sigma) > 0.0
  ensures cH < ERhs(alpha, r, sigma)
     <==> kappa * sigma < alpha * (1.0 - kappa) * (1.0 - sigma)
{
  MulPos(alpha, 1.0 - sigma);
  var num := r * alpha * sigma * (1.0 - sigma);
  var den := sigma + alpha * (1.0 - sigma);
  var X := alpha * (1.0 - sigma) - kappa * den;
  ThresholdGap(cH, num, den);
  CorollaryPoly(sigma, alpha, r, kappa, cH);
  MulPos(sigma, r);
  ProductSign(X, sigma * r);
  assert (sigma * r) * X == X * (sigma * r);
  CorollaryRearrange(sigma, alpha, kappa);
}

// If kappa >= 1 the right-hand side A (1 - sigma), A = alpha (1 - kappa), is not positive.
lemma RhsNotPositive(alpha: real, kappa: real, sigma: real, A: real, rhs: real)
  requires alpha > 0.0 && kappa >= 1.0 && 0.0 < sigma < 1.0
  requires A == alpha * (1.0 - kappa) && rhs == A * (1.0 - sigma)
  ensures rhs <= 0.0
{
  var B := alpha * (kappa - 1.0);
  MulNonneg(alpha, kappa - 1.0);
  assert A == -B;
  MulNonneg(B, 1.0 - sigma);
  assert (-B) * (1.0 - sigma) == -(B * (1.0 - sigma));
}

// For A > 0:  kappa sigma < A (1 - sigma)  <==>  sigma < A / (A + kappa).
lemma BoundEquivalence(sigma: real, kappa: real, A: real, lhs: real, rhs: real)
  requires 0.0 < sigma < 1.0 && kappa > 0.0 && A > 0.0
  requires lhs == kappa * sigma && rhs == A * (1.0 - sigma)
  ensures A + kappa > 0.0
  ensures lhs < rhs <==> sigma < A / (A + kappa)
{
  LeDivIff(sigma, A, A + kappa);
  assert sigma * (A + kappa) == sigma * A + sigma * kappa;
  assert sigma * kappa == kappa * sigma;
  assert A * (1.0 - sigma) == A - A * sigma;
  assert sigma * A == A * sigma;
}

// The inequality in terms of the bound on the share.
lemma CorollaryThreshold(sigma: real, kappa: real, alpha: real)
  requires 0.0 < sigma < 1.0 && kappa > 0.0 && alpha > 1.0
  ensures kappa * sigma < alpha * (1.0 - kappa) * (1.0 - sigma)
     <==> (kappa < 1.0 && sigma < ShareBound(alpha, kappa))
{
  var A := alpha * (1.0 - kappa);
  var lhs := kappa * sigma;
  var rhs := A * (1.0 - sigma);
  MulPos(kappa, sigma);
  if kappa >= 1.0 {
    RhsNotPositive(alpha, kappa, sigma, A, rhs);
  } else {
    MulPos(alpha, 1.0 - kappa);
    BoundEquivalence(sigma, kappa, A, lhs, rhs);
    assert ShareBound(alpha, kappa) == A / (A + kappa);
  }
}

// kappa r = c sum H, and c H_i = sigma_i kappa r.
lemma KappaFacts(M: Market, rho: real, i: nat)
  requires ValidMarket(M) && EqualProductivity(M, rho) && i < |M.Q|
  ensures Kappa(M) > 0.0
  ensures CostBill(M, i) == Sigma(M, i) * (Kappa(M) * M.r)
{
  ShareOfHours(M, rho, i);
  var T := Sum(M.H);
  var cT := M.c * T;
  MulPos(M.c, T);
  DivMul(cT, M.r);
  ProductSign(Kappa(M), M.r);
  assert Kappa(M) * M.r == cT;
  var sigma := Sigma(M, i);
  assert M.c * M.H[i] == M.c * (sigma * T);
  assert M.c * (sigma * T) == sigma * (M.c * T);
}

lemma Corollary11_Firm(M: Market, rho: real, i: nat)
  requires ValidMarket(M) && EqualProductivity(M, rho) && i < |M.Q|
  ensures Kappa(M) > 0.0 && 0.0 < Sigma(M, i) < 1.0
  ensures CondEStrict(M, i)
     <==> (Kappa(M) < 1.0 && Sigma(M, i) < ShareBound(M.alpha, Kappa(M)))
{
  ShareOfHours(M, rho, i);
  KappaFacts(M, rho, i);
  CorollaryFirm(CostBill(M, i), Sigma(M, i), M.alpha, M.r, Kappa(M));
  CorollaryThreshold(Sigma(M, i), Kappa(M), M.alpha);
}

// COROLLARY 11.  m is a largest firm.
lemma Corollary11(M: Market, rho: real, m: nat)
  requires ValidMarket(M) && EqualProductivity(M, rho) && m < |M.Q|
  requires forall i: nat :: i < |M.Q| ==> Sigma(M, i) <= Sigma(M, m)
  ensures AllStrict(M)
     <==> (Kappa(M) < 1.0 && Sigma(M, m) < ShareBound(M.alpha, Kappa(M)))
{
  Corollary11_Firm(M, rho, m);
  if AllStrict(M) {
    assert CondEStrict(M, m);
  }
  if Kappa(M) < 1.0 && Sigma(M, m) < ShareBound(M.alpha, Kappa(M)) {
    forall i: nat | i < |M.Q| ensures CondEStrict(M, i) {
      Corollary11_Firm(M, rho, i);
    }
  }
}

// "With alpha = 1.5 the bound on the largest share is about 0.86 when
// kappa = 0.2 and about 0.27 when kappa = 0.8."
lemma Corollary11_Numbers()
  ensures ShareBound(1.5, 0.2) == 6.0 / 7.0 && 0.855 < 6.0 / 7.0 < 0.865
  ensures ShareBound(1.5, 0.8) == 3.0 / 11.0 && 0.265 < 3.0 / 11.0 < 0.275
{
}

// -----------------------------------------------------------------------------
//  The temptation ratio in the model (identical firms).
// -----------------------------------------------------------------------------

// tau = alpha (N - 1) / (kappa (alpha + N - 1)) - 1.
ghost function TauModel(alpha: real, kappa: real, N: real): real
  requires kappa * (alpha + N - 1.0) != 0.0
{
  alpha * (N - 1.0) / (kappa * (alpha + N - 1.0)) - 1.0
}

lemma DivEq(G: real, v: real, z: real)
  requires v != 0.0 && G == v * z
  ensures G / v == z
{
  DivMul(G, v);
  if v > 0.0 {
    ProductSign(G / v - z, v);
    assert (G / v - z) * v == (G / v) * v - z * v;
  } else {
    ProductSign(G / v - z, -v);
    assert (G / v - z) * (-v) == -((G / v) * v) + z * v;
  }
}

// TauModel in terms of Y with  Y (kappa e) = alpha (N - 1),  e = alpha + N - 1.
lemma TauModelForm(alpha: real, kappa: real, N: real, e: real, Y: real)
  requires e == alpha + N - 1.0 && kappa * e != 0.0
  requires Y * (kappa * e) == alpha * (N - 1.0)
  ensures kappa * (alpha + N - 1.0) != 0.0
  ensures TauModel(alpha, kappa, N) == Y - 1.0
{
  var D := kappa * e;
  assert kappa * (alpha + N - 1.0) == D;
  assert alpha * (N - 1.0) == D * Y;
  DivEq(alpha * (N - 1.0), D, Y);
}

// With x = (N - 1) Q:  r Q x / ((alpha Q + x)(Q + x)) = r (N - 1) / (N e),
// e = alpha + N - 1.
lemma IdenticalShareTerm(Q: real, alpha: real, r: real, N: real, e: real, x: real)
  requires Q > 0.0 && alpha > 1.0 && N >= 2.0 && e == alpha + N - 1.0 && x == (N - 1.0) * Q
  ensures Den(Q, alpha, x) > 0.0 && N * e > 0.0
  ensures r * Q * x / Den(Q, alpha, x) == r * (N - 1.0) / (N * e)
{
  MulPos(N - 1.0, Q);
  DenPositive(Q, alpha, x);
  var w := N * e;
  MulPos(N, e);
  var DD := Den(Q, alpha, x);
  FracCompare(r * Q * x, DD, r * (N - 1.0), w);
  // (r Q x) w = (r (N - 1)) Den, since Den = (e Q)(N Q).
  var u := e * Q;
  var t := N * Q;
  assert DD == u * t by {
    reveal Den();
    assert alpha * Q + x == u by { assert (alpha + (N - 1.0)) * Q == alpha * Q + (N - 1.0) * Q; }
    assert Q + x == t by { assert (1.0 + (N - 1.0)) * Q == Q + (N - 1.0) * Q; }
  }
  var q2 := Q * Q;
  assert u * t == w * q2;
  assert r * Q * x == (r * (N - 1.0)) * q2 by {
    assert Q * x == (N - 1.0) * q2;
    assert r * Q * x == r * (Q * x);
  }
  assert ((r * (N - 1.0)) * q2) * w == (r * (N - 1.0)) * (w * q2);
}

// s = Y k, where s = r (N - 1) / (N e), k = cH / alpha, kappa = cH N / r and
// Y = alpha (N - 1) / (kappa e), e = alpha + N - 1.
lemma TauCore(cH: real, alpha: real, r: real, N: real, e: real,
              s: real, k: real, kappa: real, Y: real)
  requires cH > 0.0 && alpha > 1.0 && r > 0.0 && N >= 2.0 && e > 0.0
  requires s * (N * e) == r * (N - 1.0)
  requires k * alpha == cH
  requires kappa * r == cH * N
  requires Y * (kappa * e) == alpha * (N - 1.0)
  ensures s == Y * k
{
  var z := Y * k;
  var ka := k * alpha;
  var Ne := N * e;
  // (z N e)(k alpha) = (r (N - 1))(k alpha):
  //   Y kappa e = alpha (N - 1); times k r; and kappa r = k alpha N.
  assert kappa * r == ka * N;
  var lhs := (Y * (kappa * e)) * (k * r);
  assert lhs == (alpha * (N - 1.0)) * (k * r);
  assert lhs == (z * e) * (kappa * r);
  assert (z * e) * (ka * N) == (z * Ne) * ka;
  assert (alpha * (N - 1.0)) * (k * r) == (r * (N - 1.0)) * ka;
  // Cancel k alpha = cH > 0.
  var d := z * Ne - r * (N - 1.0);
  assert d * ka == (z * Ne) * ka - (r * (N - 1.0)) * ka;
  ProductSign(d, ka);
  // Cancel N e > 0.
  MulPos(N, e);
  assert (s - z) * Ne == s * Ne - z * Ne;
  ProductSign(s - z, Ne);
}

// G = v (Y - 1), where G = (alpha - 1)(s - k), v = (alpha - 1) k and s = Y k.
lemma TauAssemble(alpha: real, s: real, k: real, Y: real, G: real, v: real)
  requires G == (alpha - 1.0) * (s - k) && v == (alpha - 1.0) * k && s == Y * k
  ensures G == v * (Y - 1.0)
{
  assert s - k == k * (Y - 1.0);
  assert (alpha - 1.0) * (k * (Y - 1.0)) == ((alpha - 1.0) * k) * (Y - 1.0);
}

// cH - cH / alpha = (alpha - 1) k, with k = cH / alpha.
lemma SavingForm(cH: real, alpha: real, k: real, v: real)
  requires alpha > 1.0 && k * alpha == cH && v == cH - k
  ensures v == (alpha - 1.0) * k
{
  assert (alpha - 1.0) * k == k * alpha - k;
}

lemma QuotientTimes(num: real, den: real, q: real)
  requires den != 0.0 && q == num / den
  ensures q * den == num
{
}

// The numbers: with s = r (N - 1) / (N e), k = cH / alpha, e = alpha + N - 1
// and kappa = cH N / r,  (alpha - 1)(s - k) = ((alpha - 1) k) * TauModel.
lemma TauNumbers(cH: real, alpha: real, r: real, N: real, e: real, kappa: real,
                 s: real, k: real)
  requires cH > 0.0 && alpha > 1.0 && r > 0.0 && N >= 2.0
  requires e == alpha + N - 1.0 && kappa == cH * N / r
  requires N * e != 0.0 && s == r * (N - 1.0) / (N * e) && k == cH / alpha
  ensures kappa > 0.0 && kappa * (alpha + N - 1.0) != 0.0
  ensures (alpha - 1.0) * (s - k) == ((alpha - 1.0) * k) * TauModel(alpha, kappa, N)
{
  QuotientTimes(r * (N - 1.0), N * e, s);
  QuotientTimes(cH, alpha, k);
  MulPos(cH, N);
  QuotientTimes(cH * N, r, kappa);
  ProductSign(kappa, r);
  MulPos(kappa, e);
  var D := kappa * e;
  var Y := alpha * (N - 1.0) / D;
  QuotientTimes(alpha * (N - 1.0), D, Y);
  TauCore(cH, alpha, r, N, e, s, k, kappa, Y);
  TauAssemble(alpha, s, k, Y, (alpha - 1.0) * (s - k), (alpha - 1.0) * k);
  TauModelForm(alpha, kappa, N, e, Y);
}

// The formula for the temptation ratio: G is the gain from expanding when all
// N - 1 identical rivals restrain, v the surplus from universal restraint,
// and kappa = cH N / r.
lemma TauFormula(Q: real, cH: real, alpha: real, r: real, N: real, x: real,
                 G: real, v: real, kappa: real)
  requires FirmOK(Q, cH, alpha, r) && cH > 0.0 && N >= 2.0
  requires x == (N - 1.0) * Q
  requires G == GainF(Q, cH, alpha, r, x)
  requires v == cH - cH / alpha
  requires kappa == cH * N / r
  ensures v > 0.0 && kappa > 0.0 && kappa * (alpha + N - 1.0) != 0.0
  ensures G / v == TauModel(alpha, kappa, N)
{
  var e := alpha + N - 1.0;
  MulPos(N - 1.0, Q);
  GainDisplayed(Q, cH, alpha, r, x);
  IdenticalShareTerm(Q, alpha, r, N, e, x);
  var s := r * (N - 1.0) / (N * e);
  var k := cH / alpha;
  assert G == (alpha - 1.0) * (s - k);
  SavingPositive(cH, alpha);
  QuotientTimes(cH, alpha, k);
  SavingForm(cH, alpha, k, v);
  TauNumbers(cH, alpha, r, N, e, kappa, s, k);
  DivEq(G, v, TauModel(alpha, kappa, N));
}

// Holding alpha and kappa fixed, tau rises with the number of firms ...
lemma TauIncreasing(alpha: real, kappa: real, N1: real, N2: real)
  requires alpha > 0.0 && kappa > 0.0 && 1.0 <= N1 < N2
  ensures kappa * (alpha + N1 - 1.0) != 0.0 && kappa * (alpha + N2 - 1.0) != 0.0
  ensures TauModel(alpha, kappa, N1) < TauModel(alpha, kappa, N2)
{
  var e1, e2 := alpha + N1 - 1.0, alpha + N2 - 1.0;
  MulPos(kappa, e1);
  MulPos(kappa, e2);
  var a1, a2 := alpha * (N1 - 1.0), alpha * (N2 - 1.0);
  var Y1, Y2 := a1 / (kappa * e1), a2 / (kappa * e2);
  DivMul(a1, kappa * e1);
  DivMul(a2, kappa * e2);
  TauModelForm(alpha, kappa, N1, e1, Y1);
  TauModelForm(alpha, kappa, N2, e2, Y2);
  FracCompare(a1, kappa * e1, a2, kappa * e2);
  // a2 (kappa e1) - a1 (kappa e2) = alpha kappa alpha (N2 - N1) > 0.
  var ak := alpha * kappa;
  MulPos(alpha, kappa);
  assert a2 * (kappa * e1) == ak * ((N2 - 1.0) * e1);
  assert a1 * (kappa * e2) == ak * ((N1 - 1.0) * e2);
  assert (N2 - 1.0) * e1 - (N1 - 1.0) * e2 == alpha * (N2 - N1);
  MulPos(alpha, N2 - N1);
  MulPos(ak, alpha * (N2 - N1));
  assert ak * ((N2 - 1.0) * e1) - ak * ((N1 - 1.0) * e2)
      == ak * ((N2 - 1.0) * e1 - (N1 - 1.0) * e2);
}

// ... and stays below alpha / kappa - 1 ...
lemma TauBelowLimit(alpha: real, kappa: real, N: real)
  requires alpha > 0.0 && kappa > 0.0 && N >= 1.0
  ensures kappa * (alpha + N - 1.0) != 0.0
  ensures TauModel(alpha, kappa, N) < alpha / kappa - 1.0
{
  var e := alpha + N - 1.0;
  MulPos(kappa, e);
  var a := alpha * (N - 1.0);
  var Y := a / (kappa * e);
  DivMul(a, kappa * e);
  TauModelForm(alpha, kappa, N, e, Y);
  FracCompare(a, kappa * e, alpha, kappa);
  // alpha (kappa e) - alpha (N - 1) kappa = alpha kappa alpha > 0.
  var ak := alpha * kappa;
  MulPos(alpha, kappa);
  MulPos(ak, alpha);
  assert alpha * (kappa * e) == ak * e;
  assert a * kappa == ak * (N - 1.0);
  assert ak * e - ak * (N - 1.0) == ak * alpha;
}

// (Y - (L - eps)) D > 0, where Y D = alpha (N - 1), L kappa = alpha,
// D = kappa e, e = alpha + N - 1 and eps kappa e > alpha^2.
lemma ApproachAlgebra(alpha: real, kappa: real, N: real, e: real, eps: real,
                      Y: real, L: real, D: real)
  requires e == alpha + N - 1.0 && D == kappa * e && D > 0.0
  requires Y * D == alpha * (N - 1.0) && L * kappa == alpha
  requires e * (eps * kappa) > alpha * alpha
  ensures Y > L - eps
{
  assert (L - eps) * D == (L * kappa) * e - eps * (kappa * e);
  assert (L * kappa) * e == alpha * e;
  assert eps * (kappa * e) == e * (eps * kappa);
  assert alpha * (N - 1.0) - alpha * e == -(alpha * alpha);
  assert (Y - (L - eps)) * D == Y * D - (L - eps) * D;
  ProductSign(Y - (L - eps), D);
}

// ... which it approaches: for every eps > 0 some number of firms brings tau
// within eps of alpha / kappa - 1.
lemma TauApproachesLimit(alpha: real, kappa: real, eps: real) returns (n: nat)
  requires alpha > 0.0 && kappa > 0.0 && eps > 0.0
  ensures n >= 2
  ensures kappa * (alpha + (n as real) - 1.0) != 0.0
  ensures TauModel(alpha, kappa, n as real) > alpha / kappa - 1.0 - eps
{
  // Choose n with eps kappa (alpha + n - 1) > alpha^2.
  var ek := eps * kappa;
  MulPos(eps, kappa);
  var a2 := alpha * alpha;
  MulPos(alpha, alpha);
  QuotientNonneg(a2, ek);
  var x := a2 / ek;
  n := x.Floor + 2;
  var N := n as real;
  var e := alpha + N - 1.0;
  assert e > x;
  MulPos(e - x, ek);
  assert (e - x) * ek == e * ek - x * ek;
  assert e * ek > a2;
  MulPos(kappa, e);
  var D := kappa * e;
  var L := alpha / kappa;
  DivMul(alpha, kappa);
  var Y := alpha * (N - 1.0) / D;
  DivMul(alpha * (N - 1.0), D);
  ApproachAlgebra(alpha, kappa, N, e, eps, Y, L, D);
  TauModelForm(alpha, kappa, N, e, Y);
}

// "The trigger arrangement sustains universal restraint exactly when
// tau <= psi delta / (1 - delta), that is, when delta >= tau / (tau + psi)."
lemma DeltaThreshold(tau: real, psi: real, delta: real)
  requires tau > 0.0 && psi > 0.0 && 0.0 <= delta < 1.0
  ensures tau <= psi * delta / (1.0 - delta) <==> delta >= tau / (tau + psi)
{
  LeDivIff(tau, psi * delta, 1.0 - delta);
  var f := tau / (tau + psi);
  DivMul(tau, tau + psi);
  ProductSign(delta - f, tau + psi);
  assert (delta - f) * (tau + psi) == delta * (tau + psi) - tau;
  assert tau * (1.0 - delta) == tau - tau * delta;
  assert delta * (tau + psi) == delta * tau + delta * psi;
  assert tau * delta == delta * tau && psi * delta == delta * psi;
}

// "n = 10, alpha = 1.5 and kappa = 0.2 give tau = 38/7, about 5.43, so that
// even with certain detection the discount factor must be at least 38/45,
// about 0.844."
lemma TauExample()
  ensures TauModel(1.5, 0.2, 10.0) == 38.0 / 7.0
  ensures 5.425 < 38.0 / 7.0 < 5.435
  ensures (38.0 / 7.0) / (38.0 / 7.0 + 1.0) == 38.0 / 45.0
  ensures 0.8435 < 38.0 / 45.0 < 0.8445
{
}

// Identical firms: every firm has output Q0 and hours H0.
ghost predicate IdenticalFirms(M: Market, Q0: real, H0: real)
{
  |M.H| == |M.Q| &&
  (forall j :: 0 <= j < |M.Q| ==> M.Q[j] == Q0) &&
  (forall j :: 0 <= j < |M.H| ==> M.H[j] == H0)
}

lemma IdenticalBase(M: Market, Q0: real, H0: real, i: nat, k: nat)
  requires IdenticalFirms(M, Q0, H0) && i < |M.Q| && k <= |M.Q|
  ensures BaseUpTo(M, i, k) == ((if i < k then k - 1 else k) as real) * Q0
{
  if k > 0 {
    IdenticalBase(M, Q0, H0, i, k - 1);
    var c := (if i < k - 1 then k - 2 else k - 1) as real;
    assert (c + 1.0) * Q0 == c * Q0 + Q0;
  }
}

// In the N-firm game with identical firms, the ratio of the gain from
// expanding alone to the surplus from universal restraint is TauModel, with
// kappa = c n H / r  (CostBill(M, i) is c H).
lemma TauInTheGame(M: Market, Q0: real, H0: real, i: nat, v: real, kappa: real)
  requires ValidMarket(M) && IdenticalFirms(M, Q0, H0) && i < |M.Q|
  requires v == PGame(M)(i, AllC(|M.Q|)) - PGame(M)(i, AllD(|M.Q|))
  requires kappa == CostBill(M, i) * (|M.Q| as real) / M.r
  ensures CostBill(M, i) == M.c * H0
  ensures v > 0.0 && kappa > 0.0 && kappa * (M.alpha + (|M.Q| as real) - 1.0) != 0.0
  ensures GainC(M, i) / v == TauModel(M.alpha, kappa, |M.Q| as real)
{
  var n := |M.Q|;
  var N := n as real;
  IdenticalBase(M, Q0, H0, i, n);
  var x := Base(M, i);
  assert ((n - 1) as real) == N - 1.0;
  assert x == (N - 1.0) * Q0;
  GainAt(M, i, AllC(n));
  ExtremeRivals(M, i);
  FirmSurplus(M, i);
  CostBillPositive(M, i);
  var cH := CostBill(M, i);
  var G := GainC(M, i);
  assert G == GainF(Q0, cH, M.alpha, M.r, x);
  TauFormula(Q0, cH, M.alpha, M.r, N, x, G, v, kappa);
}

// With identical firms no firm has more than half the market, so under strict
// (E) expansion is dominant and the temptation ratio is positive: the
// rearrangement "that is, when delta >= tau / (tau + psi)" applies.
lemma IdenticalFirmsTemptation(M: Market, Q0: real, H0: real, i: nat)
  requires ValidMarket(M) && IdenticalFirms(M, Q0, H0) && i < |M.Q|
  requires CondEStrict(M, i)
  ensures Small(M, i) && GainC(M, i) > 0.0
  ensures PGame(M)(i, AllC(|M.Q|)) > PGame(M)(i, AllD(|M.Q|))
{
  var n := |M.Q|;
  IdenticalBase(M, Q0, H0, i, n);
  var k := (n - 1) as real;
  assert Base(M, i) == k * Q0;
  assert k >= 1.0;
  MulMono(Q0, 1.0, k);
  assert Q0 * k == k * Q0;
  ConditionsAsGains(M, i);
  SmallFirmExtremes(M, i);
  FirmSurplus(M, i);
}

// "Where (E) holds strictly, Proposition 8 applies": the stage game satisfies
// the hypotheses of Proposition 8 (s^D is a Nash equilibrium, v_i > 0), so the
// trigger arrangement is a perfect public equilibrium exactly when
// tau_i <= psi_i delta / (1 - delta) for every firm.
lemma TriggerInTheProductivityGame(M: Market, pi: Profile -> real, psi: seq<real>,
                                   delta: real, lo: real, hi: real)
  requires ValidMarket(M) && AllWeak(M)
  requires RepeatedGameOK(|M.Q|, PGame(M), pi, psi, delta, lo, hi)
  ensures C4(|M.Q|, PGame(M))
  ensures IsPPE(|M.Q|, PGame(M), pi, delta, lo, hi, TriggerProfile(|M.Q|))
     <==> forall i: nat :: i < |M.Q| ==> TauIneq(|M.Q|, PGame(M), i, delta, psi[i])
{
  Prop9_ii(M);
  Prop12(M, 1.0, 0.0);
  Prop8_i_TauForm(|M.Q|, PGame(M), pi, psi, delta, lo, hi);
}

// -----------------------------------------------------------------------------
//  A cost proportional to output.  "With a constant unit cost m >= 0, the
//  equilibrium and dominance conditions of Proposition 9 and the firm's
//  surplus from universal restraint retain their form with c H_i replaced by
//  c H_i + alpha m Q_i."
//
//  The game with the extra cost m per unit of output IS the base game of a
//  market with hourly-cost bills c H_i + alpha m Q_i.
// -----------------------------------------------------------------------------

ghost function PGameWithOutputCost(M: Market, m: real): Game
{
  (i: nat, s: Profile) =>
    if ValidMarket(M) && i < |M.Q| && |s| == |M.Q| then FirmU(M, i, s) - m * Out(M, s, i)
    else 0.0
}

// The market with c' = 1 and H'_i = c H_i + alpha m Q_i, so that c' H'_i is
// the replaced bill.
ghost function ReplacedBills(M: Market, m: real): seq<real>
  requires |M.H| == |M.Q|
  ensures |ReplacedBills(M, m)| == |M.Q|
{
  seq(|M.Q|, j requires 0 <= j < |M.Q| => M.c * M.H[j] + M.alpha * m * M.Q[j])
}

ghost function ReplacedMarket(M: Market, m: real): Market
  requires |M.H| == |M.Q|
{
  Market(M.Q, ReplacedBills(M, m), M.alpha, M.r, 1.0)
}

lemma ReplacedMarketValid(M: Market, m: real)
  requires ValidMarket(M) && m >= 0.0
  ensures ValidMarket(ReplacedMarket(M, m))
  ensures forall i: nat :: i < |M.Q| ==>
            CostBill(ReplacedMarket(M, m), i) == CostBill(M, i) + M.alpha * m * M.Q[i]
{
  var M' := ReplacedMarket(M, m);
  forall j | 0 <= j < |M.Q| ensures M'.H[j] > 0.0 {
    MulPos(M.c, M.H[j]);
    MulNonneg(M.alpha, m);
    MulNonneg(M.alpha * m, M.Q[j]);
  }
}

lemma ReplacedRivals(M: Market, m: real, s: Profile, i: nat, k: nat)
  requires |M.H| == |M.Q| && |s| == |M.Q| && k <= |s|
  ensures RivalsUpTo(ReplacedMarket(M, m), s, i, k) == RivalsUpTo(M, s, i, k)
{
  if k > 0 { ReplacedRivals(M, m, s, i, k - 1); }
}

// (cH + alpha m Q) / alpha = cH / alpha + m Q.
lemma SplitBill(cH: real, alpha: real, m: real, Q: real, extra: real)
  requires alpha > 1.0 && extra == alpha * m * Q
  ensures (cH + extra) / alpha == cH / alpha + m * Q
{
  var k := cH / alpha;
  DivMul(cH, alpha);
  assert (k + m * Q) * alpha == k * alpha + (m * Q) * alpha;
  assert (m * Q) * alpha == alpha * m * Q;
  DivEq(cH + extra, alpha, k + m * Q);
}

lemma OutputCostIsReplacedBill(M: Market, m: real, i: nat, s: Profile)
  requires ValidMarket(M) && m >= 0.0 && i < |M.Q| && |s| == |M.Q|
  ensures PGameWithOutputCost(M, m)(i, s) == PGame(ReplacedMarket(M, m))(i, s)
{
  var M' := ReplacedMarket(M, m);
  ReplacedMarketValid(M, m);
  ReplacedRivals(M, m, s, i, |s|);
  RivalsFacts(M, s, i);
  var x := Rivals(M, s, i);
  assert Rivals(M', s, i) == x;
  var cH := CostBill(M, i);
  var extra := M.alpha * m * M.Q[i];
  assert CostBill(M', i) == cH + extra;
  if s[i] == D {
    assert Out(M, s, i) == M.alpha * M.Q[i];
    assert m * (M.alpha * M.Q[i]) == extra;
  } else {
    SplitBill(cH, M.alpha, m, M.Q[i], extra);
  }
}

// Two games that agree on all profiles have the same expected payoffs, the
// same equilibria and the same gains.
lemma SameExpectedPayoff(n: nat, U: Game, U': Game, i: nat, p: seq<real>, s: Profile)
  requires |p| == n && |s| <= n
  requires forall t: Profile :: |t| == n ==> U(i, t) == U'(i, t)
  ensures EUfrom(n, U, i, p, s) == EUfrom(n, U', i, p, s)
  decreases n - |s|
{
  if |s| < n {
    SameExpectedPayoff(n, U, U', i, p, s + [C]);
    SameExpectedPayoff(n, U, U', i, p, s + [D]);
  }
}

ghost predicate SameGame(n: nat, U: Game, U': Game)
{
  forall i: nat, t: Profile :: i < n && |t| == n ==> U(i, t) == U'(i, t)
}

lemma SameGameSameEquilibria(n: nat, U: Game, U': Game)
  requires SameGame(n, U, U')
  ensures forall p: seq<real> :: IsNash(n, U, p) <==> IsNash(n, U', p)
  ensures UniqueNashAllD(n, U) <==> UniqueNashAllD(n, U')
  ensures forall i: nat :: i < n ==> (GainPositive(n, U, i) <==> GainPositive(n, U', i))
{
  forall p: seq<real> ensures IsNash(n, U, p) <==> IsNash(n, U', p) {
    if IsMixed(n, p) {
      forall i: nat, q: real {:trigger EU(n, U, i, p[i := q])} {:trigger EU(n, U', i, p[i := q])}
        | i < n
        ensures EU(n, U, i, p) == EU(n, U', i, p)
        ensures EU(n, U, i, p[i := q]) == EU(n, U', i, p[i := q])
      {
        SameExpectedPayoff(n, U, U', i, p, []);
        SameExpectedPayoff(n, U, U', i, p[i := q], []);
      }
    }
  }
  forall i: nat, s: Profile | i < n && |s| == n ensures Gain(U, i, s) == Gain(U', i, s) {
    assert U(i, s[i := D]) == U'(i, s[i := D]);
    assert U(i, s[i := C]) == U'(i, s[i := C]);
  }
}

// The statement of the paper: with the unit cost m, the conditions of
// Proposition 9 and the surplus keep their form with the replaced bills.
lemma OutputCost(M: Market, m: real)
  requires ValidMarket(M) && m >= 0.0
  ensures ValidMarket(ReplacedMarket(M, m))
  // equilibrium
  ensures IsNash(|M.Q|, PGameWithOutputCost(M, m), Pure(AllD(|M.Q|)))
     <==> AllWeak(ReplacedMarket(M, m))
  // uniqueness
  ensures UniqueNashAllD(|M.Q|, PGameWithOutputCost(M, m))
     <==> AllStrict(ReplacedMarket(M, m))
  // dominance
  ensures forall i: nat :: i < |M.Q| ==>
            (GainPositive(|M.Q|, PGameWithOutputCost(M, m), i)
             <==> ExpansionDominant(ReplacedMarket(M, m), i))
  // surplus from universal restraint: (alpha - 1)(c H_i + alpha m Q_i) / alpha
  ensures forall i: nat :: i < |M.Q| ==>
            PGameWithOutputCost(M, m)(i, AllC(|M.Q|)) - PGameWithOutputCost(M, m)(i, AllD(|M.Q|))
            == (M.alpha - 1.0) * (CostBill(M, i) + M.alpha * m * M.Q[i]) / M.alpha
{
  var n := |M.Q|;
  var M' := ReplacedMarket(M, m);
  var U, U' := PGameWithOutputCost(M, m), PGame(M');
  ReplacedMarketValid(M, m);
  forall i: nat, t: Profile | i < n && |t| == n ensures U(i, t) == U'(i, t) {
    OutputCostIsReplacedBill(M, m, i, t);
  }
  assert SameGame(n, U, U');
  SameGameSameEquilibria(n, U, U');
  Prop9_ii(M');
  Prop9_iii(M');
  forall i: nat | i < n
    ensures U(i, AllC(n)) - U(i, AllD(n))
         == (M.alpha - 1.0) * (CostBill(M, i) + M.alpha * m * M.Q[i]) / M.alpha
  {
    FirmSurplus(M', i);
    assert U(i, AllC(n)) == U'(i, AllC(n)) && U(i, AllD(n)) == U'(i, AllD(n));
  }
}

// -----------------------------------------------------------------------------
//  Section 4.3.4: the gains from universal restraint increase with the
//  productivity factor, toward c H_i for the firm and beta H_i for workers.
//  Both are of the form  B (1 - 1/alpha)  with B > 0.
// -----------------------------------------------------------------------------

lemma RestraintGainIncreasing(B: real, alpha1: real, alpha2: real)
  requires B > 0.0 && 1.0 < alpha1 < alpha2
  ensures B - B / alpha1 < B - B / alpha2 < B
{
  FracCompare(B, alpha2, B, alpha1);
  MulPos(B, alpha2 - alpha1);
  assert B * alpha2 - B * alpha1 == B * (alpha2 - alpha1);
  PositiveQuotient(B, alpha2);
}

lemma RestraintGainApproaches(B: real, eps: real) returns (alpha: real)
  requires B > 0.0 && eps > 0.0
  ensures alpha > 1.0
  ensures B - B / alpha > B - eps
{
  PositiveQuotient(B, eps);
  alpha := B / eps + 2.0;
  DivMul(B, eps);
  // B / alpha < eps  <==>  B < eps alpha = B + 2 eps.
  LeDivIff(eps, B, alpha);
  var f := B / alpha;
  DivMul(B, alpha);
  assert eps * alpha == (B / eps) * eps + 2.0 * eps;
  ProductSign(eps - f, alpha);
  assert (eps - f) * alpha == eps * alpha - f * alpha;
}

// -----------------------------------------------------------------------------
//  The requirement kappa < 1 in Corollary 11 cannot be dropped.  Two identical
//  firms with Q = H = (1, 1), alpha = 2, r = 2, c = 3 have kappa = 3; the
//  expression alpha (1 - kappa) / (alpha (1 - kappa) + kappa) equals 4, which
//  every share is below, yet (E) fails strictly for both firms.  (Refutes
//  control NC11.)
// -----------------------------------------------------------------------------

ghost function CostlyMarket(): Market
{
  Market([1.0, 1.0], [1.0, 1.0], 2.0, 2.0, 3.0)
}

lemma KappaBelowOneIsNeeded()
  ensures ValidMarket(CostlyMarket()) && EqualProductivity(CostlyMarket(), 1.0)
  ensures Kappa(CostlyMarket()) == 3.0 && ShareBound(2.0, 3.0) == 4.0
  ensures forall i: nat :: i < 2 ==> Sigma(CostlyMarket(), i) < ShareBound(2.0, Kappa(CostlyMarket()))
  ensures !AllStrict(CostlyMarket())
{
  var M := CostlyMarket();
  assert ValidMarket(M);
  assert EqualProductivity(M, 1.0);
  assert SumUpTo(M.H, 0) == 0.0;
  assert SumUpTo(M.H, 1) == 1.0;
  assert SumUpTo(M.H, 2) == 2.0;
  assert Sum(M.H) == 2.0;
  assert Kappa(M) == 3.0;
  forall i: nat | i < 2 ensures Sigma(M, i) < 4.0 && !CondEStrict(M, i) {
    ShareOfHours(M, 1.0, i);
    Corollary11_Firm(M, 1.0, i);
  }
  assert !CondEStrict(M, 0);
}

// Corollary 11 is not vacuous: both outcomes occur.  With Q = H = (1, 1),
// alpha = 2, r = 100, c = 1 (kappa = 1/50, each share 1/2) the condition holds
// and (E) is strict for both firms; CostlyMarket above is a case where it fails.
ghost function CheapMarket(): Market
{
  Market([1.0, 1.0], [1.0, 1.0], 2.0, 100.0, 1.0)
}

lemma Corollary11_HoldsSomewhere()
  ensures ValidMarket(CheapMarket()) && EqualProductivity(CheapMarket(), 1.0)
  ensures Kappa(CheapMarket()) < 1.0
  ensures AllStrict(CheapMarket())
{
  var M := CheapMarket();
  assert ValidMarket(M);
  assert EqualProductivity(M, 1.0);
  assert SumUpTo(M.H, 0) == 0.0;
  assert SumUpTo(M.H, 1) == 1.0;
  assert SumUpTo(M.H, 2) == 2.0;
  assert Kappa(M) == 0.02;
  assert ShareBound(2.0, 0.02) == 1.96 / 1.98;
  forall i: nat | i < 2 ensures Sigma(M, i) == 0.5 {
    assert BaseUpTo(M, i, 0) == 0.0;
    assert BaseUpTo(M, i, 1) == (if i == 0 then 0.0 else 1.0);
    assert BaseUpTo(M, i, 2) == 1.0;
  }
  Corollary11(M, 1.0, 0);
}
