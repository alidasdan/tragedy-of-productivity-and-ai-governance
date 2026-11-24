import Tragedy.OrderedField

/-!
# Concrete Construction of the Real Numbers (`CompleteOrderedField Real`)

Constructs the real numbers `Real` as Cauchy sequences of rationals (`QWrap`,
a zero-overhead wrapper around Lean 4's `Rat` avoiding `OrderedField` vs `Rat`
notation instance diamonds) modulo null-sequence equivalence, and proves
`instance : CompleteOrderedField Real` with zero external dependencies and
zero custom axioms.

This establishes non-vacuity of the `CompleteOrderedField` hypothesis used by
the infinite-horizon repeated-game theorems (Proposition 8) and fifth-root
Tragedy Index theorems (Section 3.6).
-/

namespace Tragedy
open OrderedField

namespace RealConst

/-- Clean wrapper around `Rat` carrying solely the `OrderedField` notation instances. -/
structure QWrap where
  val : Rat

private theorem qwrap_ext {a b : QWrap} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : OrderedField QWrap where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  mul a b := ⟨a.val * b.val⟩
  inv a := ⟨Rat.inv a.val⟩
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  zero_ne_one := fun h => (by decide : (0 : Rat) ≠ 1) (congrArg QWrap.val h)
  add_assoc a b c := qwrap_ext (Rat.add_assoc a.val b.val c.val)
  add_comm a b := qwrap_ext (Rat.add_comm a.val b.val)
  zero_add a := qwrap_ext (Rat.zero_add a.val)
  add_left_neg a := qwrap_ext (by rw [Rat.add_comm]; exact Rat.add_neg_cancel a.val)
  mul_assoc a b c := qwrap_ext (Rat.mul_assoc a.val b.val c.val)
  mul_comm a b := qwrap_ext (Rat.mul_comm a.val b.val)
  one_mul a := qwrap_ext (Rat.one_mul a.val)
  left_distrib a b c := qwrap_ext (Rat.mul_add a.val b.val c.val)
  mul_inv_cancel a ha := qwrap_ext (Rat.mul_inv_cancel a.val (fun h => ha (qwrap_ext h)))
  inv_zero := qwrap_ext Rat.inv_zero
  le_refl a := Rat.le_refl
  le_trans _ _ _ h1 h2 := Rat.le_trans h1 h2
  le_antisymm _ _ h1 h2 := qwrap_ext (Rat.le_antisymm h1 h2)
  le_total _ _ := Rat.le_total
  lt_iff_le_not_le _ _ :=
    ⟨fun h => ⟨Rat.le_of_lt h, fun hba => Rat.not_le.mpr h hba⟩,
     fun ⟨_, hnba⟩ => Rat.not_le.mp hnba⟩
  add_le_add_left a b c h := by
    show c.val + a.val ≤ c.val + b.val
    rw [Rat.add_comm c.val a.val, Rat.add_comm c.val b.val]
    exact Rat.add_le_add_right.mpr h
  mul_nonneg _ _ h1 h2 := Rat.mul_nonneg h1 h2

private theorem absVal_zero' : absVal (0 : QWrap) = 0 := absVal_eq_zero.mpr rfl

private theorem absVal_of_nonpos' {a : QWrap} (h : a ≤ 0) : absVal a = -a := by
  have hnn : (0 : QWrap) ≤ -a := by
    have := neg_le_neg h; rw [neg_zero] at this; exact this
  rw [← absVal_neg, absVal_of_nonneg hnn]

private theorem absVal_sub_tri (a b c : QWrap) : absVal (a - c) ≤ absVal (a - b) + absVal (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    repeat rw [sub_eq_add_neg]
    rw [add_assoc', ← add_assoc' (-b), neg_add, zero_add']
  rw [h]; exact absVal_add _ _

private theorem half_pos {ε : QWrap} (hε : 0 < ε) : (0 : QWrap) < ε / 2 :=
  div_pos hε two_pos

private theorem third_pos {ε : QWrap} (hε : 0 < ε) : (0 : QWrap) < ε / 3 :=
  div_pos hε (ofNat_pos (by decide))

private theorem add_thirds (x : QWrap) : x / 3 + x / 3 + x / 3 = x := by
  have h3 : (3 : QWrap) ≠ 0 := ne_of_gt (ofNat_pos (by decide))
  apply mul_right_cancel h3
  rw [right_distrib, right_distrib, mul_div_cancel h3]
  change x + x + x = x * ofNat 3
  rw [mul_comm' x (ofNat 3)]
  change x + x + x = (1 + 1 + 1) * x
  rw [right_distrib, right_distrib, one_mul']

private theorem max_ge_left (m n : Nat) : m ≤ Nat.max m n := Nat.le_max_left m n
private theorem max_ge_right (m n : Nat) : n ≤ Nat.max m n := Nat.le_max_right m n

/-- A rational sequence `a : Nat → QWrap` is Cauchy. -/
def IsCauchy (a : Nat → QWrap) : Prop :=
  ∀ ε : QWrap, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → absVal (a m - a n) < ε

/-- Bundled rational Cauchy sequence. -/
structure RCauchy where
  seq : Nat → QWrap
  cauchy : IsCauchy seq

/-- Equivalence of Cauchy sequences: their difference converges to `0`. -/
def Equiv (a b : RCauchy) : Prop :=
  ∀ ε : QWrap, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absVal (a.seq n - b.seq n) < ε

theorem equiv_refl (a : RCauchy) : Equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [sub_self, absVal_zero']; exact hε⟩

theorem equiv_symm {a b : RCauchy} (h : Equiv a b) : Equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [absVal_sub_comm]
  exact hN n hn

theorem equiv_trans {a b c : RCauchy} (hab : Equiv a b) (hbc : Equiv b c) : Equiv a c :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := hab (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := hbc (ε / 2) (half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (max_ge_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (max_ge_right N1 N2) hn)
    have htri := absVal_sub_tri (a.seq n) (b.seq n) (c.seq n)
    have hsum : absVal (a.seq n - b.seq n) + absVal (b.seq n - c.seq n) < ε := by
      rw [← add_halves ε]; exact add_lt_add h1 h2
    exact lt_of_le_of_lt htri hsum

instance rcauchySetoid : Setoid RCauchy where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Every Cauchy sequence is bounded in absolute value by some positive rational. -/
theorem cauchy_bounded (a : RCauchy) : ∃ B : QWrap, 0 < B ∧ ∀ n : Nat, absVal (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : QWrap, 0 ≤ M ∧ ∀ j : Nat, j ≤ k → absVal (a.seq j) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨absVal (a.seq 0), absVal_nonneg _, fun j hj => ?_⟩
      have : j = 0 := Nat.le_zero.mp hj
      subst this; exact le_refl' _
    | succ m ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨maxVal M (absVal (a.seq (m + 1))), le_trans' hM0 (le_maxVal_left _ _), fun j hj => ?_⟩
      by_cases hjm : j ≤ m
      · exact le_trans' (hM j hjm) (le_maxVal_left _ _)
      · have : j = m + 1 := by omega
        subst this; exact le_maxVal_right _ _
  obtain ⟨M, hM0, hM⟩ := hfin N
  refine ⟨M + 1, add_pos_of_nonneg_of_pos hM0 zero_lt_one, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have h1 := hM n hn
    have h2 : M ≤ M + 1 := by
      have := add_le_add_left' zero_le_one M; rw [add_zero] at this; exact this
    exact le_trans' h1 h2
  · have hge : N ≤ n := by omega
    have hdiff := le_of_lt (hN n N hge (Nat.le_refl N))
    have hNle := hM N (Nat.le_refl N)
    have htri : absVal (a.seq n) ≤ absVal (a.seq n - a.seq N) + absVal (a.seq N) := by
      have := absVal_add (a.seq n - a.seq N) (a.seq N)
      rw [sub_add_cancel] at this; exact this
    rw [add_comm' M 1]
    exact le_trans' htri (add_le_add hdiff hNle)

/-- Constant rational Cauchy sequence. -/
def ofQ (q : QWrap) : RCauchy where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by dsimp only; rw [sub_self, absVal_zero']; exact hε⟩

/-- Pointwise addition of Cauchy sequences. -/
def cAdd (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    obtain ⟨Na, hNa⟩ := a.cauchy (ε / 2) (half_pos hε)
    obtain ⟨Nb, hNb⟩ := b.cauchy (ε / 2) (half_pos hε)
    refine ⟨Nat.max Na Nb, fun m n hm hn => ?_⟩
    have ha := hNa m n (Nat.le_trans (max_ge_left Na Nb) hm) (Nat.le_trans (max_ge_left Na Nb) hn)
    have hb := hNb m n (Nat.le_trans (max_ge_right Na Nb) hm) (Nat.le_trans (max_ge_right Na Nb) hn)
    have hrew : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      repeat rw [sub_eq_add_neg]
      rw [neg_add_rev]
      exact add_add_add_comm _ _ _ _
    dsimp only; rw [hrew]
    have hsum : absVal (a.seq m - a.seq n) + absVal (b.seq m - b.seq n) < ε := by
      rw [← add_halves ε]; exact add_lt_add ha hb
    exact lt_of_le_of_lt (absVal_add _ _) hsum

/-- Pointwise negation of a Cauchy sequence. -/
def cNeg (a : RCauchy) : RCauchy where
  seq := fun n => -a.seq n
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hrew : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm']
    dsimp only; rw [hrew, absVal_neg]
    exact hN m n hm hn

/-- Pointwise multiplication of Cauchy sequences. -/
def cMul (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
    obtain ⟨Na, hNa⟩ := a.cauchy (ε / (2 * Bb)) (div_pos hε (mul_pos two_pos hBb_pos))
    obtain ⟨Nb, hNb⟩ := b.cauchy (ε / (2 * Ba)) (div_pos hε (mul_pos two_pos hBa_pos))
    refine ⟨Nat.max Na Nb, fun m n hm hn => ?_⟩
    have ha := hNa m n (Nat.le_trans (max_ge_left Na Nb) hm) (Nat.le_trans (max_ge_left Na Nb) hn)
    have hb := hNb m n (Nat.le_trans (max_ge_right Na Nb) hm) (Nat.le_trans (max_ge_right Na Nb) hn)
    have hrew : a.seq m * b.seq m - a.seq n * b.seq n =
        a.seq m * (b.seq m - b.seq n) + (a.seq m - a.seq n) * b.seq n := by
      rw [mul_sub, sub_mul]
      repeat rw [sub_eq_add_neg]
      rw [add_assoc', ← add_assoc' (-(a.seq m * b.seq n)), neg_add, zero_add']
    dsimp only; rw [hrew]
    have h1 : absVal (a.seq m * (b.seq m - b.seq n)) < ε / 2 := by
      rw [absVal_mul]
      have hle : absVal (a.seq m) * absVal (b.seq m - b.seq n) ≤ Ba * absVal (b.seq m - b.seq n) :=
        mul_le_mul_of_nonneg_right (hBa m) (absVal_nonneg _)
      have hlt : Ba * absVal (b.seq m - b.seq n) < Ba * (ε / (2 * Ba)) :=
        mul_lt_mul_of_pos_left hb hBa_pos
      have hsimp : Ba * (ε / (2 * Ba)) = ε / 2 := by
        rw [mul_comm' 2 Ba, ← div_div _ _ _ (ne_of_gt hBa_pos) (ne_of_gt two_pos),
            ← mul_div_assoc, mul_comm' Ba (ε / Ba), mul_div_cancel (ne_of_gt hBa_pos)]
      rw [hsimp] at hlt
      exact lt_of_le_of_lt hle hlt
    have h2 : absVal ((a.seq m - a.seq n) * b.seq n) < ε / 2 := by
      rw [absVal_mul]
      have hle : absVal (a.seq m - a.seq n) * absVal (b.seq n) ≤ absVal (a.seq m - a.seq n) * Bb :=
        mul_le_mul_of_nonneg_left (hBb n) (absVal_nonneg _)
      have hlt : absVal (a.seq m - a.seq n) * Bb < (ε / (2 * Bb)) * Bb :=
        mul_lt_mul_of_pos_right ha hBb_pos
      have hsimp : (ε / (2 * Bb)) * Bb = ε / 2 := by
        rw [mul_comm' 2 Bb, ← div_div _ _ _ (ne_of_gt hBb_pos) (ne_of_gt two_pos),
            div_mul_eq_mul_div, mul_div_cancel (ne_of_gt hBb_pos)]
      rw [hsimp] at hlt
      exact lt_of_le_of_lt hle hlt
    have hsum : absVal (a.seq m * (b.seq m - b.seq n)) +
        absVal ((a.seq m - a.seq n) * b.seq n) < ε := by
      rw [← add_halves ε]; exact add_lt_add h1 h2
    exact lt_of_le_of_lt (absVal_add _ _) hsum

/-- A Cauchy sequence not equivalent to `0` is eventually bounded away from `0`. -/
theorem bounded_away_from_zero {a : RCauchy} (hne : ¬ Equiv a (ofQ 0)) :
    ∃ (c : QWrap) (N : Nat), 0 < c ∧ ∀ n : Nat, N ≤ n → c ≤ absVal (a.seq n) := by
  have hex : ∃ ε : QWrap, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ absVal (a.seq n - 0) < ε := by
    apply Classical.byContradiction; intro h
    apply hne; intro ε hε
    apply Classical.byContradiction; intro hN
    apply h; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hn
    apply hN; refine ⟨N, fun n hle => ?_⟩
    apply Classical.byContradiction; intro hlt
    exact hn ⟨n, hle, hlt⟩
  obtain ⟨ε, hε, hinf⟩ := hex
  obtain ⟨N0, hN0⟩ := a.cauchy (ε / 2) (half_pos hε)
  obtain ⟨n0, hn0_ge, hn0_big⟩ := hinf N0
  rw [sub_zero] at hn0_big
  have hn0_ge_ε : ε ≤ absVal (a.seq n0) := not_lt_iff_le.mp hn0_big
  refine ⟨ε / 2, N0, half_pos hε, fun n hn => ?_⟩
  have hdiff : absVal (a.seq n0 - a.seq n) < ε / 2 := hN0 n0 n hn0_ge hn
  have htri : absVal (a.seq n0) ≤ absVal (a.seq n0 - a.seq n) + absVal (a.seq n) := by
    have := absVal_add (a.seq n0 - a.seq n) (a.seq n)
    rw [sub_add_cancel] at this; exact this
  have h1 : ε ≤ absVal (a.seq n0 - a.seq n) + absVal (a.seq n) := le_trans' hn0_ge_ε htri
  have h2 : ε / 2 + ε / 2 ≤ ε / 2 + absVal (a.seq n) := by
    rw [add_halves ε]
    exact le_trans' h1 (add_le_add_right (le_of_lt hdiff) _)
  exact le_of_add_le_add_left h2

/-- Helper constructing the inverse Cauchy sequence from an explicit lower bound. -/
def cInvAux (a : RCauchy) (c : QWrap) (N0 : Nat) (hcpos : 0 < c)
    (hN0 : ∀ n : Nat, N0 ≤ n → c ≤ absVal (a.seq n)) : RCauchy where
  seq := fun n => if n < N0 then 0 else OrderedField.inv (a.seq n)
  cauchy := fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * (c * c)) (mul_pos hε (mul_pos hcpos hcpos))
    refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : ¬ m < N0 := Nat.not_lt.mpr (Nat.le_trans (max_ge_left N0 N1) hm)
    have hn0 : ¬ n < N0 := Nat.not_lt.mpr (Nat.le_trans (max_ge_left N0 N1) hn)
    dsimp only; simp only [hm0, hn0, ↓reduceIte]
    have hcm : c ≤ absVal (a.seq m) := hN0 m (Nat.le_trans (max_ge_left N0 N1) hm)
    have hcn : c ≤ absVal (a.seq n) := hN0 n (Nat.le_trans (max_ge_left N0 N1) hn)
    have hm_pos : 0 < absVal (a.seq m) := lt_of_lt_of_le hcpos hcm
    have hn_pos : 0 < absVal (a.seq n) := lt_of_lt_of_le hcpos hcn
    have ham_ne : a.seq m ≠ 0 := fun h0 => by rw [h0, absVal_zero'] at hm_pos; exact lt_irrefl 0 hm_pos
    have han_ne : a.seq n ≠ 0 := fun h0 => by rw [h0, absVal_zero'] at hn_pos; exact lt_irrefl 0 hn_pos
    have hdiff_eq : OrderedField.inv (a.seq m) - OrderedField.inv (a.seq n) =
        (a.seq n - a.seq m) / (a.seq m * a.seq n) := by
      have hi1 : OrderedField.inv (a.seq m) = 1 / a.seq m := by rw [div_eq_mul_inv, one_mul']
      have hi2 : OrderedField.inv (a.seq n) = 1 / a.seq n := by rw [div_eq_mul_inv, one_mul']
      rw [hi1, hi2, div_sub_div ham_ne han_ne, one_mul', one_mul']
    rw [hdiff_eq]
    have hprod_ne : a.seq m * a.seq n ≠ 0 := mul_ne_zero ham_ne han_ne
    have habs_div : absVal ((a.seq n - a.seq m) / (a.seq m * a.seq n)) =
        absVal (a.seq n - a.seq m) / absVal (a.seq m * a.seq n) := by
      have hp_pos : 0 < absVal (a.seq m * a.seq n) := by rw [absVal_mul]; exact mul_pos hm_pos hn_pos
      apply mul_right_cancel (ne_of_gt hp_pos)
      rw [← absVal_mul, mul_div_cancel hprod_ne, mul_div_cancel (ne_of_gt hp_pos)]
    rw [habs_div, absVal_mul, div_lt_iff (mul_pos hm_pos hn_pos)]
    have hcc : c * c ≤ absVal (a.seq m) * absVal (a.seq n) :=
      le_trans' (mul_le_mul_of_nonneg_left hcn (le_of_lt hcpos))
        (mul_le_mul_of_nonneg_right hcm (le_of_lt hn_pos))
    have hmn := hN1 n m (Nat.le_trans (max_ge_right N0 N1) hn) (Nat.le_trans (max_ge_right N0 N1) hm)
    exact lt_of_lt_of_le hmn (mul_le_mul_of_nonneg_left hcc (le_of_lt hε))

/-- Inverse of a Cauchy sequence (returns `ofQ 0` if equivalent to `0`). -/
noncomputable def cInv (a : RCauchy) : RCauchy :=
  letI := Classical.propDecidable
  if h : Equiv a (ofQ 0) then ofQ 0
  else
    let c := Classical.choose (bounded_away_from_zero h)
    let hc := Classical.choose_spec (bounded_away_from_zero h)
    let N0 := Classical.choose hc
    let hN0 := Classical.choose_spec hc
    cInvAux a c N0 hN0.1 hN0.2

/-- Order on Cauchy sequences: `a ≤ b` iff for all `ε > 0` eventually `a n ≤ b n + ε`. -/
def cLe (a b : RCauchy) : Prop :=
  ∀ ε : QWrap, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem cAdd_congr {a1 a2 b1 b2 : RCauchy} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (cAdd a1 b1) (cAdd a2 b2) := fun ε hε => by
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (max_ge_left Na Nb) hn)
  have h2 := hNb n (Nat.le_trans (max_ge_right Na Nb) hn)
  have hrew : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    repeat rw [sub_eq_add_neg]
    rw [neg_add_rev]
    exact add_add_add_comm _ _ _ _
  show absVal ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
  rw [hrew]
  have hsum : absVal (a1.seq n - a2.seq n) + absVal (b1.seq n - b2.seq n) < ε := by
    rw [← add_halves ε]; exact add_lt_add h1 h2
  exact lt_of_le_of_lt (absVal_add _ _) hsum

theorem cNeg_congr {a1 a2 : RCauchy} (ha : Equiv a1 a2) : Equiv (cNeg a1) (cNeg a2) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  show absVal (-a1.seq n - -a2.seq n) < ε
  have hrew : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm']
  rw [hrew, absVal_neg]
  exact hN n hn

theorem cMul_congr {a1 a2 b1 b2 : RCauchy} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (cMul a1 b1) (cMul a2 b2) := fun ε hε => by
  obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a1
  obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b2
  obtain ⟨Na, hNa⟩ := ha (ε / (2 * Bb)) (div_pos hε (mul_pos two_pos hBb_pos))
  obtain ⟨Nb, hNb⟩ := hb (ε / (2 * Ba)) (div_pos hε (mul_pos two_pos hBa_pos))
  refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (max_ge_left Na Nb) hn)
  have h2 := hNb n (Nat.le_trans (max_ge_right Na Nb) hn)
  show absVal (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have hrew : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      a1.seq n * (b1.seq n - b2.seq n) + (a1.seq n - a2.seq n) * b2.seq n := by
    rw [mul_sub, sub_mul]
    repeat rw [sub_eq_add_neg]
    rw [add_assoc', ← add_assoc' (-(a1.seq n * b2.seq n)), neg_add, zero_add']
  rw [hrew]
  have hp1 : absVal (a1.seq n * (b1.seq n - b2.seq n)) < ε / 2 := by
    rw [absVal_mul]
    have hle := mul_le_mul_of_nonneg_right (hBa n) (absVal_nonneg (b1.seq n - b2.seq n))
    have hlt := mul_lt_mul_of_pos_left h2 hBa_pos
    have hsimp : Ba * (ε / (2 * Ba)) = ε / 2 := by
      rw [mul_comm' 2 Ba, ← div_div _ _ _ (ne_of_gt hBa_pos) (ne_of_gt two_pos),
          ← mul_div_assoc, mul_comm' Ba (ε / Ba), mul_div_cancel (ne_of_gt hBa_pos)]
    rw [hsimp] at hlt; exact lt_of_le_of_lt hle hlt
  have hp2 : absVal ((a1.seq n - a2.seq n) * b2.seq n) < ε / 2 := by
    rw [absVal_mul]
    have hle := mul_le_mul_of_nonneg_left (hBb n) (absVal_nonneg (a1.seq n - a2.seq n))
    have hlt := mul_lt_mul_of_pos_right h1 hBb_pos
    have hsimp : (ε / (2 * Bb)) * Bb = ε / 2 := by
      rw [mul_comm' 2 Bb, ← div_div _ _ _ (ne_of_gt hBb_pos) (ne_of_gt two_pos),
          div_mul_eq_mul_div, mul_div_cancel (ne_of_gt hBb_pos)]
    rw [hsimp] at hlt; exact lt_of_le_of_lt hle hlt
  have hsum : absVal (a1.seq n * (b1.seq n - b2.seq n)) +
      absVal ((a1.seq n - a2.seq n) * b2.seq n) < ε := by
    rw [← add_halves ε]; exact add_lt_add hp1 hp2
  exact lt_of_le_of_lt (absVal_add _ _) hsum

theorem cMul_cInvAux {a : RCauchy} {c : QWrap} {N0 : Nat} (hc : 0 < c)
    (hN0 : ∀ n : Nat, N0 ≤ n → c ≤ absVal (a.seq n)) :
    Equiv (cMul a (cInvAux a c N0 hc hN0)) (ofQ 1) := by
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  have hnotlt : ¬ n < N0 := Nat.not_lt.mpr hn
  simp only [cMul, cInvAux, ofQ, hnotlt, ↓reduceIte]
  have hpos : 0 < absVal (a.seq n) := lt_of_lt_of_le hc (hN0 n hn)
  have hane : a.seq n ≠ 0 := fun h0 => by rw [h0, absVal_zero'] at hpos; exact lt_irrefl 0 hpos
  rw [mul_inv_cancel' hane, sub_self, absVal_zero']
  exact hε

theorem cMul_cInv {a : RCauchy} (hne : ¬ Equiv a (ofQ 0)) :
    Equiv (cMul a (cInv a)) (ofQ 1) := by
  unfold cInv
  simp only [hne, ↓reduceDIte]
  exact cMul_cInvAux _ _

theorem cInv_congr {a b : RCauchy} (hab : Equiv a b) : Equiv (cInv a) (cInv b) := by
  by_cases ha0 : Equiv a (ofQ 0)
  · have hb0 : Equiv b (ofQ 0) := equiv_trans (equiv_symm hab) ha0
    unfold cInv; simp only [ha0, hb0, ↓reduceDIte]; exact equiv_refl _
  · have hb0 : ¬ Equiv b (ofQ 0) := fun hb => ha0 (equiv_trans hab hb)
    have h1 : Equiv (cInv a) (cMul (cInv a) (ofQ 1)) := fun ε hε =>
      ⟨0, fun n _ => by change absVal ((cInv a).seq n - (cInv a).seq n * 1) < ε; rw [mul_one, sub_self, absVal_zero']; exact hε⟩
    have h2 : Equiv (cMul (cInv a) (ofQ 1)) (cMul (cInv a) (cMul b (cInv b))) :=
      cMul_congr (equiv_refl _) (equiv_symm (cMul_cInv hb0))
    have h3 : Equiv (cMul (cInv a) (cMul b (cInv b))) (cMul (cMul a (cInv a)) (cInv b)) :=
      equiv_trans
        (fun ε hε => ⟨0, fun n _ => by
          change absVal ((cInv a).seq n * (b.seq n * (cInv b).seq n) -
            (b.seq n * (cInv a).seq n) * (cInv b).seq n) < ε
          rw [← mul_assoc', mul_comm' ((cInv a).seq n) (b.seq n), sub_self, absVal_zero']; exact hε⟩)
        (cMul_congr (cMul_congr (equiv_symm hab) (equiv_refl _)) (equiv_refl _))
    have h4 : Equiv (cMul (cMul a (cInv a)) (cInv b)) (cInv b) :=
      equiv_trans (cMul_congr (cMul_cInv ha0) (equiv_refl _))
        (fun ε hε => ⟨0, fun n _ => by
          change absVal (1 * (cInv b).seq n - (cInv b).seq n) < ε
          rw [one_mul', sub_self, absVal_zero']; exact hε⟩)
    exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

theorem cLe_congr {a1 a2 b1 b2 : RCauchy} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    cLe a1 b1 ↔ cLe a2 b2 := by
  have dir : ∀ {x1 x2 y1 y2 : RCauchy}, Equiv x1 x2 → Equiv y1 y2 → cLe x1 y1 → cLe x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle ε hε
    obtain ⟨N1, hN1⟩ := hx (ε / 3) (third_pos hε)
    obtain ⟨N2, hN2⟩ := hy (ε / 3) (third_pos hε)
    obtain ⟨N3, hN3⟩ := hle (ε / 3) (third_pos hε)
    refine ⟨Nat.max (Nat.max N1 N2) N3, fun n hn => ?_⟩
    have h1 := le_of_lt (hN1 n (Nat.le_trans (Nat.le_trans (max_ge_left N1 N2) (max_ge_left _ N3)) hn))
    have h2 := le_of_lt (hN2 n (Nat.le_trans (Nat.le_trans (max_ge_right N1 N2) (max_ge_left _ N3)) hn))
    have h3 := hN3 n (Nat.le_trans (max_ge_right _ N3) hn)
    have hx21 : x2.seq n ≤ x1.seq n + ε / 3 := by
      have := (absVal_le_iff.mp h1).1
      have hneg := neg_le_neg this
      rw [neg_sub, neg_neg] at hneg
      have := add_le_add_right hneg (x1.seq n)
      rw [sub_add_cancel, add_comm' (ε / 3)] at this; exact this
    have hy12 : y1.seq n ≤ y2.seq n + ε / 3 := by
      have := (absVal_le_iff.mp h2).2
      have := add_le_add_right this (y2.seq n)
      rw [sub_add_cancel, add_comm' (ε / 3)] at this; exact this
    calc
      x2.seq n ≤ x1.seq n + ε / 3 := hx21
      _ ≤ (y1.seq n + ε / 3) + ε / 3 := add_le_add_right h3 _
      _ ≤ ((y2.seq n + ε / 3) + ε / 3) + ε / 3 := add_le_add_right (add_le_add_right hy12 _) _
      _ = y2.seq n + (ε / 3 + ε / 3 + ε / 3) := by rw [add_assoc', add_assoc', ← add_assoc' (ε / 3)]
      _ = y2.seq n + ε := by rw [add_thirds]
  exact ⟨dir ha hb, dir (equiv_symm ha) (equiv_symm hb)⟩

end RealConst

/-- The real numbers constructed as Cauchy sequences of rationals modulo equivalence. -/
def Real : Type := Quotient RealConst.rcauchySetoid

namespace Real
open RealConst

def mk (a : RCauchy) : Real := Quotient.mk rcauchySetoid a
def ofQ (q : QWrap) : Real := mk (RealConst.ofQ q)

def zero : Real := ofQ 0
def one : Real := ofQ 1

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => mk (cAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (cAdd_congr ha hb))

def neg : Real → Real :=
  Quotient.lift (fun a => mk (cNeg a)) (fun _ _ ha => Quotient.sound (cNeg_congr ha))

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => mk (cMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (cMul_congr ha hb))

noncomputable def inv : Real → Real :=
  Quotient.lift (fun a => mk (cInv a)) (fun _ _ ha => Quotient.sound (cInv_congr ha))

def le : Real → Real → Prop :=
  Quotient.lift₂ cLe (fun _ _ _ _ ha hb => propext (cLe_congr ha hb))

def lt (x y : Real) : Prop := le x y ∧ ¬ le y x

private theorem eq_of_pointwise {a b : RCauchy} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b :=
  Quotient.sound (fun ε hε => ⟨0, fun n _ => by rw [h n, sub_self, absVal_zero']; exact hε⟩)

theorem zero_ne_one : zero ≠ one := by
  intro h
  have heq : Equiv (RealConst.ofQ 0) (RealConst.ofQ 1) := Quotient.exact h
  obtain ⟨N, hN⟩ := heq (1 / 2) (div_pos zero_lt_one two_pos)
  have h1 := hN N (Nat.le_refl N)
  change absVal ((0 : QWrap) - 1) < 1 / 2 at h1
  have habs : absVal ((0 : QWrap) - 1) = 1 := by
    rw [sub_eq_add_neg, zero_add', absVal_neg, absVal_of_nonneg zero_le_one]
  rw [habs] at h1
  have hlt : (1 / 2 : QWrap) < 1 := by
    rw [div_lt_iff two_pos, one_mul', two_eq_one_add_one]
    have := add_lt_add_left zero_lt_one (1 : QWrap); rw [add_zero] at this; exact this
  exact not_le_of_lt (lt_trans h1 hlt) (le_refl' 1)

theorem add_assoc (x y z : Real) : add (add x y) z = add x (add y z) :=
  Quotient.inductionOn₃ x y z (fun a b c => eq_of_pointwise (fun n => OrderedField.add_assoc (a.seq n) (b.seq n) (c.seq n)))

theorem add_comm (x y : Real) : add x y = add y x :=
  Quotient.inductionOn₂ x y (fun a b => eq_of_pointwise (fun n => OrderedField.add_comm (a.seq n) (b.seq n)))

theorem zero_add (x : Real) : add zero x = x :=
  Quotient.inductionOn x (fun a => eq_of_pointwise (fun n => OrderedField.zero_add (a.seq n)))

theorem add_left_neg (x : Real) : add (neg x) x = zero :=
  Quotient.inductionOn x (fun a => eq_of_pointwise (fun n => OrderedField.add_left_neg (a.seq n)))

theorem mul_assoc (x y z : Real) : mul (mul x y) z = mul x (mul y z) :=
  Quotient.inductionOn₃ x y z (fun a b c => eq_of_pointwise (fun n => OrderedField.mul_assoc (a.seq n) (b.seq n) (c.seq n)))

theorem mul_comm (x y : Real) : mul x y = mul y x :=
  Quotient.inductionOn₂ x y (fun a b => eq_of_pointwise (fun n => OrderedField.mul_comm (a.seq n) (b.seq n)))

theorem one_mul (x : Real) : mul one x = x :=
  Quotient.inductionOn x (fun a => eq_of_pointwise (fun n => OrderedField.one_mul (a.seq n)))

theorem left_distrib (x y z : Real) : mul x (add y z) = add (mul x y) (mul x z) :=
  Quotient.inductionOn₃ x y z (fun a b c => eq_of_pointwise (fun n => OrderedField.left_distrib (a.seq n) (b.seq n) (c.seq n)))

theorem mul_inv_cancel (x : Real) (hx : x ≠ zero) : mul x (inv x) = one :=
  Quotient.inductionOn x (fun a ha => by
    have hne : ¬ Equiv a (RealConst.ofQ 0) := fun h => ha (Quotient.sound h)
    exact Quotient.sound (cMul_cInv hne)) hx

theorem inv_zero : inv zero = zero := by
  apply Quotient.sound
  unfold cInv
  have h0 : Equiv (RealConst.ofQ 0) (RealConst.ofQ 0) := equiv_refl _
  simp only [h0, ↓reduceDIte]
  exact equiv_refl _

theorem le_refl (x : Real) : le x x :=
  Quotient.inductionOn x (fun a ε hε => ⟨0, fun n _ => by
    have := add_le_add_left' (le_of_lt hε) (a.seq n); rw [add_zero] at this; exact this⟩)

theorem le_trans (x y z : Real) : le x y → le y z → le x z :=
  Quotient.inductionOn₃ x y z (fun a b c hab hbc ε hε => by
    obtain ⟨N1, hN1⟩ := hab (ε / 2) (div_pos hε two_pos)
    obtain ⟨N2, hN2⟩ := hbc (ε / 2) (div_pos hε two_pos)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    calc
      a.seq n ≤ b.seq n + ε / 2 := h1
      _ ≤ (c.seq n + ε / 2) + ε / 2 := add_le_add_right h2 _
      _ = c.seq n + (ε / 2 + ε / 2) := add_assoc' _ _ _
      _ = c.seq n + ε := by rw [add_halves])

theorem le_antisymm (x y : Real) : le x y → le y x → x = y :=
  Quotient.inductionOn₂ x y (fun a b hab hba => Quotient.sound (fun ε hε => by
    obtain ⟨N1, hN1⟩ := hab (ε / 2) (div_pos hε two_pos)
    obtain ⟨N2, hN2⟩ := hba (ε / 2) (div_pos hε two_pos)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hle1 : a.seq n - b.seq n ≤ ε / 2 := by
      have := add_le_add_right h1 (-b.seq n)
      rw [add_comm' (b.seq n), add_assoc', add_neg, add_zero, ← sub_eq_add_neg] at this; exact this
    have hle2 : -(ε / 2) ≤ a.seq n - b.seq n := by
      have := add_le_add_right h2 (-a.seq n)
      rw [add_comm' (a.seq n), add_assoc', add_neg, add_zero, ← sub_eq_add_neg] at this
      have hneg := neg_le_neg this
      rw [neg_sub] at hneg; exact hneg
    exact lt_of_le_of_lt (absVal_le_iff.mpr ⟨hle2, hle1⟩) (by
      have := add_lt_add_left (div_pos hε two_pos) (ε / 2)
      rw [add_zero, add_halves] at this; exact this)))

theorem le_total (x y : Real) : le x y ∨ le y x :=
  Quotient.inductionOn₂ x y (fun a b => by
    by_cases hab : cLe a b
    · exact Or.inl hab
    · right
      have hex : ∃ δ : QWrap, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + δ < a.seq n := by
        apply Classical.byContradiction; intro h
        apply hab; intro δ hδ
        apply Classical.byContradiction; intro hN
        apply h; refine ⟨δ, hδ, fun N => ?_⟩
        apply Classical.byContradiction; intro hn
        apply hN; refine ⟨N, fun n hle => ?_⟩
        apply Classical.byContradiction; intro hlt
        exact hn ⟨n, hle, lt_of_not_le hlt⟩
      obtain ⟨δ, hδ, hinf⟩ := hex
      obtain ⟨Na, hNa⟩ := a.cauchy (δ / 3) (div_pos hδ (ofNat_pos (by decide)))
      obtain ⟨Nb, hNb⟩ := b.cauchy (δ / 3) (div_pos hδ (ofNat_pos (by decide)))
      obtain ⟨n0, hn0_ge, hn0_lt⟩ := hinf (Nat.max Na Nb)
      intro ε hε
      refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
      have ha_diff := le_of_lt (hNa n0 n (Nat.le_trans (Nat.le_max_left Na Nb) hn0_ge)
        (Nat.le_trans (Nat.le_max_left Na Nb) hn))
      have hb_diff := le_of_lt (hNb n n0 (Nat.le_trans (Nat.le_max_right Na Nb) hn)
        (Nat.le_trans (Nat.le_max_right Na Nb) hn0_ge))
      have ha_le : a.seq n0 ≤ a.seq n + δ / 3 := by
        have := (absVal_le_iff.mp ha_diff).2
        have := add_le_add_right this (a.seq n)
        rw [sub_add_cancel, add_comm' (δ / 3)] at this; exact this
      have hb_le : b.seq n ≤ b.seq n0 + δ / 3 := by
        have := (absVal_le_iff.mp hb_diff).2
        have := add_le_add_right this (b.seq n0)
        rw [sub_add_cancel, add_comm' (δ / 3)] at this; exact this
      have hba : b.seq n ≤ a.seq n := by
        have hstep1 : b.seq n + (δ / 3 + δ / 3) ≤ b.seq n0 + δ := by
          have := add_le_add_right hb_le (δ / 3 + δ / 3)
          have h3 : δ / 3 + (δ / 3 + δ / 3) = δ := by
            rw [← add_assoc']; exact add_thirds δ
          rw [add_assoc', h3] at this; exact this
        have hstep2 : b.seq n + (δ / 3 + δ / 3) ≤ a.seq n + δ / 3 :=
          le_trans' hstep1 (le_trans' (le_of_lt hn0_lt) ha_le)
        have hstep3 : b.seq n + δ / 3 ≤ a.seq n := by
          rw [← add_assoc', add_comm' (b.seq n + δ / 3) (δ / 3), add_comm' (a.seq n) (δ / 3)] at hstep2
          exact le_of_add_le_add_left hstep2
        have hpos : (0 : QWrap) ≤ δ / 3 := le_of_lt (div_pos hδ (ofNat_pos (by decide)))
        have h0 := add_le_add_left' hpos (b.seq n); rw [add_zero] at h0
        exact le_trans' h0 hstep3
      have h0 := add_le_add_left' (le_of_lt hε) (a.seq n); rw [add_zero] at h0
      exact le_trans' hba h0)

theorem add_le_add_left (x y z : Real) : le x y → le (add z x) (add z y) :=
  Quotient.inductionOn₃ x y z (fun a b c hab ε hε => by
    obtain ⟨N, hN⟩ := hab ε hε
    refine ⟨N, fun n hn => ?_⟩
    change c.seq n + a.seq n ≤ (c.seq n + b.seq n) + ε
    rw [add_assoc']
    exact add_le_add_left' (hN n hn) (c.seq n))

theorem mul_nonneg (x y : Real) : le zero x → le zero y → le zero (mul x y) :=
  Quotient.inductionOn₂ x y (fun a b ha hb ε hε => by
    letI := Classical.propDecidable
    obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
    let M : QWrap := Ba + Bb + 1
    have hM_pos : 0 < M := add_pos (add_pos hBa_pos hBb_pos) zero_lt_one
    let η : QWrap := ε / (2 * M)
    have hη_pos : 0 < η := div_pos hε (mul_pos two_pos hM_pos)
    have hη_le_eps : η * M = ε / 2 := by
      unfold η
      rw [mul_comm' 2 M, ← div_div _ _ _ (ne_of_gt hM_pos) (ne_of_gt two_pos),
          div_mul_eq_mul_div, mul_div_cancel (ne_of_gt hM_pos)]
    obtain ⟨Na, hNa⟩ := ha η hη_pos
    obtain ⟨Nb, hNb⟩ := hb η hη_pos
    refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
    have ha_n : -η ≤ a.seq n := by
      have h := hNa n (Nat.le_trans (Nat.le_max_left Na Nb) hn)
      change (0 : QWrap) ≤ a.seq n + η at h
      have := add_le_add_right h (-η)
      rw [zero_add', add_assoc', add_neg, add_zero] at this; exact this
    have hb_n : -η ≤ b.seq n := by
      have h := hNb n (Nat.le_trans (Nat.le_max_right Na Nb) hn)
      change (0 : QWrap) ≤ b.seq n + η at h
      have := add_le_add_right h (-η)
      rw [zero_add', add_assoc', add_neg, add_zero] at this; exact this
    have hhalf_le : ε / 2 ≤ ε := by
      have := add_le_add_left' (le_of_lt (div_pos hε two_pos)) (ε / 2)
      rw [add_zero, add_halves] at this; exact this
    change (0 : QWrap) ≤ a.seq n * b.seq n + ε
    rcases le_total' (0 : QWrap) (a.seq n) with ha0 | ha0
    · rcases le_total' (0 : QWrap) (b.seq n) with hb0 | hb0
      · exact add_nonneg (mul_nonneg' ha0 hb0) (le_of_lt hε)
      · have hnegb : -b.seq n ≤ η := by
          have := neg_le_neg hb_n; rw [neg_neg] at this; exact this
        have ha_le_M : a.seq n ≤ M := by
          have h1 : a.seq n ≤ absVal (a.seq n) := le_absVal (a.seq n)
          have h2 : Ba ≤ M := by
            have h0 : 0 ≤ Bb + 1 := le_of_lt (add_pos hBb_pos zero_lt_one)
            have := add_le_add_left' h0 Ba; rw [add_zero, ← add_assoc'] at this; exact this
          exact le_trans' h1 (le_trans' (hBa n) h2)
        have hprod : -(a.seq n * b.seq n) ≤ ε := by
          rw [← mul_neg]
          have h1 := mul_le_mul_of_nonneg_left hnegb ha0
          have h2 := mul_le_mul_of_nonneg_right ha_le_M (le_of_lt hη_pos)
          rw [mul_comm' M η, hη_le_eps] at h2
          exact le_trans' h1 (le_trans' h2 hhalf_le)
        have := add_le_add_left' hprod (a.seq n * b.seq n)
        rw [add_neg] at this; exact this
    · have hnega : -a.seq n ≤ η := by
        have := neg_le_neg ha_n; rw [neg_neg] at this; exact this
      have hb_le_M : absVal (b.seq n) ≤ M := by
        have h2 : Bb ≤ M := by
          have h0 : 0 ≤ Ba + 1 := le_of_lt (add_pos hBa_pos zero_lt_one)
          have hstep := add_le_add_left' h0 Bb
          rw [add_zero] at hstep
          have hrew : Bb + (Ba + 1) = M := by
            unfold M; rw [← add_assoc', add_comm' Bb Ba]
          rw [hrew] at hstep; exact hstep
        exact le_trans' (hBb n) h2
      have hprod : -(a.seq n * b.seq n) ≤ ε := by
        have h1 : -(a.seq n * b.seq n) ≤ absVal (-(a.seq n * b.seq n)) := le_absVal _
        rw [absVal_neg, absVal_mul, absVal_of_nonpos' ha0] at h1
        have h2 := mul_le_mul_of_nonneg_right hnega (absVal_nonneg (b.seq n))
        have h3 := mul_le_mul_of_nonneg_left hb_le_M (le_of_lt hη_pos)
        rw [hη_le_eps] at h3
        exact le_trans' h1 (le_trans' h2 (le_trans' h3 hhalf_le))
      have := add_le_add_left' hprod (a.seq n * b.seq n)
      rw [add_neg] at this; exact this)

noncomputable instance : OrderedField Real where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  le := le
  lt := lt
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  mul_inv_cancel := mul_inv_cancel
  inv_zero := inv_zero
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := add_le_add_left
  mul_nonneg := mul_nonneg

/-! ### Dedekind Completeness of `Real` via Rational Bisection -/

private theorem ofQ_sub (p q : QWrap) : ofQ (p - q) = ofQ p - ofQ q :=
  eq_of_pointwise (fun _ => rfl)

private theorem ofQ_le {p q : QWrap} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  show cLe (RealConst.ofQ p) (RealConst.ofQ q)
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show p ≤ q + ε
  have h0 := add_le_add_left' (le_of_lt hε) q; rw [add_zero] at h0
  exact le_trans' h h0

private theorem ofQ_lt {p q : QWrap} (h : p < q) : ofQ p < ofQ q := by
  refine ⟨ofQ_le (le_of_lt h), fun hqp => ?_⟩
  have hdiff : (0 : QWrap) < q - p := sub_pos.mpr h
  obtain ⟨N, hN⟩ := hqp ((q - p) / 2) (div_pos hdiff two_pos)
  have h1 := hN N (Nat.le_refl N)
  change q ≤ p + (q - p) / 2 at h1
  have h2 := add_le_add_right h1 (-p)
  rw [add_comm' p, add_assoc', add_neg, add_zero, ← sub_eq_add_neg] at h2
  have h3 : (q - p) / 2 < q - p := by
    have := add_lt_add_left (div_pos hdiff two_pos) ((q - p) / 2)
    rw [add_zero, add_halves] at this; exact this
  exact not_le_of_lt h3 h2

private theorem exists_q_bounds (x : Real) : ∃ p q : QWrap, ofQ p ≤ x ∧ x ≤ ofQ q :=
  Quotient.inductionOn x (fun a => by
    obtain ⟨B, _, hB⟩ := cauchy_bounded a
    refine ⟨-B, B, fun ε hε => ⟨0, fun n _ => ?_⟩, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    · show -B ≤ a.seq n + ε
      have h1 := (absVal_le_iff.mp (hB n)).1
      have h0 := add_le_add_left' (le_of_lt hε) (a.seq n); rw [add_zero] at h0
      exact le_trans' h1 h0
    · show a.seq n ≤ B + ε
      have h1 := (absVal_le_iff.mp (hB n)).2
      have h0 := add_le_add_left' (le_of_lt hε) B; rw [add_zero] at h0
      exact le_trans' h1 h0)

private theorem ofNat_qwrap_le_ceil (r : QWrap) : ∃ m : Nat, r < ofNat m := by
  -- Use Rat.le_ceil : r.val ≤ Rat.ofInt r.val.ceil, then bound Rat.ofInt n by ofNat k
  have hnat_ge : ∀ k : Nat, Rat.ofInt (k : Int) ≤ (ofNat k : QWrap).val := by
    intro k
    induction k with
    | zero => exact Rat.le_refl
    | succ m ih =>
      rw [ofNat_succ]
      change Rat.ofInt ((m + 1 : Nat) : Int) ≤ (ofNat m : QWrap).val + 1
      have h1 : Rat.ofInt ((m + 1 : Nat) : Int) ≤ Rat.ofInt (m : Int) + 1 := by
        rw [Rat.le_iff]
        have hadd : (Rat.ofInt (m : Int) + (1 : Rat)).num = (m : Int) + 1 ∧
            (Rat.ofInt (m : Int) + (1 : Rat)).den = 1 := by
          have : Rat.ofInt (m : Int) + (1 : Rat) = Rat.ofInt ((m : Int) + 1) := by
            simp [Rat.add_def, Rat.ofInt]
          rw [this]; exact ⟨rfl, rfl⟩
        rw [hadd.1, hadd.2]
        change ((m + 1 : Nat) : Int) * (1 : Nat) ≤ ((m : Int) + 1) * (1 : Nat)
        omega
      exact Rat.le_trans h1 (Rat.add_le_add_right.mpr ih)
  let m0 : Nat := r.val.ceil.toNat
  refine ⟨m0 + 1, ?_⟩
  have hle0 : r ≤ ofNat m0 := by
    show r.val ≤ (ofNat m0 : QWrap).val
    have h1 : r.val ≤ Rat.ofInt r.val.ceil := Rat.le_ceil
    have h2 : Rat.ofInt r.val.ceil ≤ Rat.ofInt (m0 : Int) := by
      rw [Rat.le_iff]
      change r.val.ceil * (1 : Nat) ≤ (m0 : Int) * (1 : Nat)
      omega
    exact Rat.le_trans h1 (Rat.le_trans h2 (hnat_ge m0))
  rw [ofNat_succ]
  have hlt1 : (ofNat m0 : QWrap) < ofNat m0 + 1 := by
    have := add_lt_add_left zero_lt_one (ofNat m0 : QWrap); rw [add_zero] at this; exact this
  exact lt_of_le_of_lt hle0 hlt1

private theorem pow2_q_gt (r : QWrap) : ∃ k : Nat, r < pow (2 : QWrap) k := by
  obtain ⟨m, hm⟩ := ofNat_qwrap_le_ceil r
  refine ⟨m, ?_⟩
  have hbern : (1 : QWrap) + ofNat m * 1 ≤ pow (1 + 1 : QWrap) m :=
    OrderedField.bernoulli (R := QWrap) zero_le_one m
  rw [mul_one, ← two_eq_one_add_one] at hbern
  have hlt1 : (ofNat m : QWrap) < 1 + ofNat m := by
    have := add_lt_add_right zero_lt_one (ofNat m : QWrap); rw [zero_add'] at this; exact this
  exact lt_of_lt_of_le (lt_trans hm hlt1) hbern

private noncomputable def bisectStep (S : Real → Prop) (p : QWrap × QWrap) : QWrap × QWrap :=
  letI := Classical.propDecidable
  let mid := (p.1 + p.2) / 2
  if ∃ x, S x ∧ ofQ mid < x then (mid, p.2) else (p.1, mid)

private noncomputable def bisectSeq (S : Real → Prop) (l0 u0 : QWrap) : Nat → QWrap × QWrap
  | 0 => (l0, u0)
  | k + 1 => bisectStep S (bisectSeq S l0 u0 k)

private theorem exists_q_gap {x : Real} (hpos : 0 < x) : ∃ δ : QWrap, 0 < δ ∧ ofQ δ ≤ x := by
  revert hpos
  refine Quotient.inductionOn x (fun a hpos => ?_)
  have hnotle : ¬ cLe a (RealConst.ofQ 0) := hpos.2
  have hex : ∃ δ : QWrap, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ δ < a.seq n := by
    apply Classical.byContradiction; intro h
    apply hnotle; intro δ hδ
    apply Classical.byContradiction; intro hN
    apply h; refine ⟨δ, hδ, fun N => ?_⟩
    apply Classical.byContradiction; intro hn
    apply hN; refine ⟨N, fun n hle => ?_⟩
    apply Classical.byContradiction; intro hlt'
    change ¬ a.seq n ≤ 0 + δ at hlt'
    rw [zero_add'] at hlt'
    exact hn ⟨n, hle, lt_of_not_le hlt'⟩
  obtain ⟨δ, hδ, hinf⟩ := hex
  obtain ⟨N0, hN0⟩ := a.cauchy (δ / 2) (div_pos hδ two_pos)
  obtain ⟨n0, hn0_ge, hn0_gt⟩ := hinf N0
  refine ⟨δ / 2, div_pos hδ two_pos, fun ε hε => ⟨N0, fun n hn => ?_⟩⟩
  show δ / 2 ≤ a.seq n + ε
  have hdiff := le_of_lt (hN0 n0 n hn0_ge hn)
  have ha_ge : δ / 2 ≤ a.seq n := by
    have h1 := (absVal_le_iff.mp hdiff).2
    have h2 := add_le_add_right h1 (a.seq n)
    rw [sub_add_cancel] at h2
    have h3 : δ / 2 + δ / 2 ≤ δ / 2 + a.seq n := by
      rw [add_halves δ]; exact le_trans' (le_of_lt hn0_gt) h2
    exact le_of_add_le_add_left h3
  have h0 := add_le_add_left' (le_of_lt hε) (a.seq n); rw [add_zero] at h0
  exact le_trans' ha_ge h0

/-- Dedekind completeness of `Real` proved via rational bisection. -/
theorem exists_lub (S : Real → Prop) (hne : ∃ x, S x) (hbd : ∃ b, ∀ x, S x → x ≤ b) :
    ∃ s : Real, (∀ x, S x → x ≤ s) ∧ (∀ b, (∀ x, S x → x ≤ b) → s ≤ b) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨b0, hb0⟩ := hbd
  obtain ⟨p0, _, hp0, _⟩ := exists_q_bounds x0
  obtain ⟨_, q0, _, hq0⟩ := exists_q_bounds b0
  let l0 : QWrap := p0 - 1
  let u0 : QWrap := q0 + 1
  have hl0_not : ∃ x, S x ∧ ofQ l0 < x :=
    ⟨x0, hx0, lt_of_lt_of_le (ofQ_lt (sub_lt_self (a := p0) zero_lt_one)) hp0⟩
  have hu0_ub : ∀ x, S x → x ≤ ofQ u0 := fun x hx =>
    le_trans' (hb0 x hx) (le_trans' hq0 (ofQ_le (by
      have := add_le_add_left' zero_le_one q0; rw [add_zero] at this; exact this)))
  have hl0_le_u0 : l0 ≤ u0 := by
    obtain ⟨x, hx, hlt⟩ := hl0_not
    have hlu : ofQ l0 < ofQ u0 := lt_of_lt_of_le hlt (hu0_ub x hx)
    apply Classical.byContradiction; intro hnot
    exact not_le_of_lt hlu (ofQ_le (le_of_lt (lt_of_not_le hnot)))
  have hinv : ∀ k : Nat,
      (bisectSeq S l0 u0 k).1 ≤ (bisectSeq S l0 u0 k).2 ∧
      (bisectSeq S l0 u0 k).2 - (bisectSeq S l0 u0 k).1 = (u0 - l0) / pow (2 : QWrap) k ∧
      (∃ x, S x ∧ ofQ (bisectSeq S l0 u0 k).1 < x) ∧
      (∀ x, S x → x ≤ ofQ (bisectSeq S l0 u0 k).2) := by
    intro k
    induction k with
    | zero =>
      simp only [bisectSeq, pow_zero, div_one]
      exact ⟨hl0_le_u0, trivial, hl0_not, hu0_ub⟩
    | succ m ih =>
      obtain ⟨hle, hlen, hlo, hhi⟩ := ih
      simp only [bisectSeq, bisectStep]
      let l := (bisectSeq S l0 u0 m).1
      let u := (bisectSeq S l0 u0 m).2
      let mid := (l + u) / 2
      have hl_mid : l ≤ mid := by
        rw [le_div_iff two_pos, mul_comm' l 2, two_eq_one_add_one, right_distrib, one_mul']
        exact add_le_add_left' hle l
      have hmid_u : mid ≤ u := by
        rw [div_le_iff two_pos, mul_comm' u 2, two_eq_one_add_one, right_distrib, one_mul']
        exact add_le_add_right hle u
      have hhalf1 : u - mid = (u - l) / 2 := by
        apply mul_right_cancel (ne_of_gt two_pos)
        rw [sub_mul, mul_div_cancel (ne_of_gt two_pos), mul_div_cancel (ne_of_gt two_pos),
            mul_comm' u 2, two_eq_one_add_one, right_distrib, one_mul',
            sub_eq_add_neg, neg_add_rev, add_comm' (-l) (-u), ← add_assoc' (u + u),
            add_assoc' u u (-u), add_neg, add_zero, ← sub_eq_add_neg]
      have hhalf2 : mid - l = (u - l) / 2 := by
        apply mul_right_cancel (ne_of_gt two_pos)
        rw [sub_mul, mul_div_cancel (ne_of_gt two_pos), mul_div_cancel (ne_of_gt two_pos),
            mul_comm' l 2, two_eq_one_add_one, right_distrib, one_mul',
            sub_eq_add_neg, neg_add_rev, add_assoc', add_comm' l, add_assoc' u,
            add_comm' (-l + -l) l, ← add_assoc' l (-l), add_neg, zero_add', ← sub_eq_add_neg]
      have hdiv2 : (u - l) / 2 = (u0 - l0) / pow (2 : QWrap) (m + 1) := by
        rw [hlen, pow_succ, div_div _ _ _ (ne_of_gt (pow_pos two_pos m)) (ne_of_gt two_pos)]
      split
      · rename_i hex
        exact ⟨hmid_u, hhalf1.trans hdiv2, hex, hhi⟩
      · rename_i hnex
        refine ⟨hl_mid, hhalf2.trans hdiv2, hlo, fun x hx => ?_⟩
        apply Classical.byContradiction; intro hnot
        exact hnex ⟨x, hx, lt_of_not_le hnot⟩
  have hmono_step : ∀ k : Nat,
      (bisectSeq S l0 u0 k).1 ≤ (bisectSeq S l0 u0 (k + 1)).1 ∧
      (bisectSeq S l0 u0 (k + 1)).2 ≤ (bisectSeq S l0 u0 k).2 := by
    intro k
    have hle := (hinv k).1
    simp only [bisectSeq, bisectStep]
    let l := (bisectSeq S l0 u0 k).1
    let u := (bisectSeq S l0 u0 k).2
    split
    · refine ⟨?_, le_refl' _⟩
      rw [le_div_iff two_pos, mul_comm' l 2, two_eq_one_add_one, right_distrib, one_mul']
      exact add_le_add_left' hle l
    · refine ⟨le_refl' _, ?_⟩
      rw [div_le_iff two_pos, mul_comm' u 2, two_eq_one_add_one, right_distrib, one_mul']
      exact add_le_add_right hle u
  have hmono : ∀ j d : Nat,
      (bisectSeq S l0 u0 j).1 ≤ (bisectSeq S l0 u0 (j + d)).1 ∧
      (bisectSeq S l0 u0 (j + d)).2 ≤ (bisectSeq S l0 u0 j).2 := by
    intro j d
    induction d with
    | zero => exact ⟨le_refl' _, le_refl' _⟩
    | succ r ih =>
      have hs := hmono_step (j + r)
      exact ⟨le_trans' ih.1 hs.1, le_trans' hs.2 ih.2⟩
  have hmono_le : ∀ j k : Nat, j ≤ k →
      (bisectSeq S l0 u0 j).1 ≤ (bisectSeq S l0 u0 k).1 ∧
      (bisectSeq S l0 u0 k).2 ≤ (bisectSeq S l0 u0 j).2 := by
    intro j k hjk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact hmono j d
  let sSeq : RCauchy :=
    { seq := fun k => (bisectSeq S l0 u0 k).1
      cauchy := fun ε hε => by
        obtain ⟨N, hN⟩ := pow2_q_gt ((u0 - l0) / ε)
        refine ⟨N, fun m n hm hn => ?_⟩
        have hgap : (u0 - l0) / pow (2 : QWrap) N < ε := by
          rw [div_lt_iff (pow_pos two_pos N)]
          have := mul_lt_mul_of_pos_right hN hε
          rw [mul_div_cancel (ne_of_gt hε), mul_comm' (pow (2 : QWrap) N) ε] at this
          exact this
        have hbound_one : ∀ k, N ≤ k →
            (bisectSeq S l0 u0 N).1 ≤ (bisectSeq S l0 u0 k).1 ∧
            (bisectSeq S l0 u0 k).1 ≤ (bisectSeq S l0 u0 N).2 :=
          fun k hk => ⟨(hmono_le N k hk).1, le_trans' (hinv k).1 (hmono_le N k hk).2⟩
        have hm' := hbound_one m hm
        have hn' := hbound_one n hn
        have h1 : (bisectSeq S l0 u0 m).1 - (bisectSeq S l0 u0 n).1 ≤
            (bisectSeq S l0 u0 N).2 - (bisectSeq S l0 u0 N).1 :=
          sub_le_sub hm'.2 hn'.1
        have h2 : -((bisectSeq S l0 u0 N).2 - (bisectSeq S l0 u0 N).1) ≤
            (bisectSeq S l0 u0 m).1 - (bisectSeq S l0 u0 n).1 := by
          rw [neg_sub]
          have := neg_le_neg (sub_le_sub hn'.2 hm'.1)
          rw [neg_sub, neg_sub] at this; exact this
        have habs : absVal ((bisectSeq S l0 u0 m).1 - (bisectSeq S l0 u0 n).1) ≤
            (bisectSeq S l0 u0 N).2 - (bisectSeq S l0 u0 N).1 :=
          absVal_le_iff.mpr ⟨h2, h1⟩
        rw [(hinv N).2.1] at habs
        exact lt_of_le_of_lt habs hgap }
  let s : Real := mk sSeq
  have hs_bounds : ∀ k : Nat, ofQ (bisectSeq S l0 u0 k).1 ≤ s ∧ s ≤ ofQ (bisectSeq S l0 u0 k).2 := by
    intro k
    constructor
    · intro ε hε
      refine ⟨k, fun n hn => ?_⟩
      show (bisectSeq S l0 u0 k).1 ≤ (bisectSeq S l0 u0 n).1 + ε
      have h1 := (hmono_le k n hn).1
      have h0 := add_le_add_left' (le_of_lt hε) (bisectSeq S l0 u0 n).1; rw [add_zero] at h0
      exact le_trans' h1 h0
    · intro ε hε
      refine ⟨k, fun n hn => ?_⟩
      show (bisectSeq S l0 u0 n).1 ≤ (bisectSeq S l0 u0 k).2 + ε
      have h1 : (bisectSeq S l0 u0 n).1 ≤ (bisectSeq S l0 u0 k).2 :=
        le_trans' (hinv n).1 (hmono_le k n hn).2
      have h0 := add_le_add_left' (le_of_lt hε) (bisectSeq S l0 u0 k).2; rw [add_zero] at h0
      exact le_trans' h1 h0
  refine ⟨s, fun x hx => ?_, fun b hb => ?_⟩
  · apply Classical.byContradiction; intro hnot
    obtain ⟨δ, hδ, hδ_le⟩ := exists_q_gap (sub_pos.mpr (lt_of_not_le hnot))
    obtain ⟨N, hN⟩ := pow2_q_gt ((u0 - l0) / δ)
    have hgap : (u0 - l0) / pow (2 : QWrap) N < δ := by
      rw [div_lt_iff (pow_pos two_pos N)]
      have := mul_lt_mul_of_pos_right hN hδ
      rw [mul_div_cancel (ne_of_gt hδ), mul_comm' (pow (2 : QWrap) N) δ] at this
      exact this
    have hxs_le : x - s ≤ ofQ ((bisectSeq S l0 u0 N).2 - (bisectSeq S l0 u0 N).1) := by
      rw [ofQ_sub]; exact sub_le_sub ((hinv N).2.2.2 x hx) (hs_bounds N).1
    rw [(hinv N).2.1] at hxs_le
    exact not_le_of_lt (ofQ_lt hgap) (le_trans' hδ_le hxs_le)
  · apply Classical.byContradiction; intro hnot
    obtain ⟨δ, hδ, hδ_le⟩ := exists_q_gap (sub_pos.mpr (lt_of_not_le hnot))
    obtain ⟨N, hN⟩ := pow2_q_gt ((u0 - l0) / δ)
    have hgap : (u0 - l0) / pow (2 : QWrap) N < δ := by
      rw [div_lt_iff (pow_pos two_pos N)]
      have := mul_lt_mul_of_pos_right hN hδ
      rw [mul_div_cancel (ne_of_gt hδ), mul_comm' (pow (2 : QWrap) N) δ] at this
      exact this
    obtain ⟨x, hx, hlo_lt⟩ := (hinv N).2.2.1
    have hb_ge : ofQ (bisectSeq S l0 u0 N).1 ≤ b := le_of_lt (lt_of_lt_of_le hlo_lt (hb x hx))
    have hsb_le : s - b ≤ ofQ ((bisectSeq S l0 u0 N).2 - (bisectSeq S l0 u0 N).1) := by
      rw [ofQ_sub]; exact sub_le_sub (hs_bounds N).2 hb_ge
    rw [(hinv N).2.1] at hsb_le
    exact not_le_of_lt (ofQ_lt hgap) (le_trans' hδ_le hsb_le)

noncomputable instance : CompleteOrderedField Real where
  exists_lub := exists_lub

end Real
end Tragedy
