/-!
# Ordered Fields, Completeness, Finite Sums, and Discounted Averages

Self-contained algebraic and analytic foundation (zero external dependencies,
zero custom axioms) for formalizing all theoretical results in the paper.

We formalize:
1. `OrderedField R`: standard axioms of a linearly ordered field, with `OfNat`,
   arithmetic lemmas, inequalities, division, absolute value, and powers.
2. `CompleteOrderedField R`: extends `OrderedField R` with Dedekind completeness
   (`exists_lub`), from which we *prove* the Archimedean property, Bernoulli's
   inequality, geometric decay `δ^T → 0`, and existence/uniqueness of infinite
   discounted averages `discAvg δ f` for all bounded sequences `f : Nat → R`,
   along with Bellman recursion, monotonicity, linearity, and continuity at
   infinity.
3. Finite sums `finSum : (Fin n → R) → R` with standard algebraic properties.
4. A concrete instance `OrderedField Rat` (using Lean 4's built-in `Rat`)
   confirming non-vacuity and enabling concrete rational checks.
-/

namespace Tragedy

class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

namespace OrderedField

def ofNat {R : Type} [OrderedField R] : Nat → R
  | 0 => zero
  | 1 => one
  | n + 2 => add (ofNat (n + 1)) one

instance {R : Type} [OrderedField R] : Add R := ⟨OrderedField.add⟩
instance {R : Type} [OrderedField R] : Neg R := ⟨OrderedField.neg⟩
instance {R : Type} [OrderedField R] : Sub R := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance {R : Type} [OrderedField R] : Mul R := ⟨OrderedField.mul⟩
instance {R : Type} [OrderedField R] : Div R := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance {R : Type} [OrderedField R] : LE R := ⟨OrderedField.le⟩
instance {R : Type} [OrderedField R] : LT R := ⟨OrderedField.lt⟩
instance {R : Type} [OrderedField R] {n : Nat} : OfNat R n := ⟨OrderedField.ofNat n⟩

section Basic
variable {R : Type} [OrderedField R]

@[simp] theorem zero_eq : (OrderedField.zero : R) = 0 := rfl
@[simp] theorem one_eq : (OrderedField.one : R) = 1 := rfl
@[simp] theorem ofNat_zero : (ofNat 0 : R) = 0 := rfl
@[simp] theorem ofNat_one : (ofNat 1 : R) = 1 := rfl
theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : R) = ofNat n + 1 := by
  cases n with
  | zero => exact (OrderedField.zero_add (1 : R)).symm
  | succ k => rfl

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : R) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : R) : 0 + a = a := OrderedField.zero_add a
theorem add_zero (a : R) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add (a : R) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg (a : R) : a + -a = 0 := by rw [add_comm', neg_add]
theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg a
theorem sub_zero (a : R) : a - 0 = a := by
  have h0 : -(0 : R) = 0 := by
    have := add_neg (0 : R)
    rw [zero_add'] at this
    exact this
  rw [sub_eq_add_neg, h0, add_zero]

theorem neg_zero : -(0 : R) = 0 := by
  have := add_neg (0 : R)
  rw [zero_add'] at this
  exact this

theorem inv_zero' : OrderedField.inv (0 : R) = 0 := OrderedField.inv_zero

theorem neg_neg (a : R) : -(-a) = a := by
  have h1 : -(-a) + (-a + a) = -(-a) + 0 := congrArg (fun x => -(-a) + x) (neg_add a)
  rw [← add_assoc', neg_add, zero_add', add_zero] at h1
  exact h1.symm

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add, zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm' a c, add_comm' b c] at h
  exact add_left_cancel h

theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := add_assoc' _ _ _
    _ = a + ((b + c) + d) := by rw [add_assoc' b c d]
    _ = a + ((c + b) + d) := by rw [add_comm' b c]
    _ = a + (c + (b + d)) := by rw [add_assoc' c b d]
    _ = (a + c) + (b + d) := by rw [← add_assoc']

theorem neg_add_rev (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg]
  symm
  calc
    (a + b) + (-a + -b) = (a + -a) + (b + -b) := add_add_add_comm a b (-a) (-b)
    _ = 0 + 0 := by rw [add_neg, add_neg]
    _ = 0 := add_zero 0

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm', sub_eq_add_neg]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc', neg_add, add_zero]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc', add_neg, add_zero]

theorem sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => x + b) h
    rw [sub_add_cancel, zero_add'] at this
    exact this
  · intro h; rw [h, sub_self]

theorem mul_assoc' (a b c : R) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : R) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : R) : 1 * a = a := OrderedField.one_mul a
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib', add_zero, add_zero]

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm', mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [add_neg, ← left_distrib', add_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm', mul_neg, mul_comm']

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib', mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm', mul_sub, mul_comm' c a, mul_comm' c b]

theorem neg_one_mul (a : R) : (-1 : R) * a = -a := by rw [neg_mul, one_mul']

theorem mul_inv_cancel' {a : R} (h : a ≠ 0) : a * OrderedField.inv a = 1 :=
  OrderedField.mul_inv_cancel a h

theorem inv_mul_cancel {a : R} (h : a ≠ 0) : OrderedField.inv a * a = 1 := by
  rw [mul_comm', mul_inv_cancel' h]

theorem div_eq_mul_inv (a b : R) : a / b = a * OrderedField.inv b := rfl

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc', inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm', mul_div_cancel hb]

theorem mul_div_cancel_right {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc', mul_inv_cancel' hb, mul_one]

theorem div_self {a : R} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel' ha

theorem div_one (a : R) : a / 1 = a := by
  have h1 : (1 : R) ≠ 0 := fun h => OrderedField.zero_ne_one h.symm
  have hinv : OrderedField.inv (1 : R) = 1 := by
    have := mul_inv_cancel' h1
    rw [one_mul'] at this
    exact this
  rw [div_eq_mul_inv, hinv, mul_one]

theorem zero_div (a : R) : 0 / a = 0 := zero_mul _

theorem mul_left_cancel {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel ha, one_mul', one_mul'] at h1
  exact h1

theorem mul_right_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm' a c, mul_comm' b c] at h
  exact mul_left_cancel hc h

theorem mul_eq_zero {a b : R} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      apply mul_left_cancel ha
      rw [h, mul_zero]
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul _
    · exact mul_zero _

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : R} (ha : a ≠ 0) : OrderedField.inv a ≠ 0 := by
  intro h
  have := mul_inv_cancel' ha
  rw [h, mul_zero] at this
  exact OrderedField.zero_ne_one this

theorem add_div (a b c : R) : (a + b) / c = a / c + b / c := right_distrib a b _
theorem sub_div (a b c : R) : (a - b) / c = a / c - b / c := sub_mul a b _
theorem mul_div_assoc (a b c : R) : (a * b) / c = a * (b / c) := mul_assoc' a b _
theorem div_mul_eq_mul_div (a b c : R) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc', mul_comm' (OrderedField.inv b) c, ← mul_assoc']

theorem div_div (a b c : R) (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c) := by
  apply mul_right_cancel (mul_ne_zero hb hc)
  rw [mul_div_cancel (mul_ne_zero hb hc)]
  calc
    ((a / b) / c) * (b * c) = ((a / b) / c) * (c * b) := by rw [mul_comm' b c]
    _ = (((a / b) / c) * c) * b := by rw [← mul_assoc']
    _ = (a / b) * b := by rw [mul_div_cancel hc]
    _ = a := mul_div_cancel hb

theorem div_mul_div (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply mul_right_cancel (mul_ne_zero hb hd)
  rw [mul_div_cancel (mul_ne_zero hb hd)]
  calc
    ((a / b) * (c / d)) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by
        rw [mul_assoc', ← mul_assoc' (c / d) b d, mul_comm' (c / d) b,
            mul_assoc' b (c / d) d, ← mul_assoc']
    _ = a * c := by rw [mul_div_cancel hb, mul_div_cancel hd]

theorem div_add_div {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  apply mul_right_cancel (mul_ne_zero hb hd)
  rw [mul_div_cancel (mul_ne_zero hb hd), right_distrib]
  have h1 : (a / b) * (b * d) = a * d := by rw [← mul_assoc', mul_div_cancel hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [mul_comm' b d, ← mul_assoc', mul_div_cancel hd]
  rw [h1, h2]

theorem div_sub_div {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  apply mul_right_cancel (mul_ne_zero hb hd)
  rw [mul_div_cancel (mul_ne_zero hb hd), sub_mul]
  have h1 : (a / b) * (b * d) = a * d := by rw [← mul_assoc', mul_div_cancel hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [mul_comm' b d, ← mul_assoc', mul_div_cancel hd]
  rw [h1, h2]

theorem div_eq_div_iff {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have l : (a / b) * (b * d) = a * d := by rw [← mul_assoc', mul_div_cancel hb]
    have r : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', mul_div_cancel hd]
    rw [l, r] at h1; exact h1
  · intro h
    apply mul_right_cancel (mul_ne_zero hb hd)
    have l : (a / b) * (b * d) = a * d := by rw [← mul_assoc', mul_div_cancel hb]
    have r : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', mul_div_cancel hd]
    rw [l, r, h]

/-! ### Order lemmas -/

theorem le_refl' (a : R) : a ≤ a := OrderedField.le_refl a
theorem le_trans' {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := OrderedField.le_trans a b c h1 h2
theorem le_antisymm' {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := OrderedField.le_antisymm a b h1 h2
theorem le_total' (a b : R) : a ≤ b ∨ b ≤ a := OrderedField.le_total a b
theorem lt_iff_le_not_le' {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := OrderedField.lt_iff_le_not_le a b

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (lt_iff_le_not_le'.mp h).1
theorem not_le_of_lt {a b : R} (h : a < b) : ¬ b ≤ a := (lt_iff_le_not_le'.mp h).2
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => not_le_of_lt h (heq ▸ le_refl' a)
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_not_le {a b : R} (h : ¬ b ≤ a) : a < b := by
  rw [lt_iff_le_not_le']
  rcases le_total' a b with h1 | h2
  · exact ⟨h1, h⟩
  · exact absurd h2 h

theorem not_lt_iff_le {a b : R} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h
    by_cases hba : b ≤ a
    · exact hba
    · exact absurd (lt_of_not_le hba) h
  · intro hba hlt
    exact not_le_of_lt hlt hba

theorem not_le_iff_lt {a b : R} : ¬ a ≤ b ↔ b < a := by
  constructor
  · exact lt_of_not_le
  · exact not_le_of_lt

theorem lt_of_le_of_ne {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  rw [lt_iff_le_not_le']
  exact ⟨h1, fun hba => h2 (le_antisymm' h1 hba)⟩

theorem lt_irrefl (a : R) : ¬ a < a := fun h => not_le_of_lt h (le_refl' a)

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le']
  refine ⟨le_trans' (le_of_lt h1) (le_of_lt h2), fun hca => ?_⟩
  exact not_le_of_lt h1 (le_trans' (le_of_lt h2) hca)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le']
  refine ⟨le_trans' (le_of_lt h1) h2, fun hca => ?_⟩
  exact not_le_of_lt h1 (le_trans' h2 hca)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le']
  refine ⟨le_trans' h1 (le_of_lt h2), fun hca => ?_⟩
  exact not_le_of_lt h2 (le_trans' hca h1)

instance : Trans (α := R) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨@le_trans' R _⟩
instance : Trans (α := R) (· < ·) (· < ·) (· < ·) := ⟨@lt_trans R _⟩
instance : Trans (α := R) (· < ·) (· ≤ ·) (· < ·) := ⟨@lt_of_lt_of_le R _⟩
instance : Trans (α := R) (· ≤ ·) (· < ·) (· < ·) := ⟨@lt_of_le_of_lt R _⟩

theorem lt_or_ge (a b : R) : a < b ∨ b ≤ a := by
  by_cases h : b ≤ a
  · exact Or.inr h
  · exact Or.inl (lt_of_not_le h)

theorem le_or_gt (a b : R) : a ≤ b ∨ b < a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · exact Or.inr (lt_of_not_le h)

theorem add_le_add_left' {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  OrderedField.add_le_add_left a b c h

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact add_le_add_left' h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right h1 c) (add_le_add_left' h2 b)

theorem le_of_add_le_add_left {a b c : R} (h : c + a ≤ c + b) : a ≤ b := by
  have h1 := add_le_add_left' h (-c)
  rw [← add_assoc', ← add_assoc', neg_add, zero_add', zero_add'] at h1
  exact h1

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le']
  exact ⟨add_le_add_left' (le_of_lt h) c, fun h2 => not_le_of_lt h (le_of_add_le_add_left h2)⟩

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add_left' h2 b)

theorem sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add', sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg] at h1
    exact h1

theorem sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add', sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [add_neg] at h1
    exact h1

theorem sub_nonpos {a b : R} : a - b ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [sub_add_cancel, zero_add'] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg] at h1
    exact h1

theorem sub_neg {a b : R} : a - b < 0 ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [sub_add_cancel, zero_add'] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [add_neg] at h1
    exact h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left' (add_le_add_right h (-b)) (-a)
  rw [add_neg, add_zero, ← add_assoc', neg_add, zero_add'] at h1
  exact h1

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  have h1 := add_lt_add_left (add_lt_add_right h (-b)) (-a)
  rw [add_neg, add_zero, ← add_assoc', neg_add, zero_add'] at h1
  exact h1

theorem neg_nonneg {a : R} : 0 ≤ -a ↔ a ≤ 0 := by
  constructor
  · intro h; have := neg_le_neg h; rw [neg_neg, neg_zero] at this; exact this
  · intro h; have := neg_le_neg h; rw [neg_zero] at this; exact this

theorem neg_pos {a : R} : 0 < -a ↔ a < 0 := by
  constructor
  · intro h; have := neg_lt_neg h; rw [neg_neg, neg_zero] at this; exact this
  · intro h; have := neg_lt_neg h; rw [neg_zero] at this; exact this

theorem sub_lt_self {a c : R} (hc : 0 < c) : a - c < a := by
  have h1 := add_lt_add_left hc (a - c)
  rw [add_zero, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb; rw [zero_add'] at this; exact this

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add ha hb; rw [zero_add'] at this; exact this

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have := add_lt_add_of_lt_of_le ha hb; rw [zero_add'] at this; exact this

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add_of_le_of_lt ha hb; rw [zero_add'] at this; exact this

theorem mul_nonneg' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedField.mul_nonneg a b ha hb

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg' (le_of_lt ha) (le_of_lt hb))
    (fun h => mul_ne_zero (ne_of_gt ha) (ne_of_gt hb) h.symm)

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total' 0 a with h | h
  · exact mul_nonneg' h h
  · rw [← neg_mul_neg]
    exact mul_nonneg' (neg_nonneg.mpr h) (neg_nonneg.mpr h)

theorem zero_lt_one : (0 : R) < 1 := by
  have h1 : (0 : R) ≤ 1 := by
    have := sq_nonneg (1 : R); rw [mul_one] at this; exact this
  exact lt_of_le_of_ne h1 OrderedField.zero_ne_one

theorem one_pos : (0 : R) < 1 := zero_lt_one
theorem zero_le_one : (0 : R) ≤ 1 := le_of_lt zero_lt_one

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg' hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos, ← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonpos_left {a b c : R} (h : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have h1 := mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hc)
  rw [neg_mul, neg_mul] at h1
  have h2 := neg_le_neg h1
  rw [neg_neg, neg_neg] at h2
  exact h2

theorem inv_pos {a : R} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases lt_or_ge 0 (OrderedField.inv a) with h | h
  · exact h
  · exfalso
    have h1 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [mul_inv_cancel' (ne_of_gt ha), mul_zero] at h1
    exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  by_cases hb0 : b = 0
  · rw [hb0, div_eq_mul_inv, inv_zero', mul_zero]; exact le_refl' 0
  · exact mul_nonneg' ha (le_of_lt (inv_pos (lt_of_le_of_ne hb (Ne.symm hb0))))

theorem le_div_iff {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [mul_div_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_le_iff {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [mul_div_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt hc), mul_one] at h1
    exact h1

theorem lt_div_iff {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [mul_div_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_lt_iff {a b c : R} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [mul_div_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  by_cases hc0 : c = 0
  · rw [hc0, div_eq_mul_inv, div_eq_mul_inv, inv_zero', mul_zero, mul_zero]
    exact le_refl' 0
  · exact mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos (lt_of_le_of_ne hc (Ne.symm hc0))))

theorem div_lt_div_of_pos_left {a b c : R} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := lt_trans hb hbc
  rw [div_lt_iff hc, div_mul_eq_mul_div, lt_div_iff hb]
  exact mul_lt_mul_of_pos_left hbc ha

theorem le_of_mul_le_mul_left {a b c : R} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel (ne_of_gt hc), one_mul', one_mul'] at h1
  exact h1

theorem lt_of_mul_lt_mul_left {a b c : R} (h : c * a < c * b) (hc : 0 < c) : a < b := by
  have h1 := mul_lt_mul_of_pos_left h (inv_pos hc)
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel (ne_of_gt hc), one_mul', one_mul'] at h1
  exact h1

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => rw [ofNat_succ]; exact add_nonneg ih zero_le_one

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => rw [ofNat_succ]; exact add_pos_of_nonneg_of_pos (ofNat_nonneg k) zero_lt_one

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, add_assoc']

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = ofNat m * ofNat n := by
  induction n with
  | zero => simp [ofNat_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ofNat_succ, ih, left_distrib', mul_one]

theorem two_pos : (0 : R) < 2 := ofNat_pos (by decide)
theorem two_eq_one_add_one : (2 : R) = 1 + 1 := rfl

theorem add_halves (a : R) : a / 2 + a / 2 = a := by
  rw [← add_div]
  have h : a + a = a * 2 := by rw [two_eq_one_add_one, left_distrib', mul_one]
  rw [h, mul_div_cancel_right (ne_of_gt two_pos)]

/-! ### Absolute value and max -/

noncomputable def absVal (a : R) : R :=
  letI := Classical.propDecidable
  if 0 ≤ a then a else -a

theorem absVal_nonneg (a : R) : 0 ≤ absVal a := by
  unfold absVal
  split
  · assumption
  · rename_i h; exact neg_nonneg.mpr (le_of_lt (lt_of_not_le h))

theorem le_absVal (a : R) : a ≤ absVal a := by
  unfold absVal
  split
  · exact le_refl' a
  · rename_i h
    have ha : a < 0 := lt_of_not_le h
    exact le_of_lt (lt_trans ha (neg_pos.mpr ha))

theorem neg_le_absVal (a : R) : -a ≤ absVal a := by
  unfold absVal
  split
  · rename_i h
    exact le_trans' (neg_le_neg h) (by rw [neg_zero]; exact h)
  · exact le_refl' (-a)

theorem absVal_le_iff {a b : R} : absVal a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans' (le_absVal a) h⟩
    have := neg_le_neg (le_trans' (neg_le_absVal a) h)
    rw [neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold absVal
    split
    · exact h2
    · have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem absVal_lt_iff {a b : R} : absVal a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_absVal a) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_absVal a) h)
    rw [neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold absVal
    split
    · exact h2
    · have := neg_lt_neg h1; rw [neg_neg] at this; exact this

theorem absVal_of_nonneg {a : R} (h : 0 ≤ a) : absVal a = a := by
  unfold absVal; simp [h]

theorem absVal_neg (a : R) : absVal (-a) = absVal a := by
  apply le_antisymm'
  · rw [absVal_le_iff]
    exact ⟨neg_le_neg (le_absVal a), neg_le_absVal a⟩
  · rw [absVal_le_iff]
    have h1 := neg_le_absVal (-a); rw [neg_neg] at h1
    have h2 := le_absVal (-a)
    exact ⟨by have := neg_le_neg h2; rw [neg_neg] at this; exact this, h1⟩

theorem absVal_sub_comm (a b : R) : absVal (a - b) = absVal (b - a) := by
  rw [← neg_sub, absVal_neg]

theorem absVal_add (a b : R) : absVal (a + b) ≤ absVal a + absVal b := by
  rw [absVal_le_iff]
  constructor
  · rw [neg_add_rev]
    have ha := neg_le_neg (neg_le_absVal a); rw [neg_neg] at ha
    have hb := neg_le_neg (neg_le_absVal b); rw [neg_neg] at hb
    exact add_le_add ha hb
  · exact add_le_add (le_absVal a) (le_absVal b)

theorem absVal_mul (a b : R) : absVal (a * b) = absVal a * absVal b := by
  unfold absVal
  split <;> split <;> split
  · rfl
  · rename_i hab ha hb
    have hb' : b < 0 := lt_of_not_le hb
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, zero_mul]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exfalso
      have : a * b < 0 := by
        have := mul_pos ha' (neg_pos.mpr hb'); rw [mul_neg] at this; exact neg_pos.mp this
      exact not_le_of_lt this hab
  · rename_i hab ha hb
    have ha' : a < 0 := lt_of_not_le ha
    by_cases hb0 : b = 0
    · rw [hb0, mul_zero, mul_zero]
    · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      exfalso
      have : a * b < 0 := by
        have := mul_pos (neg_pos.mpr ha') hb'; rw [neg_mul] at this; exact neg_pos.mp this
      exact not_le_of_lt this hab
  · rw [neg_mul_neg]
  · rename_i hab ha hb
    exfalso; exact hab (mul_nonneg' ha hb)
  · rw [mul_neg]
  · rw [neg_mul]
  · rename_i hab ha hb
    exfalso
    have ha' := neg_nonneg.mpr (le_of_lt (lt_of_not_le ha))
    have hb' := neg_nonneg.mpr (le_of_lt (lt_of_not_le hb))
    have := mul_nonneg' ha' hb'; rw [neg_mul_neg] at this
    exact hab this

theorem absVal_eq_zero {a : R} : absVal a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := le_absVal a; rw [h] at h1
    have h2 := neg_le_absVal a; rw [h] at h2
    have h3 := neg_le_neg h2; rw [neg_neg, neg_zero] at h3
    exact le_antisymm' h1 h3
  · intro h; rw [h, absVal_of_nonneg (le_refl' 0)]

noncomputable def maxVal (a b : R) : R :=
  letI := Classical.propDecidable
  if a ≤ b then b else a

theorem le_maxVal_left (a b : R) : a ≤ maxVal a b := by
  unfold maxVal; split
  · assumption
  · exact le_refl' a

theorem le_maxVal_right (a b : R) : b ≤ maxVal a b := by
  unfold maxVal; split
  · exact le_refl' b
  · rename_i h; exact le_of_lt (lt_of_not_le h)

/-! ### Natural-number powers -/

def pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

@[simp] theorem pow_zero (a : R) : pow a 0 = 1 := rfl
@[simp] theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = pow a n * a := rfl
theorem pow_one (a : R) : pow a 1 = a := one_mul' a

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc']

theorem pow_nonneg {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ pow a n := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg' ih ha

theorem pow_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < pow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem pow_le_one {a : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : Nat) : pow a n ≤ 1 := by
  induction n with
  | zero => exact le_refl' 1
  | succ k ih =>
    calc
      pow a k * a ≤ 1 * a := mul_le_mul_of_nonneg_right ih ha0
      _ = a := one_mul' a
      _ ≤ 1 := ha1

theorem pow_antitone {a : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    pow a n ≤ pow a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc
    pow a m * pow a k ≤ pow a m * 1 := mul_le_mul_of_nonneg_left (pow_le_one ha0 ha1 k) (pow_nonneg ha0 m)
    _ = pow a m := mul_one _

theorem bernoulli {h : R} (hh : 0 ≤ h) (n : Nat) :
    1 + ofNat n * h ≤ pow (1 + h) n := by
  induction n with
  | zero => rw [ofNat_zero, zero_mul, add_zero, pow_zero]; exact le_refl' 1
  | succ k ih =>
    rw [ofNat_succ, pow_succ]
    have h1h : 0 ≤ 1 + h := add_nonneg zero_le_one hh
    have hstep := mul_le_mul_of_nonneg_right ih h1h
    have hexp : (1 + ofNat k * h) * (1 + h) =
        1 + (ofNat k + 1) * h + (ofNat k * h) * h := by
      rw [left_distrib', mul_one, right_distrib, one_mul', right_distrib, one_mul',
          add_assoc', add_assoc']
      congr 1
      rw [← add_assoc']
    have hsq : 0 ≤ (ofNat k * h) * h :=
      mul_nonneg' (mul_nonneg' (ofNat_nonneg k) hh) hh
    have hle : 1 + (ofNat k + 1) * h ≤ 1 + (ofNat k + 1) * h + (ofNat k * h) * h := by
      have := add_le_add_left' hsq (1 + (ofNat k + 1) * h)
      rw [add_zero] at this; exact this
    rw [← hexp] at hle
    exact le_trans' hle hstep

/-! ### Finite sums over `Nat` and `Fin n` -/

def natSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => natSum f n + f n

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = 0 := rfl
@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) : natSum f (n + 1) = natSum f n + f n := rfl

theorem natSum_congr {f g : Nat → R} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum_succ]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem natSum_add (f g : Nat → R) (n : Nat) :
    natSum (fun k => f k + g k) n = natSum f n + natSum g n := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih =>
    simp only [natSum_succ, ih]
    exact add_add_add_comm _ _ _ _

theorem natSum_sub (f g : Nat → R) (n : Nat) :
    natSum (fun k => f k - g k) n = natSum f n - natSum g n := by
  induction n with
  | zero => simp [sub_zero]
  | succ k ih =>
    rw [natSum_succ, natSum_succ, natSum_succ, ih, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add_rev]
    exact add_add_add_comm _ _ _ _

theorem natSum_smul (c : R) (f : Nat → R) (n : Nat) :
    natSum (fun k => c * f k) n = c * natSum f n := by
  induction n with
  | zero => simp [mul_zero]
  | succ k ih => simp only [natSum_succ, ih, left_distrib']

theorem natSum_zero_fn (n : Nat) : natSum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, ih, add_zero]

theorem natSum_le {f g : Nat → R} (n : Nat) (h : ∀ k, k < n → f k ≤ g k) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih =>
    exact add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem natSum_nonneg {f : Nat → R} (n : Nat) (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ natSum f n := by
  rw [← natSum_zero_fn n]
  exact natSum_le n h

theorem natSum_mono_index {f : Nat → R} (hf : ∀ k, 0 ≤ f k) {m n : Nat} (hmn : m ≤ n) :
    natSum f m ≤ natSum f n := by
  induction hmn with
  | refl => exact le_refl' _
  | @step k _ ih =>
    have h1 := add_le_add_left' (hf k) (natSum f k)
    rw [add_zero] at h1
    exact le_trans' ih h1

theorem natSum_shift (f : Nat → R) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [natSum_succ, natSum_zero, zero_add', add_zero]
  | succ k ih => rw [natSum_succ, ih, natSum_succ, add_assoc']

theorem natSum_geom (δ : R) (n : Nat) :
    (1 - δ) * natSum (fun t => pow δ t) n = 1 - pow δ n := by
  induction n with
  | zero => simp [natSum_zero, mul_zero, pow_zero, sub_self]
  | succ k ih =>
    rw [natSum_succ, left_distrib', ih, pow_succ]
    rw [sub_mul, one_mul', sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc
      (1 + -pow δ k) + (pow δ k + -(δ * pow δ k))
        = 1 + ((-pow δ k + pow δ k) + -(δ * pow δ k)) := by
          rw [add_assoc', ← add_assoc' (-pow δ k)]
      _ = 1 + (0 + -(δ * pow δ k)) := by rw [neg_add]
      _ = 1 + -(pow δ k * δ) := by rw [zero_add', mul_comm' δ (pow δ k)]

theorem natSum_absVal (f : Nat → R) (n : Nat) :
    absVal (natSum f n) ≤ natSum (fun k => absVal (f k)) n := by
  induction n with
  | zero => simp only [natSum_zero, absVal_of_nonneg (le_refl' (0 : R))]; exact le_refl' 0
  | succ k ih =>
    rw [natSum_succ, natSum_succ]
    exact le_trans' (absVal_add _ _) (add_le_add ih (le_refl' _))

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

@[simp] theorem finSum_zero (f : Fin 0 → R) : finSum f = 0 := rfl
@[simp] theorem finSum_succ {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih =>
    simp only [finSum_succ, ih]
    exact add_add_add_comm _ _ _ _

theorem finSum_smul {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [mul_zero]
  | succ k ih => simp only [finSum_succ, ih, left_distrib']

theorem finSum_const {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = ofNat n * c := by
  induction n with
  | zero => simp [ofNat_zero, zero_mul]
  | succ k ih =>
    simp only [finSum_succ, ih, ofNat_succ, right_distrib, one_mul']

theorem finSum_le {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  have h0 : finSum (fun _ : Fin n => (0 : R)) = 0 := by rw [finSum_const, mul_zero]
  rw [← h0]; exact finSum_le h

private theorem castSucc_ne_last {k : Nat} (j : Fin k) : j.castSucc ≠ Fin.last k :=
  fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)

theorem finSum_pos_of_pos {n : Nat} {f : Fin n → R} (i : Fin n)
    (hnonneg : ∀ j, 0 ≤ f j) (hi : 0 < f i) : 0 < finSum f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum_succ]
    refine Fin.lastCases (motive := fun i => 0 < f i → 0 < (finSum fun j : Fin k => f j.castSucc) + f (Fin.last k)) ?_ ?_ i hi
    · intro hi'
      exact add_pos_of_nonneg_of_pos (finSum_nonneg (fun j => hnonneg j.castSucc)) hi'
    · intro j hj
      exact add_pos_of_pos_of_nonneg
        (ih j (fun m => hnonneg m.castSucc) hj) (hnonneg (Fin.last k))

theorem finSum_split {n : Nat} (f : Fin n → R) (i : Fin n) :
    finSum f = f i + finSum (fun j : Fin n => if j = i then 0 else f j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum_succ]
    refine Fin.lastCases (motive := fun i =>
      (finSum fun j : Fin k => f j.castSucc) + f (Fin.last k) =
        f i + ((finSum fun j : Fin k => if j.castSucc = i then 0 else f j.castSucc) +
          if Fin.last k = i then 0 else f (Fin.last k))) ?_ ?_ i
    · have h1 : finSum (fun j : Fin k => if j.castSucc = Fin.last k then (0 : R) else f j.castSucc) =
          finSum (fun j : Fin k => f j.castSucc) := by
        apply finSum_congr; intro j
        simp [castSucc_ne_last j]
      have h2 : (if Fin.last k = Fin.last k then (0 : R) else f (Fin.last k)) = 0 := by simp
      rw [h1, h2, add_zero, add_comm']
    · intro j
      have hne : Fin.last k ≠ j.castSucc := (castSucc_ne_last j).symm
      have h2 : (if Fin.last k = j.castSucc then (0 : R) else f (Fin.last k)) = f (Fin.last k) := by
        simp [hne]
      rw [h2]
      have hsub := ih (fun m : Fin k => f m.castSucc) j
      have hcongr : finSum (fun m : Fin k => if m.castSucc = j.castSucc then (0 : R) else f m.castSucc) =
          finSum (fun m : Fin k => if m = j then 0 else f m.castSucc) := by
        apply finSum_congr; intro m
        by_cases hm : m = j
        · simp [hm]
        · have hne' : m.castSucc ≠ j.castSucc := fun h => hm (Fin.castSucc_inj.mp h)
          simp [hm, hne']
      rw [hcongr, hsub, add_assoc']

theorem finSum_sub_single {n : Nat} (f : Fin n → R) (i : Fin n) :
    finSum (fun j : Fin n => if j = i then 0 else f j) = finSum f - f i := by
  have h := finSum_split f i
  apply add_left_cancel (a := f i)
  rw [← h, add_comm', sub_add_cancel]

/-- Sum of `f` over all `j ≠ i`. -/
def finSumOther {n : Nat} (f : Fin n → R) (i : Fin n) : R :=
  finSum (fun j : Fin n => if j = i then 0 else f j)

theorem finSum_eq_self_add_other {n : Nat} (f : Fin n → R) (i : Fin n) :
    finSum f = f i + finSumOther f i :=
  finSum_split f i

theorem finSumOther_pos {n : Nat} {f : Fin n → R} (i j : Fin n) (hji : j ≠ i)
    (hnonneg : ∀ k, 0 ≤ f k) (hj : 0 < f j) : 0 < finSumOther f i := by
  unfold finSumOther
  apply finSum_pos_of_pos j
  · intro k; split
    · exact le_refl' 0
    · exact hnonneg k
  · simp [hji]; exact hj

theorem finSumOther_smul {n : Nat} (c : R) (f : Fin n → R) (i : Fin n) :
    finSumOther (fun j => c * f j) i = c * finSumOther f i := by
  unfold finSumOther
  rw [← finSum_smul]
  apply finSum_congr; intro j; split
  · rw [mul_zero]
  · rfl

theorem finSumOther_le {n : Nat} {f g : Fin n → R} (i : Fin n)
    (h : ∀ j, j ≠ i → f j ≤ g j) : finSumOther f i ≤ finSumOther g i := by
  unfold finSumOther
  apply finSum_le; intro j; split
  · exact le_refl' 0
  · rename_i hji; exact h j hji

theorem finSum_two (f : Fin 2 → R) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp only [finSum_succ, finSum_zero, zero_add']
  rfl

end Basic
end OrderedField

/-! ### Dedekind-Complete Ordered Fields and Infinite Discounted Averages -/

class CompleteOrderedField (R : Type) extends OrderedField R where
  exists_lub : ∀ (S : R → Prop), (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ s, (∀ x, S x → x ≤ s) ∧ (∀ b, (∀ x, S x → x ≤ b) → s ≤ b)

namespace CompleteOrderedField
open OrderedField

section Analysis
variable {R : Type} [CompleteOrderedField R]

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  apply Classical.byContradiction; intro h
  have hle : ∀ n : Nat, ofNat n ≤ x := by
    intro n
    apply Classical.byContradiction; intro hlt
    exact h ⟨n, lt_of_not_le hlt⟩
  let S : R → Prop := fun y => ∃ n : Nat, y = ofNat n
  have hne : ∃ y, S y := ⟨0, ⟨0, rfl⟩⟩
  have hbd : ∃ b, ∀ y, S y → y ≤ b := ⟨x, fun y ⟨n, hn⟩ => hn ▸ hle n⟩
  obtain ⟨s, hub, hleast⟩ := CompleteOrderedField.exists_lub S hne hbd
  have hnotub : ¬ (∀ y, S y → y ≤ s - 1) := by
    intro hall
    have hs := hleast (s - 1) hall
    exact not_le_of_lt (sub_lt_self zero_lt_one) hs
  have hex : ∃ y, S y ∧ ¬ y ≤ s - 1 := by
    apply Classical.byContradiction; intro hall
    apply hnotub; intro y hy
    apply Classical.byContradiction; intro hny; exact hall ⟨y, hy, hny⟩
  obtain ⟨y, ⟨n, rfl⟩, hny⟩ := hex
  have hlt : s - 1 < ofNat n := lt_of_not_le hny
  have hlt1 : s < ofNat (n + 1) := by
    have := add_lt_add_right hlt 1
    rw [sub_add_cancel, ← ofNat_succ] at this
    exact this
  exact not_le_of_lt hlt1 (hub (ofNat (n + 1)) ⟨n + 1, rfl⟩)

private theorem pow_mul_pow_eq_one {a b : R} (hab : a * b = 1) (T : Nat) :
    pow a T * pow b T = 1 := by
  induction T with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      (pow a k * a) * (pow b k * b)
        = (pow a k * pow b k) * (a * b) := by
          rw [mul_assoc', ← mul_assoc' a (pow b k) b,
              mul_comm' a (pow b k), mul_assoc' (pow b k) a b,
              ← mul_assoc']
      _ = 1 * 1 := by rw [ih, hab]
      _ = 1 := mul_one 1

theorem pow_tendsto_zero {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : R} (hε : 0 < ε) :
    ∃ N : Nat, ∀ T, N ≤ T → pow δ T < ε := by
  by_cases hδ0 : δ = 0
  · refine ⟨1, fun T hT => ?_⟩
    cases T with
    | zero => exact absurd hT (by decide)
    | succ k => rw [pow_succ, hδ0, mul_zero]; exact hε
  · have hδpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hδ0)
    have h1mδ : 0 < 1 - δ := sub_pos.mpr h1
    let h : R := (1 - δ) / δ
    have hh : 0 < h := div_pos h1mδ hδpos
    have h1ph : (1 + h) * δ = 1 := by
      rw [right_distrib, one_mul', mul_div_cancel (ne_of_gt hδpos), add_comm', sub_add_cancel]
    obtain ⟨N, hN⟩ := archimedean (1 / (ε * h))
    refine ⟨N, fun T hT => ?_⟩
    have hpos_pow : 0 < pow δ T := pow_pos hδpos T
    have hprod : pow (1 + h) T * pow δ T = 1 := pow_mul_pow_eq_one h1ph T
    have hleN : (ofNat N : R) ≤ ofNat T := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
      rw [ofNat_add]
      have := add_le_add_left' (ofNat_nonneg (R := R) k) (ofNat N)
      rw [add_zero] at this; exact this
    have h1_lt : 1 / ε < pow (1 + h) T := by
      have hA : 1 / ε < ofNat N * h := by
        have := (div_lt_iff (mul_pos hε hh)).mp hN
        rw [← mul_assoc', mul_comm' (ofNat N) ε, mul_assoc', mul_comm' ε (ofNat N * h)] at this
        exact (div_lt_iff hε).mpr this
      have hB : ofNat N * h ≤ ofNat T * h :=
        mul_le_mul_of_nonneg_right hleN (le_of_lt hh)
      have hC : ofNat T * h < 1 + ofNat T * h := by
        have := add_lt_add_right zero_lt_one (ofNat T * h)
        rw [zero_add'] at this; exact this
      exact lt_of_lt_of_le (lt_of_lt_of_le hA (le_trans' hB (le_of_lt hC)))
        (bernoulli (le_of_lt hh) T)
    have hmul := mul_lt_mul_of_pos_right h1_lt hpos_pow
    rw [hprod] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul hε
    rw [← mul_assoc', div_mul_cancel (ne_of_gt hε), one_mul', mul_one] at hmul2
    exact hmul2

/-- Genuine ε-N definition of the discounted average `(1 - δ) ∑_{t=0}^∞ δ^t f(t) = L`. -/
def HasDiscAvg (δ : R) (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ T, N ≤ T →
    absVal ((1 - δ) * natSum (fun t => pow δ t * f t) T - L) < ε

theorem hasDiscAvg_unique {δ : R} {f : Nat → R} {L1 L2 : R}
    (h1 : HasDiscAvg δ f L1) (h2 : HasDiscAvg δ f L2) : L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < absVal (L1 - L2) :=
    lt_of_le_of_ne (absVal_nonneg _) (fun h => hne (sub_eq_zero.mp (absVal_eq_zero.mp h.symm)))
  have hhalf : 0 < absVal (L1 - L2) / 2 := div_pos hpos two_pos
  obtain ⟨N1, hN1⟩ := h1 _ hhalf
  obtain ⟨N2, hN2⟩ := h2 _ hhalf
  let T := max N1 N2
  have hT1 := hN1 T (Nat.le_max_left N1 N2)
  have hT2 := hN2 T (Nat.le_max_right N1 N2)
  let s := (1 - δ) * natSum (fun t => pow δ t * f t) T
  have htri : absVal (L1 - L2) ≤ absVal (s - L1) + absVal (s - L2) := by
    have heq : L1 - L2 = -(s - L1) + (s - L2) := by
      rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc',
          ← add_assoc' (-s) s (-L2), neg_add, zero_add']
    rw [heq]
    have := absVal_add (-(s - L1)) (s - L2)
    rw [absVal_neg] at this; exact this
  have hsum : absVal (s - L1) + absVal (s - L2) < absVal (L1 - L2) := by
    have hlt := add_lt_add hT1 hT2
    rw [add_halves] at hlt; exact hlt
  exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

/-- Every bounded sequence has a discounted average limit when `0 ≤ δ < 1`. -/
theorem exists_hasDiscAvg {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f : Nat → R} {a b : R} (hf : ∀ t, a ≤ f t ∧ f t ≤ b) :
    ∃ L, HasDiscAvg δ f L := by
  let S_seq : Nat → R := fun T => (1 - δ) * natSum (fun t => pow δ t * (f t - a)) T
  have h1mδ : 0 < 1 - δ := sub_pos.mpr h1
  have hterm_nonneg : ∀ t, 0 ≤ pow δ t * (f t - a) := fun t =>
    mul_nonneg' (pow_nonneg h0 t) (sub_nonneg.mpr (hf t).1)
  have hmono : ∀ m n, m ≤ n → S_seq m ≤ S_seq n := fun m n hmn =>
    mul_le_mul_of_nonneg_left (natSum_mono_index hterm_nonneg hmn) (le_of_lt h1mδ)
  have hab : 0 ≤ b - a := sub_nonneg.mpr (le_trans' (hf 0).1 (hf 0).2)
  have hbd_seq : ∀ T, S_seq T ≤ b - a := by
    intro T
    have h1' : natSum (fun t => pow δ t * (f t - a)) T ≤
        natSum (fun t => pow δ t * (b - a)) T :=
      natSum_le T (fun t _ => mul_le_mul_of_nonneg_left (sub_le_sub (hf t).2 (le_refl' a)) (pow_nonneg h0 t))
    have h2' : natSum (fun t => pow δ t * (b - a)) T =
        (b - a) * natSum (fun t => pow δ t) T := by
      rw [← natSum_smul]
      exact natSum_congr T (fun t _ => mul_comm' (pow δ t) (b - a))
    calc
      S_seq T ≤ (1 - δ) * ((b - a) * natSum (fun t => pow δ t) T) :=
        mul_le_mul_of_nonneg_left (h2' ▸ h1') (le_of_lt h1mδ)
      _ = (b - a) * ((1 - δ) * natSum (fun t => pow δ t) T) := by
        rw [← mul_assoc', mul_comm' (1 - δ) (b - a), mul_assoc']
      _ = (b - a) * (1 - pow δ T) := by rw [natSum_geom]
      _ ≤ (b - a) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hab
        rw [← sub_nonneg]
        have : 1 - (1 - pow δ T) = pow δ T := by
          rw [sub_eq_add_neg, neg_sub, add_comm', sub_add_cancel]
        rw [this]; exact pow_nonneg h0 T
      _ = b - a := mul_one _
  let SetS : R → Prop := fun y => ∃ T : Nat, y = S_seq T
  obtain ⟨L', hub, hleast⟩ := CompleteOrderedField.exists_lub SetS ⟨S_seq 0, ⟨0, rfl⟩⟩
    ⟨b - a, fun y ⟨T, hT⟩ => hT ▸ hbd_seq T⟩
  refine ⟨a + L', fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := div_pos hε two_pos
  have hnotub : ¬ (∀ y, SetS y → y ≤ L' - ε / 2) := by
    intro hall
    exact not_le_of_lt (sub_lt_self hε2) (hleast (L' - ε / 2) hall)
  have hex1 : ∃ N1 : Nat, L' - ε / 2 < S_seq N1 := by
    apply Classical.byContradiction; intro hall
    apply hnotub; intro y ⟨T, hT⟩
    rw [hT]
    apply Classical.byContradiction; intro hny; exact hall ⟨T, lt_of_not_le hny⟩
  obtain ⟨N1, hN1⟩ := hex1
  have ha1 : 0 < absVal a + 1 := add_pos_of_nonneg_of_pos (absVal_nonneg a) zero_lt_one
  obtain ⟨N2, hN2⟩ := pow_tendsto_zero h0 h1 (div_pos hε2 ha1)
  refine ⟨max N1 N2, fun T hT => ?_⟩
  have hT1 : N1 ≤ T := Nat.le_trans (Nat.le_max_left N1 N2) hT
  have hT2 : N2 ≤ T := Nat.le_trans (Nat.le_max_right N1 N2) hT
  have hdecomp : (1 - δ) * natSum (fun t => pow δ t * f t) T =
      a * (1 - pow δ T) + S_seq T := by
    have hsum : natSum (fun t => pow δ t * f t) T =
        natSum (fun t => a * pow δ t) T + natSum (fun t => pow δ t * (f t - a)) T := by
      rw [← natSum_add]
      exact natSum_congr T (fun t _ => by
        rw [mul_sub, mul_comm' a (pow δ t), add_comm', sub_add_cancel])
    rw [hsum, left_distrib', natSum_smul, ← mul_assoc', mul_comm' (1 - δ) a, mul_assoc',
        natSum_geom]
  have hdiff : (1 - δ) * natSum (fun t => pow δ t * f t) T - (a + L') =
      (S_seq T - L') + -(a * pow δ T) := by
    rw [hdecomp, mul_sub, mul_one]
    rw [sub_eq_add_neg, neg_add_rev, sub_eq_add_neg, sub_eq_add_neg]
    calc
      ((a + -(a * pow δ T)) + S_seq T) + (-a + -L')
        = ((a + -(a * pow δ T)) + -a) + (S_seq T + -L') := add_add_add_comm _ _ _ _
      _ = (a + (-(a * pow δ T) + -a)) + (S_seq T + -L') := by rw [add_assoc' a (-(a * pow δ T)) (-a)]
      _ = (a + (-a + -(a * pow δ T))) + (S_seq T + -L') := by rw [add_comm' (-(a * pow δ T)) (-a)]
      _ = ((a + -a) + -(a * pow δ T)) + (S_seq T + -L') := by rw [← add_assoc' a (-a) (-(a * pow δ T))]
      _ = (S_seq T + -L') + -(a * pow δ T) := by
          rw [add_neg, zero_add', add_comm']
  rw [hdiff]
  have hpart1 : absVal (S_seq T - L') < ε / 2 := by
    rw [absVal_lt_iff]
    refine ⟨?_, ?_⟩
    · have hlt := lt_of_lt_of_le hN1 (hmono N1 T hT1)
      have := add_lt_add_right hlt (-L')
      have hL : (L' - ε / 2) + -L' = -(ε / 2) := by
        rw [sub_eq_add_neg, add_comm' L', add_assoc', add_neg, add_zero]
      rw [hL] at this; exact this
    · exact lt_of_le_of_lt (sub_nonpos.mpr (hub (S_seq T) ⟨T, rfl⟩)) hε2
  have hpart2 : absVal (-(a * pow δ T)) < ε / 2 := by
    rw [absVal_neg, absVal_mul, absVal_of_nonneg (pow_nonneg h0 T)]
    have hpow := hN2 T hT2
    have h1' : absVal a * pow δ T ≤ (absVal a + 1) * pow δ T :=
      mul_le_mul_of_nonneg_right (by
        have := add_le_add_left' zero_le_one (absVal a); rw [add_zero] at this; exact this)
        (pow_nonneg h0 T)
    have h2' : (absVal a + 1) * pow δ T < ε / 2 := by
      have := mul_lt_mul_of_pos_left hpow ha1
      rw [div_mul_cancel (ne_of_gt ha1)] at this; exact this
    exact lt_of_le_of_lt h1' h2'
  exact lt_of_le_of_lt (absVal_add _ _) (add_halves ε ▸ add_lt_add hpart1 hpart2)

/-- The discounted average functional `(1 - δ) ∑_{t=0}^∞ δ^t f(t)`. -/
noncomputable def discAvg (δ : R) (f : Nat → R) : R :=
  letI := Classical.propDecidable
  if h : ∃ L, HasDiscAvg δ f L then Classical.choose h else 0

theorem hasDiscAvg_discAvg {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f : Nat → R} {a b : R} (hf : ∀ t, a ≤ f t ∧ f t ≤ b) :
    HasDiscAvg δ f (discAvg δ f) := by
  have hex := exists_hasDiscAvg h0 h1 hf
  unfold discAvg
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem discAvg_eq_of_hasDiscAvg {δ : R} {f : Nat → R} {L : R}
    (h : HasDiscAvg δ f L) : discAvg δ f = L := by
  have hex : ∃ L', HasDiscAvg δ f L' := ⟨L, h⟩
  unfold discAvg
  simp only [hex, ↓reduceDIte]
  exact hasDiscAvg_unique (Classical.choose_spec hex) h

theorem hasDiscAvg_const {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : R) :
    HasDiscAvg δ (fun _ => c) c := by
  intro ε hε
  have hc1 : 0 < absVal c + 1 := add_pos_of_nonneg_of_pos (absVal_nonneg c) zero_lt_one
  obtain ⟨N, hN⟩ := pow_tendsto_zero h0 h1 (div_pos hε hc1)
  refine ⟨N, fun T hT => ?_⟩
  have hsum : natSum (fun t => pow δ t * c) T = c * natSum (fun t => pow δ t) T := by
    rw [← natSum_smul]
    exact natSum_congr T (fun t _ => mul_comm' (pow δ t) c)
  have hval : (1 - δ) * natSum (fun t => pow δ t * c) T - c = -(c * pow δ T) := by
    rw [hsum, ← mul_assoc', mul_comm' (1 - δ) c, mul_assoc', natSum_geom, mul_sub, mul_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc', add_comm' (-(c * pow δ T)) (-c),
        ← add_assoc', add_neg, zero_add']
  rw [hval, absVal_neg, absVal_mul, absVal_of_nonneg (pow_nonneg h0 T)]
  have hle : absVal c * pow δ T ≤ (absVal c + 1) * pow δ T :=
    mul_le_mul_of_nonneg_right (by
      have := add_le_add_left' zero_le_one (absVal c); rw [add_zero] at this; exact this)
      (pow_nonneg h0 T)
  have hlt := mul_lt_mul_of_pos_left (hN T hT) hc1
  rw [div_mul_cancel (ne_of_gt hc1)] at hlt
  exact lt_of_le_of_lt hle hlt

theorem discAvg_const {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : R) :
    discAvg δ (fun _ => c) = c :=
  discAvg_eq_of_hasDiscAvg (hasDiscAvg_const h0 h1 c)

theorem hasDiscAvg_bellman {δ : R} (h0 : 0 ≤ δ) (_h1 : δ < 1)
    {f : Nat → R} {Ltail : R}
    (htail : HasDiscAvg δ (fun t => f (t + 1)) Ltail) :
    HasDiscAvg δ f ((1 - δ) * f 0 + δ * Ltail) := by
  intro ε hε
  by_cases hδ0 : δ = 0
  · refine ⟨1, fun T hT => ?_⟩
    cases T with
    | zero => exact absurd hT (Nat.not_succ_le_zero 0)
    | succ k =>
      have hshift : natSum (fun t => pow δ t * f t) (k + 1) = f 0 := by
        rw [natSum_shift, pow_zero, one_mul']
        have hzero : natSum (fun t => pow δ (t + 1) * f (t + 1)) k = 0 := by
          rw [← natSum_zero_fn k]
          exact natSum_congr k (fun t _ => by rw [pow_succ, hδ0, mul_zero, zero_mul])
        rw [hzero, add_zero]
      rw [hshift, hδ0, zero_mul, add_zero, sub_self, absVal_of_nonneg (le_refl' 0)]
      exact hε
  · have hδpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hδ0)
    obtain ⟨N, hN⟩ := htail (ε / δ) (div_pos hε hδpos)
    refine ⟨N + 1, fun T hT => ?_⟩
    cases T with
    | zero => exact absurd hT (Nat.not_succ_le_zero N)
    | succ k =>
      have hk : N ≤ k := Nat.le_of_succ_le_succ hT
      have hshift : (1 - δ) * natSum (fun t => pow δ t * f t) (k + 1) =
          (1 - δ) * f 0 + δ * ((1 - δ) * natSum (fun t => pow δ t * f (t + 1)) k) := by
        rw [natSum_shift, pow_zero, one_mul', left_distrib']
        congr 1
        have hfac : natSum (fun t => pow δ (t + 1) * f (t + 1)) k =
            δ * natSum (fun t => pow δ t * f (t + 1)) k := by
          rw [← natSum_smul]
          exact natSum_congr k (fun t _ => by
            rw [pow_succ, mul_comm' (pow δ t) δ, mul_assoc'])
        rw [hfac, ← mul_assoc', mul_comm' (1 - δ) δ, mul_assoc']
      rw [hshift]
      have hdiff : ((1 - δ) * f 0 + δ * ((1 - δ) * natSum (fun t => pow δ t * f (t + 1)) k)) -
          ((1 - δ) * f 0 + δ * Ltail) =
          δ * ((1 - δ) * natSum (fun t => pow δ t * f (t + 1)) k - Ltail) := by
        rw [mul_sub, sub_eq_add_neg, neg_add_rev, add_add_add_comm, add_neg, zero_add',
            ← sub_eq_add_neg]
      rw [hdiff, absVal_mul, absVal_of_nonneg h0]
      have hlt := mul_lt_mul_of_pos_left (hN k hk) hδpos
      rw [div_mul_cancel (ne_of_gt hδpos)] at hlt
      exact hlt

theorem discAvg_bellman {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f : Nat → R} {a b : R} (hf : ∀ t, a ≤ f t ∧ f t ≤ b) :
    discAvg δ f = (1 - δ) * f 0 + δ * discAvg δ (fun t => f (t + 1)) := by
  have htail := hasDiscAvg_discAvg h0 h1 (f := fun t => f (t + 1)) (fun t => hf (t + 1))
  exact discAvg_eq_of_hasDiscAvg (hasDiscAvg_bellman h0 h1 htail)

theorem discAvg_mono {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f g : Nat → R} {af bf ag bg : R}
    (hf : ∀ t, af ≤ f t ∧ f t ≤ bf) (hg : ∀ t, ag ≤ g t ∧ g t ≤ bg)
    (hle : ∀ t, f t ≤ g t) :
    discAvg δ f ≤ discAvg δ g := by
  apply Classical.byContradiction; intro hnot
  have hlt : discAvg δ g < discAvg δ f := lt_of_not_le hnot
  have hpos : 0 < discAvg δ f - discAvg δ g := sub_pos.mpr hlt
  have hhalf : 0 < (discAvg δ f - discAvg δ g) / 2 := div_pos hpos two_pos
  obtain ⟨N1, hN1⟩ := hasDiscAvg_discAvg h0 h1 hf _ hhalf
  obtain ⟨N2, hN2⟩ := hasDiscAvg_discAvg h0 h1 hg _ hhalf
  let T := max N1 N2
  have h1' := (absVal_lt_iff.mp (hN1 T (Nat.le_max_left N1 N2))).1
  have h2' := (absVal_lt_iff.mp (hN2 T (Nat.le_max_right N1 N2))).2
  let sf := (1 - δ) * natSum (fun t => pow δ t * f t) T
  let sg := (1 - δ) * natSum (fun t => pow δ t * g t) T
  have hsf_le_sg : sf ≤ sg := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (sub_pos.mpr h1))
    exact natSum_le T (fun t _ => mul_le_mul_of_nonneg_left (hle t) (pow_nonneg h0 t))
  have hA : discAvg δ f - (discAvg δ f - discAvg δ g) / 2 < sf := by
    have := add_lt_add_right h1' (discAvg δ f)
    rw [sub_add_cancel, add_comm'] at this; exact this
  have hB : sg < discAvg δ g + (discAvg δ f - discAvg δ g) / 2 := by
    have := add_lt_add_right h2' (discAvg δ g)
    rw [sub_add_cancel, add_comm'] at this; exact this
  have hmid : discAvg δ g + (discAvg δ f - discAvg δ g) / 2 =
      discAvg δ f - (discAvg δ f - discAvg δ g) / 2 := by
    apply add_right_cancel (c := (discAvg δ f - discAvg δ g) / 2)
    rw [sub_add_cancel, add_assoc', add_halves, add_comm', sub_add_cancel]
  rw [hmid] at hB
  exact lt_irrefl _ (lt_trans hA (lt_of_le_of_lt hsf_le_sg hB))

theorem discAvg_tail_le {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f g : Nat → R} {a b : R}
    (hf : ∀ t, a ≤ f t ∧ f t ≤ b) (hg : ∀ t, a ≤ g t ∧ g t ≤ b)
    (T : Nat) (hagree : ∀ t, t < T → f t = g t) :
    discAvg δ f ≤ discAvg δ g + pow δ T * (b - a) := by
  induction T generalizing f g with
  | zero =>
    rw [pow_zero, one_mul']
    have hfa : discAvg δ f ≤ b := by
      rw [← discAvg_const h0 h1 b]
      exact discAvg_mono h0 h1 hf (fun _ => ⟨le_refl' b, le_refl' b⟩) (fun t => (hf t).2)
    have hga : a ≤ discAvg δ g := by
      rw [← discAvg_const h0 h1 a]
      exact discAvg_mono h0 h1 (fun _ => ⟨le_refl' a, le_refl' a⟩) hg (fun t => (hg t).1)
    have h1' := add_le_add_right hga (b - a)
    rw [add_comm' a (b - a), sub_add_cancel] at h1'
    exact le_trans' hfa h1'
  | succ k ih =>
    rw [discAvg_bellman h0 h1 hf, discAvg_bellman h0 h1 hg]
    have hf0 : f 0 = g 0 := hagree 0 (Nat.zero_lt_succ k)
    rw [hf0]
    have htail := ih (f := fun t => f (t + 1)) (g := fun t => g (t + 1))
      (fun t => hf (t + 1)) (fun t => hg (t + 1))
      (fun t ht => hagree (t + 1) (Nat.succ_lt_succ ht))
    have hmul := mul_le_mul_of_nonneg_left htail h0
    rw [left_distrib', ← mul_assoc', mul_comm' δ (pow δ k), ← pow_succ] at hmul
    have hadd := add_le_add_left' hmul ((1 - δ) * g 0)
    rw [← add_assoc'] at hadd
    exact hadd

theorem hasDiscAvg_add {δ : R} {f g : Nat → R} {Lf Lg : R}
    (hf : HasDiscAvg δ f Lf) (hg : HasDiscAvg δ g Lg) :
    HasDiscAvg δ (fun t => f t + g t) (Lf + Lg) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (div_pos hε two_pos)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (div_pos hε two_pos)
  refine ⟨max N1 N2, fun T hT => ?_⟩
  have hsum : natSum (fun t => pow δ t * (f t + g t)) T =
      natSum (fun t => pow δ t * f t) T + natSum (fun t => pow δ t * g t) T := by
    rw [← natSum_add]
    exact natSum_congr T (fun t _ => left_distrib' _ _ _)
  rw [hsum, left_distrib']
  have hdiff : ((1 - δ) * natSum (fun t => pow δ t * f t) T +
      (1 - δ) * natSum (fun t => pow δ t * g t) T) - (Lf + Lg) =
      ((1 - δ) * natSum (fun t => pow δ t * f t) T - Lf) +
      ((1 - δ) * natSum (fun t => pow δ t * g t) T - Lg) := by
    rw [sub_eq_add_neg, neg_add_rev, sub_eq_add_neg, sub_eq_add_neg]
    exact add_add_add_comm _ _ _ _
  rw [hdiff]
  exact lt_of_le_of_lt (absVal_add _ _) (add_halves ε ▸ add_lt_add
    (hN1 T (Nat.le_trans (Nat.le_max_left N1 N2) hT))
    (hN2 T (Nat.le_trans (Nat.le_max_right N1 N2) hT)))

theorem hasDiscAvg_smul {δ : R} (c : R) {f : Nat → R} {Lf : R}
    (hf : HasDiscAvg δ f Lf) :
    HasDiscAvg δ (fun t => c * f t) (c * Lf) := by
  intro ε hε
  have hc1 : 0 < absVal c + 1 := add_pos_of_nonneg_of_pos (absVal_nonneg c) zero_lt_one
  obtain ⟨N, hN⟩ := hf (ε / (absVal c + 1)) (div_pos hε hc1)
  refine ⟨N, fun T hT => ?_⟩
  have hsum : natSum (fun t => pow δ t * (c * f t)) T =
      c * natSum (fun t => pow δ t * f t) T := by
    rw [← natSum_smul]
    exact natSum_congr T (fun t _ => by rw [← mul_assoc', mul_comm' (pow δ t) c, mul_assoc'])
  rw [hsum, ← mul_assoc', mul_comm' (1 - δ) c, mul_assoc', ← mul_sub, absVal_mul]
  have hle : absVal c * absVal ((1 - δ) * natSum (fun t => pow δ t * f t) T - Lf) ≤
      (absVal c + 1) * absVal ((1 - δ) * natSum (fun t => pow δ t * f t) T - Lf) :=
    mul_le_mul_of_nonneg_right (by
      have := add_le_add_left' zero_le_one (absVal c); rw [add_zero] at this; exact this)
      (absVal_nonneg _)
  have hlt := mul_lt_mul_of_pos_left (hN T hT) hc1
  rw [div_mul_cancel (ne_of_gt hc1)] at hlt
  exact lt_of_le_of_lt hle hlt

theorem discAvg_add {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {f g : Nat → R} {af bf ag bg : R}
    (hf : ∀ t, af ≤ f t ∧ f t ≤ bf) (hg : ∀ t, ag ≤ g t ∧ g t ≤ bg) :
    discAvg δ (fun t => f t + g t) = discAvg δ f + discAvg δ g :=
  discAvg_eq_of_hasDiscAvg (hasDiscAvg_add (hasDiscAvg_discAvg h0 h1 hf) (hasDiscAvg_discAvg h0 h1 hg))

theorem discAvg_smul {δ : R} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : R)
    {f : Nat → R} {af bf : R} (hf : ∀ t, af ≤ f t ∧ f t ≤ bf) :
    discAvg δ (fun t => c * f t) = c * discAvg δ f :=
  discAvg_eq_of_hasDiscAvg (hasDiscAvg_smul c (hasDiscAvg_discAvg h0 h1 hf))

theorem discAvg_congr {δ : R} {f g : Nat → R} (h : ∀ t, f t = g t) :
    discAvg δ f = discAvg δ g := by
  have hfun : f = g := funext h
  rw [hfun]

end Analysis
end CompleteOrderedField

/-! ### Concrete instance: `OrderedField Rat` (non-vacuity check) -/

instance : OrderedField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := Rat.inv
  le := (· ≤ ·)
  lt := (· < ·)
  zero_ne_one := by decide
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := fun a => by rw [Rat.add_comm]; exact Rat.add_neg_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  inv_zero := Rat.inv_zero
  le_refl := fun a => Rat.le_refl
  le_trans := fun _ _ _ h1 h2 => Rat.le_trans h1 h2
  le_antisymm := fun _ _ h1 h2 => Rat.le_antisymm h1 h2
  le_total := fun a b => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, fun hba => Rat.not_le.mpr h hba⟩
    · intro ⟨_, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun a b c h => by
    rw [Rat.add_comm c a, Rat.add_comm c b]
    exact Rat.add_le_add_right.mpr h
  mul_nonneg := fun _ _ h1 h2 => Rat.mul_nonneg h1 h2

end Tragedy
