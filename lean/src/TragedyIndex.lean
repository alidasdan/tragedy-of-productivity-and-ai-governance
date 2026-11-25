import OrderedField

/-!
# Tragedy Index and Section 3.6 / Table 3 Arithmetic

Formalizes every mathematical and arithmetic claim of Section 3.6 and Table 3 of
the paper:
- **Existence and uniqueness of positive fifth roots** in any `CompleteOrderedField R`
  (proved from Dedekind completeness — no external library or axioms).
- Exact grade-to-intensity map (`Absent ↦ 0, Low ↦ 10, Medium ↦ 100, High ↦ 1000, Extreme ↦ 10000`).
- Product identity `∏_k 10^(g_k) = 10^(∑_k g_k)` and zero-absent rule (`absent_gives_zero`).
- Uniqueness and strict order equivalence `S1 < S2 ↔ ι1 < ι2` (`index_order_iff`).
- Exact values for grade sums 10 (`100`) and 15 (`1,000`).
- Every rounded value printed in Table 3 (`100, 1000, 158, 398, 40, 16, 251, 3981`)
  and the illustrative current-AI profile `(H,H,H,H,E)` (`1585`), verified via
  `(v - 1/2)^5 ≤ 10^S < (v + 1/2)^5`.
- One-grade multiplier `10^(1/5) ∈ (1.58, 1.59)` ("about 1.58").
- AI Governance vs next-highest ratio `10^(3/5) ∈ (3.98, 3.99)` ("about four times").
- One Extreme + four Lows: geometric mean in `(39.5, 40.5)` ("about 40"), arithmetic mean `2008` ("about 2,000").
- Complete strict ranking of Table 3 domains.
-/

namespace Tragedy
open OrderedField CompleteOrderedField

namespace TragedyIndex

section OfNatHelpers
variable {R : Type} [OrderedField R]

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : (ofNat a : R) ≤ ofNat b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  have := add_le_add_left' (ofNat_nonneg (R := R) k) (ofNat a)
  rw [add_zero] at this; exact this

theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : (ofNat a : R) < ofNat b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  have hk' : b = a + (k + 1) := by omega
  rw [hk', ofNat_add]
  have := add_lt_add_left (ofNat_pos (R := R) (n := k + 1) (Nat.zero_lt_succ k)) (ofNat a)
  rw [add_zero] at this; exact this

theorem ofNat_pow (a k : Nat) : pow (ofNat a : R) k = ofNat (a ^ k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih, Nat.pow_succ, ofNat_mul]

theorem pow_strictMono {x y : R} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ k : Nat, 0 < k → pow x k < pow y k := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    rw [pow_succ, pow_succ]
    cases m with
    | zero => rw [pow_zero, pow_zero, one_mul', one_mul']; exact hxy
    | succ j =>
      have hpm : pow x (j + 1) < pow y (j + 1) := ih (Nat.zero_lt_succ j)
      have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
      have hpx_nn : 0 ≤ pow x (j + 1) := pow_nonneg hx (j + 1)
      have h1 : pow x (j + 1) * x ≤ pow x (j + 1) * y :=
        mul_le_mul_of_nonneg_left (le_of_lt hxy) hpx_nn
      have h2 : pow x (j + 1) * y < pow y (j + 1) * y :=
        mul_lt_mul_of_pos_right hpm hy_pos
      exact lt_of_le_of_lt h1 h2

theorem pow_mul_distrib (a b : R) (k : Nat) : pow (a * b) k = pow a k * pow b k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc' (pow a m) (pow b m) (a * b), ← mul_assoc' (pow b m) a b,
        mul_comm' (pow b m) a, mul_assoc' a (pow b m) b, ← mul_assoc' (pow a m) a]

theorem pow_div_distrib (a : R) {b : R} (hb : b ≠ 0) (k : Nat) :
    pow (a / b) k = pow a k / pow b k := by
  have hb_pow_ne : pow b k ≠ 0 := by
    induction k with
    | zero => rw [pow_zero]; exact Ne.symm OrderedField.zero_ne_one
    | succ m ih => rw [pow_succ]; exact mul_ne_zero ih hb
  apply mul_right_cancel hb_pow_ne
  rw [← pow_mul_distrib, mul_div_cancel hb, mul_div_cancel hb_pow_ne]

theorem pow_add_exp (a : R) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc']

theorem pow_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ k : Nat, pow x k ≤ pow y k := by
  intro k
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact le_refl' 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hy : 0 ≤ y := le_trans' hx hxy
    exact le_trans' (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy m))

/-- Elementary Lipschitz upper bound for `(a + ε)^k - a^k` when `0 ≤ a` and `0 ≤ ε ≤ 1`. -/
private theorem pow_add_sub_le {a ε : R} (ha : 0 ≤ a) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ k : Nat, pow (a + ε) k - pow a k ≤ ofNat k * pow (a + 1) k * ε := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, ofNat_zero, zero_mul, zero_mul]
    exact le_refl' 0
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hsplit : pow (a + ε) m * (a + ε) - pow a m * a =
        pow (a + ε) m * ε + (pow (a + ε) m - pow a m) * a := by
      rw [left_distrib', sub_mul, sub_eq_add_neg, sub_eq_add_neg,
          add_comm' (pow (a + ε) m * a) (pow (a + ε) m * ε), add_assoc']
    rw [hsplit]
    have hae_le : a + ε ≤ a + 1 := add_le_add_left' hε1 a
    have hae_nn : 0 ≤ a + ε := add_nonneg ha hε0
    have ha1_ge1 : 1 ≤ a + 1 := by
      have := add_le_add_right ha 1; rw [zero_add'] at this; exact this
    have ha1_pos : 0 < a + 1 := lt_of_lt_of_le zero_lt_one ha1_ge1
    have hpow_mono : pow (a + ε) m ≤ pow (a + 1) m := pow_mono hae_nn hae_le m
    have hpow_le_succ : pow (a + 1) m ≤ pow (a + 1) (m + 1) := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left ha1_ge1 (pow_nonneg (le_of_lt ha1_pos) m)
      rw [mul_one] at this; exact this
    have ht1 : pow (a + ε) m * ε ≤ pow (a + 1) (m + 1) * ε :=
      mul_le_mul_of_nonneg_right (le_trans' hpow_mono hpow_le_succ) hε0
    have ht2 : (pow (a + ε) m - pow a m) * a ≤ ofNat m * pow (a + 1) (m + 1) * ε := by
      have h1 := mul_le_mul_of_nonneg_right ih ha
      have ha_le : a ≤ a + 1 := by
        have := add_le_add_left' zero_le_one a; rw [add_zero] at this; exact this
      have h2 := mul_le_mul_of_nonneg_left ha_le
        (mul_nonneg' (mul_nonneg' (ofNat_nonneg (R := R) m) (pow_nonneg (le_of_lt ha1_pos) m)) hε0)
      have heq : ofNat m * pow (a + 1) m * ε * (a + 1) = ofNat m * pow (a + 1) (m + 1) * ε := by
        rw [pow_succ, mul_assoc' (ofNat m * pow (a + 1) m) ε (a + 1), mul_comm' ε (a + 1),
            ← mul_assoc' (ofNat m * pow (a + 1) m) (a + 1) ε, mul_assoc' (ofNat m)]
      rw [heq] at h2
      exact le_trans' h1 h2
    have hsum := add_le_add ht1 ht2
    have hrhs : pow (a + 1) (m + 1) * ε + ofNat m * pow (a + 1) (m + 1) * ε =
        ofNat (m + 1) * pow (a + 1) (m + 1) * ε := by
      rw [ofNat_succ, right_distrib, one_mul', right_distrib, add_comm']
    rw [hrhs] at hsum
    exact hsum

end OfNatHelpers

section FifthRoot
variable {R : Type} [CompleteOrderedField R]

/-- **Existence and uniqueness of the positive fifth root** in any `CompleteOrderedField R`
    (proved directly from Dedekind completeness). -/
theorem exists_unique_fifth_root {A : R} (hA : 0 < A) :
    ∃ r : R, 0 < r ∧ pow r 5 = A ∧ ∀ y : R, 0 < y → pow y 5 = A → y = r := by
  letI := Classical.propDecidable
  let S : R → Prop := fun x => 0 ≤ x ∧ pow x 5 ≤ A
  have hne : ∃ x, S x := ⟨0, le_refl' 0, by rw [pow_succ, mul_zero]; exact le_of_lt hA⟩
  let B : R := maxVal 1 A
  have hB1 : 1 ≤ B := le_maxVal_left 1 A
  have hBA : A ≤ B := le_maxVal_right 1 A
  have hbd : ∃ b, ∀ x, S x → x ≤ b := by
    refine ⟨B, fun x ⟨hx0, hxp⟩ => ?_⟩
    apply Classical.byContradiction; intro hnot
    have hxB : B < x := lt_of_not_le hnot
    have hx1 : 1 < x := lt_of_le_of_lt hB1 hxB
    have hxA : A < x := lt_of_le_of_lt hBA hxB
    have hpow_ge : x ≤ pow x 5 := by
      have h1 : (1 : R) ≤ pow x 4 := by
        have h14 : pow (1 : R) 4 = 1 := by
          simp only [pow_succ, pow_zero, one_mul']
        rw [← h14]
        exact le_of_lt (pow_strictMono zero_le_one hx1 4 (Nat.zero_lt_succ 3))
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt (lt_trans zero_lt_one hx1))
      rw [one_mul'] at this; exact this
    exact not_le_of_lt (lt_of_lt_of_le hxA hpow_ge) hxp
  obtain ⟨r, hub, hleast⟩ := CompleteOrderedField.exists_lub S hne hbd
  -- Show r > 0 by exhibiting t ∈ S with t > 0
  have hr_pos : 0 < r := by
    let t : R := if A ≤ 1 then A else 1
    have ht_pos : 0 < t := by unfold t; split; exact hA; exact zero_lt_one
    have ht_le1 : t ≤ 1 := by unfold t; split; assumption; exact le_refl' 1
    have ht_leA : t ≤ A := by
      unfold t; split
      · exact le_refl' A
      · rename_i hnot; exact le_of_lt (lt_of_not_le hnot)
    have ht_pow : pow t 5 ≤ t := by
      have h4 : pow t 4 ≤ 1 := by
        have h14 : pow (1 : R) 4 = 1 := by simp only [pow_succ, pow_zero, one_mul']
        rw [← h14]
        exact pow_mono (le_of_lt ht_pos) ht_le1 4
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_right h4 (le_of_lt ht_pos)
      rw [one_mul'] at this; exact this
    have htS : S t := ⟨le_of_lt ht_pos, le_trans' ht_pow ht_leA⟩
    exact lt_of_lt_of_le ht_pos (hub t htS)
  -- Helper: pow r 5 = A
  have hr_eq : pow r 5 = A := by
    let M : R := ofNat 5 * pow (r + 1) 5
    have hM_pos : 0 < M := mul_pos (ofNat_pos (Nat.zero_lt_succ 4))
      (pow_pos (add_pos hr_pos zero_lt_one) 5)
    -- Rule out pow r 5 < A
    have hnot_lt : ¬ pow r 5 < A := by
      intro hlt
      let d : R := (A - pow r 5) / M
      have hd_pos : 0 < d := div_pos (sub_pos.mpr hlt) hM_pos
      let ε : R := if d ≤ 1 then d else 1
      have hε_pos : 0 < ε := by unfold ε; split; exact hd_pos; exact zero_lt_one
      have hε_le1 : ε ≤ 1 := by unfold ε; split; assumption; exact le_refl' 1
      have hε_led : ε ≤ d := by
        unfold ε; split
        · exact le_refl' d
        · rename_i hnot; exact le_of_lt (lt_of_not_le hnot)
      have hstep := pow_add_sub_le (le_of_lt hr_pos) (le_of_lt hε_pos) hε_le1 5
      have hMε : M * ε ≤ A - pow r 5 := by
        have := mul_le_mul_of_nonneg_left hε_led (le_of_lt hM_pos)
        have hMd : M * d = A - pow r 5 := div_mul_cancel (ne_of_gt hM_pos)
        rw [hMd] at this; exact this
      have hpow_le : pow (r + ε) 5 ≤ A := by
        have h1 := le_trans' hstep hMε
        have h2 := add_le_add_right h1 (pow r 5)
        rw [sub_add_cancel, sub_add_cancel] at h2; exact h2
      have hmem : S (r + ε) := ⟨le_of_lt (add_pos hr_pos hε_pos), hpow_le⟩
      have hle := hub (r + ε) hmem
      have hgt : r < r + ε := by
        have := add_lt_add_left hε_pos r; rw [add_zero] at this; exact this
      exact not_le_of_lt hgt hle
    -- Rule out A < pow r 5
    have hnot_gt : ¬ A < pow r 5 := by
      intro hgt
      let d : R := (pow r 5 - A) / (2 * M)
      have hd_pos : 0 < d := div_pos (sub_pos.mpr hgt) (mul_pos two_pos hM_pos)
      let e1 : R := if d ≤ 1 then d else 1
      let ε : R := if e1 ≤ r / 2 then e1 else r / 2
      have he1_pos : 0 < e1 := by unfold e1; split; exact hd_pos; exact zero_lt_one
      have hε_pos : 0 < ε := by unfold ε; split; exact he1_pos; exact div_pos hr_pos two_pos
      have hε_le_e1 : ε ≤ e1 := by
        unfold ε; split
        · exact le_refl' e1
        · rename_i hnot; exact le_of_lt (lt_of_not_le hnot)
      have he1_le1 : e1 ≤ 1 := by unfold e1; split; assumption; exact le_refl' 1
      have he1_led : e1 ≤ d := by
        unfold e1; split
        · exact le_refl' d
        · rename_i hnot; exact le_of_lt (lt_of_not_le hnot)
      have hε_le1 : ε ≤ 1 := le_trans' hε_le_e1 he1_le1
      have hε_led : ε ≤ d := le_trans' hε_le_e1 he1_led
      have hε_ler : ε ≤ r / 2 := by
        unfold ε; split
        · assumption
        · exact le_refl' (r / 2)
      let y : R := r - ε
      have hy_pos : 0 < y := by
        unfold y; rw [sub_pos]
        have hr2 : r / 2 < r := by
          have := add_lt_add_left (div_pos hr_pos two_pos) (r / 2)
          rw [add_zero, add_halves] at this; exact this
        exact lt_of_le_of_lt hε_ler hr2
      have hstep := pow_add_sub_le (le_of_lt hy_pos) (le_of_lt hε_pos) hε_le1 5
      have hyr : y + ε = r := sub_add_cancel r ε
      rw [hyr] at hstep
      have hy1_le : pow (y + 1) 5 ≤ pow (r + 1) 5 := by
        have hlt : y + 1 < r + 1 := add_lt_add_right (sub_lt_self hε_pos) 1
        exact le_of_lt (pow_strictMono (le_of_lt (add_pos hy_pos zero_lt_one)) hlt 5 (Nat.zero_lt_succ 4))
      have hbound : pow r 5 - pow y 5 < pow r 5 - A := by
        have h1 : ofNat 5 * pow (y + 1) 5 * ε ≤ M * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1_le (ofNat_nonneg (R := R) 5))
            (le_of_lt hε_pos)
        have h2 : M * ε ≤ M * d := mul_le_mul_of_nonneg_left hε_led (le_of_lt hM_pos)
        have hMd : M * d = (pow r 5 - A) / 2 := by
          unfold d
          rw [mul_comm' 2 M, ← div_div _ _ _ (ne_of_gt hM_pos) (ne_of_gt two_pos),
              ← mul_div_assoc, mul_comm' M ((pow r 5 - A) / M), mul_div_cancel (ne_of_gt hM_pos)]
        rw [hMd] at h2
        have hhalf : (pow r 5 - A) / 2 < pow r 5 - A := by
          have := add_lt_add_left (div_pos (sub_pos.mpr hgt) two_pos) ((pow r 5 - A) / 2)
          rw [add_zero, add_halves] at this; exact this
        exact lt_of_le_of_lt (le_trans' hstep (le_trans' h1 h2)) hhalf
      have hA_lt_y5 : A < pow y 5 := by
        have h1 := add_lt_add_left hbound (-pow r 5)
        rw [sub_eq_add_neg, sub_eq_add_neg, ← add_assoc', ← add_assoc', neg_add, zero_add', zero_add'] at h1
        have h2 := neg_lt_neg h1; rw [neg_neg, neg_neg] at h2; exact h2
      -- Therefore y is an upper bound of S
      have hy_ub : ∀ x, S x → x ≤ y := by
        intro x ⟨hx0, hxp⟩
        apply Classical.byContradiction; intro hnot
        have hyx : y < x := lt_of_not_le hnot
        have hpy : pow y 5 < pow x 5 := pow_strictMono (le_of_lt hy_pos) hyx 5 (Nat.zero_lt_succ 4)
        exact not_le_of_lt (lt_trans hA_lt_y5 hpy) hxp
      exact not_le_of_lt (sub_lt_self hε_pos) (hleast y hy_ub)
    exact le_antisymm' (not_lt_iff_le.mp hnot_gt) (not_lt_iff_le.mp hnot_lt)
  refine ⟨r, hr_pos, hr_eq, fun y hy_pos hy_eq => ?_⟩
  rcases le_total' y r with hyr | hry
  · by_cases heq : y = r
    · exact heq
    · exact absurd (hy_eq.trans hr_eq.symm)
        (ne_of_lt (pow_strictMono (le_of_lt hy_pos) (lt_of_le_of_ne hyr heq) 5 (Nat.zero_lt_succ 4)))
  · by_cases heq : r = y
    · exact heq.symm
    · exact absurd (hr_eq.trans hy_eq.symm)
        (ne_of_lt (pow_strictMono (le_of_lt hr_pos) (lt_of_le_of_ne hry heq) 5 (Nat.zero_lt_succ 4)))

/-- The unique positive fifth root of `A > 0` in a `CompleteOrderedField R` (and `0` for `A ≤ 0`). -/
noncomputable def fifthRoot (A : R) : R :=
  letI := Classical.propDecidable
  if h : 0 < A then Classical.choose (exists_unique_fifth_root h) else 0

theorem fifthRoot_pos {A : R} (hA : 0 < A) : 0 < fifthRoot A := by
  unfold fifthRoot; simp only [hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_fifth_root hA)).1

theorem fifthRoot_pow {A : R} (hA : 0 < A) : pow (fifthRoot A) 5 = A := by
  unfold fifthRoot; simp only [hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_fifth_root hA)).2.1

theorem fifthRoot_zero : fifthRoot (0 : R) = 0 := by
  unfold fifthRoot; simp only [lt_irrefl, ↓reduceDIte]

theorem fifthRoot_eq_of_pow {A y : R} (hA : 0 < A) (hy : 0 < y) (hpow : pow y 5 = A) :
    fifthRoot A = y := by
  unfold fifthRoot; simp only [hA, ↓reduceDIte]
  exact ((Classical.choose_spec (exists_unique_fifth_root hA)).2.2 y hy hpow).symm

theorem fifthRoot_mul {A B : R} (hA : 0 < A) (hB : 0 < B) :
    fifthRoot (A * B) = fifthRoot A * fifthRoot B := by
  apply fifthRoot_eq_of_pow (mul_pos hA hB) (mul_pos (fifthRoot_pos hA) (fifthRoot_pos hB))
  rw [pow_mul_distrib, fifthRoot_pow hA, fifthRoot_pow hB]

theorem fifthRoot_div {A B : R} (hA : 0 < A) (hB : 0 < B) :
    fifthRoot (A / B) = fifthRoot A / fifthRoot B := by
  apply fifthRoot_eq_of_pow (div_pos hA hB) (div_pos (fifthRoot_pos hA) (fifthRoot_pos hB))
  rw [pow_div_distrib _ (ne_of_gt (fifthRoot_pos hB)), fifthRoot_pow hA, fifthRoot_pow hB]

end FifthRoot

/-! ### Tragedy Index Definition, Table 3 Grades, and All Section 3.6 Claims -/

/-- Qualitative intensity grades for Conditions C1–C5 (Section 3.6). -/
inductive Grade where
  | Absent
  | Low
  | Medium
  | High
  | Extreme
  deriving DecidableEq, Repr

/-- Numerical exponent for positive grades (`Low=1, Medium=2, High=3, Extreme=4`). -/
def gradeExp : Grade → Nat
  | .Absent => 0
  | .Low => 1
  | .Medium => 2
  | .High => 3
  | .Extreme => 4

/-- Exponential intensity `I_c ∈ {0, 10, 100, 1000, 10000}`. -/
def intensity {R : Type} [OrderedField R] : Grade → R
  | .Absent => 0
  | g => pow (10 : R) (gradeExp g)

/-- Sum of the five grade exponents. -/
def gradeSum (g1 g2 g3 g4 g5 : Grade) : Nat :=
  gradeExp g1 + gradeExp g2 + gradeExp g3 + gradeExp g4 + gradeExp g5

/-- Product of the five intensities. -/
def intensityProd {R : Type} [OrderedField R] (g1 g2 g3 g4 g5 : Grade) : R :=
  intensity g1 * intensity g2 * intensity g3 * intensity g4 * intensity g5

/-- The Tragedy Index `ι = (∏_{c=1}^5 I_c)^(1/5)` in any `CompleteOrderedField R`. -/
noncomputable def tragedyIndex {R : Type} [CompleteOrderedField R] (g1 g2 g3 g4 g5 : Grade) : R :=
  fifthRoot (intensityProd g1 g2 g3 g4 g5)

/-- Positive-grade index `10^(S/5)` for grade sum `S`. -/
noncomputable def indexOfSum {R : Type} [CompleteOrderedField R] (S : Nat) : R :=
  fifthRoot (pow (10 : R) S)

section IndexTheorems
variable {R : Type} [CompleteOrderedField R]

theorem ten_pos : (0 : R) < 10 := ofNat_pos (by decide)

theorem pow10_pos (S : Nat) : (0 : R) < pow (10 : R) S := pow_pos ten_pos S

/-- **Section 3.6 (Product identity):** When all five dimensions are present (non-Absent),
    the product of intensities is `10^S`, so `tragedyIndex` equals `indexOfSum S`. -/
theorem product_of_intensities {g1 g2 g3 g4 g5 : Grade}
    (h1 : g1 ≠ .Absent) (h2 : g2 ≠ .Absent) (h3 : g3 ≠ .Absent)
    (h4 : g4 ≠ .Absent) (h5 : g5 ≠ .Absent) :
    intensityProd (R := R) g1 g2 g3 g4 g5 = pow (10 : R) (gradeSum g1 g2 g3 g4 g5) ∧
    tragedyIndex (R := R) g1 g2 g3 g4 g5 = indexOfSum (R := R) (gradeSum g1 g2 g3 g4 g5) := by
  have hint : ∀ g, g ≠ .Absent → intensity (R := R) g = pow (10 : R) (gradeExp g) := by
    intro g hg; cases g
    · exact absurd rfl hg
    · rfl
    · rfl
    · rfl
    · rfl
  have hp : intensityProd (R := R) g1 g2 g3 g4 g5 = pow (10 : R) (gradeSum g1 g2 g3 g4 g5) := by
    unfold intensityProd gradeSum
    rw [hint g1 h1, hint g2 h2, hint g3 h3, hint g4 h4, hint g5 h5,
        ← pow_add_exp, ← pow_add_exp, ← pow_add_exp, ← pow_add_exp]
  exact ⟨hp, by unfold tragedyIndex indexOfSum; rw [hp]⟩

/-- **Section 3.6 (Absent rule):** If any dimension is rated `Absent` (intensity 0),
    the Tragedy Index is `0`. -/
theorem absent_gives_zero (g1 g2 g3 g4 g5 : Grade)
    (h : g1 = .Absent ∨ g2 = .Absent ∨ g3 = .Absent ∨ g4 = .Absent ∨ g5 = .Absent) :
    tragedyIndex (R := R) g1 g2 g3 g4 g5 = 0 := by
  unfold tragedyIndex intensityProd
  rcases h with rfl | rfl | rfl | rfl | rfl
  · simp only [intensity, zero_mul, fifthRoot_zero]
  · simp only [intensity, mul_zero, zero_mul, fifthRoot_zero]
  · simp only [intensity, mul_zero, zero_mul, fifthRoot_zero]
  · simp only [intensity, mul_zero, zero_mul, fifthRoot_zero]
  · simp only [intensity, mul_zero, fifthRoot_zero]

/-- **Section 3.6 (Strict order equivalence):** For positive profiles, a strictly larger
    grade sum produces a strictly larger Tragedy Index, and conversely (`iff`). -/
theorem index_order_iff (S1 S2 : Nat) :
    S1 < S2 ↔ indexOfSum (R := R) S1 < indexOfSum (R := R) S2 := by
  have hpow_lt : ∀ a b : Nat, a < b → pow (10 : R) a < pow (10 : R) b := by
    intro a b hab
    change pow (ofNat 10 : R) a < pow (ofNat 10 : R) b
    rw [ofNat_pow, ofNat_pow]
    exact ofNat_lt_ofNat (Nat.pow_lt_pow_right (by decide : 1 < 10) hab)
  constructor
  · intro hlt
    apply Classical.byContradiction; intro hnot
    have hge : indexOfSum (R := R) S2 ≤ indexOfSum (R := R) S1 := not_lt_iff_le.mp hnot
    have hp1 : pow (indexOfSum (R := R) S1) 5 = pow (10 : R) S1 := fifthRoot_pow (pow10_pos S1)
    have hp2 : pow (indexOfSum (R := R) S2) 5 = pow (10 : R) S2 := fifthRoot_pow (pow10_pos S2)
    have hpow_ge : pow (10 : R) S2 ≤ pow (10 : R) S1 := by
      rw [← hp1, ← hp2]
      exact pow_mono (le_of_lt (fifthRoot_pos (pow10_pos S2))) hge 5
    exact not_le_of_lt (hpow_lt S1 S2 hlt) hpow_ge
  · intro hlt
    apply Classical.byContradiction; intro hnot
    have hge : S2 ≤ S1 := by omega
    have hpow_le : pow (10 : R) S2 ≤ pow (10 : R) S1 := by
      change pow (ofNat 10 : R) S2 ≤ pow (ofNat 10 : R) S1
      rw [ofNat_pow, ofNat_pow]
      exact ofNat_le_ofNat (Nat.pow_le_pow_right (by decide : 0 < 10) hge)
    have h5 : pow (indexOfSum (R := R) S1) 5 < pow (indexOfSum (R := R) S2) 5 :=
      pow_strictMono (le_of_lt (fifthRoot_pos (pow10_pos S1))) hlt 5 (by decide)
    unfold indexOfSum at h5
    rw [fifthRoot_pow (pow10_pos S1), fifthRoot_pow (pow10_pos S2)] at h5
    exact not_le_of_lt h5 hpow_le

/-- Helper for rounding: `(2v - 1)^5 ≤ 32 * 10^S < (2v + 1)^5` implies
    `v - 1/2 ≤ indexOfSum S < v + 1/2`. -/
theorem indexOfSum_rounded {S v : Nat} (hv : 1 ≤ v)
    (hlo : (2 * v - 1) ^ 5 ≤ 32 * 10 ^ S)
    (hhi : 32 * 10 ^ S < (2 * v + 1) ^ 5) :
    (ofNat v : R) - 1 / 2 ≤ indexOfSum (R := R) S ∧
    indexOfSum (R := R) S < (ofNat v : R) + 1 / 2 := by
  have h2ne : (2 : R) ≠ 0 := ne_of_gt two_pos
  have h32 : pow (2 : R) 5 = ofNat 32 := by rw [show (2 : R) = ofNat 2 from rfl, ofNat_pow]
  have hlo_eq : (ofNat v : R) - 1 / 2 = ofNat (2 * v - 1) / 2 := by
    apply mul_right_cancel h2ne
    rw [sub_mul, mul_div_cancel h2ne, mul_div_cancel h2ne]
    apply add_right_cancel (c := (1 : R))
    rw [sub_add_cancel]
    have hnat : (2 * v - 1) + 1 = 2 * v := by omega
    rw [← ofNat_succ, hnat, ofNat_mul, mul_comm' (ofNat 2)]
    rfl
  have hhi_eq : (ofNat v : R) + 1 / 2 = ofNat (2 * v + 1) / 2 := by
    apply mul_right_cancel h2ne
    rw [right_distrib, mul_div_cancel h2ne, mul_div_cancel h2ne]
    rw [mul_comm' (ofNat v) 2, show (2 : R) = ofNat 2 from rfl, ← ofNat_mul, ← ofNat_succ]
  have hlo_pos : (0 : R) < ofNat (2 * v - 1) / 2 :=
    div_pos (ofNat_pos (by omega)) two_pos
  have hhi_pos : (0 : R) < ofNat (2 * v + 1) / 2 :=
    div_pos (ofNat_pos (by omega)) two_pos
  have hpow_lo : pow (ofNat (2 * v - 1) / 2 : R) 5 ≤ pow (10 : R) S := by
    rw [pow_div_distrib _ h2ne 5, h32, div_le_iff (ofNat_pos (by decide)),
        ofNat_pow, show (10 : R) = ofNat 10 from rfl, ofNat_pow, ← ofNat_mul,
        Nat.mul_comm (10 ^ S) 32]
    exact ofNat_le_ofNat hlo
  have hpow_hi : pow (10 : R) S < pow (ofNat (2 * v + 1) / 2 : R) 5 := by
    rw [pow_div_distrib _ h2ne 5, h32, lt_div_iff (ofNat_pos (by decide)),
        ofNat_pow, show (10 : R) = ofNat 10 from rfl, ofNat_pow, ← ofNat_mul,
        Nat.mul_comm (10 ^ S) 32]
    exact ofNat_lt_ofNat hhi
  rw [hlo_eq, hhi_eq]
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt := pow_strictMono (le_of_lt (fifthRoot_pos (pow10_pos S))) (lt_of_not_le hnot) 5 (by decide)
    unfold indexOfSum at hlt
    rw [fifthRoot_pow (pow10_pos S)] at hlt
    exact not_le_of_lt hlt hpow_lo
  · apply Classical.byContradiction; intro hnot
    have hle := not_lt_iff_le.mp hnot
    have hpow_le : pow (ofNat (2 * v + 1) / 2 : R) 5 ≤ pow (indexOfSum (R := R) S) 5 :=
      pow_mono (le_of_lt hhi_pos) hle 5
    unfold indexOfSum at hpow_le
    rw [fifthRoot_pow (pow10_pos S)] at hpow_le
    exact not_le_of_lt hpow_hi hpow_le

/-- **Section 3.6 (Exact multiples of 5):** Five Mediums (`S=10`) give exactly `100`,
    and `S=15` (Security, Bank Runs, Climate Change) gives exactly `1,000`. -/
theorem index_table_exact :
    tragedyIndex (R := R) .Medium .Medium .Medium .Medium .Medium = 100 ∧
    tragedyIndex (R := R) .Low .Extreme .High .Extreme .High = 1000 ∧
    tragedyIndex (R := R) .Extreme .High .High .Medium .High = 1000 ∧
    tragedyIndex (R := R) .High .High .Medium .Extreme .High = 1000 := by
  have h10 : indexOfSum (R := R) 10 = 100 := by
    apply fifthRoot_eq_of_pow (pow10_pos 10) (ofNat_pos (by decide))
    change pow (ofNat 100 : R) 5 = pow (ofNat 10 : R) 10
    rw [ofNat_pow, ofNat_pow]
  have h15 : indexOfSum (R := R) 15 = 1000 := by
    apply fifthRoot_eq_of_pow (pow10_pos 15) (ofNat_pos (by decide))
    change pow (ofNat 1000 : R) 5 = pow (ofNat 10 : R) 15
    rw [ofNat_pow, ofNat_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2]
    exact h10
  · rw [(product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2]
    exact h15
  · rw [(product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2]
    exact h15
  · rw [(product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2]
    exact h15

/-- **Section 3.6 (One-grade step):** Raising any one condition by one grade multiplies
    the Index by `10^(1/5) ∈ (1.58, 1.59)` ("about 1.58"). -/
theorem one_grade_up (S : Nat) :
    indexOfSum (R := R) (S + 1) = indexOfSum (R := R) S * fifthRoot (10 : R) ∧
    (158 : R) / 100 < fifthRoot (10 : R) ∧ fifthRoot (10 : R) < (159 : R) / 100 := by
  have hmul : indexOfSum (R := R) (S + 1) = indexOfSum (R := R) S * fifthRoot (10 : R) := by
    unfold indexOfSum
    rw [pow_succ, fifthRoot_mul (pow10_pos S) ten_pos]
  have h100 : (0 : R) < 100 := ofNat_pos (by decide)
  have h100ne : (100 : R) ≠ 0 := ne_of_gt h100
  have h100_5 : pow (100 : R) 5 = ofNat (100 ^ 5) := ofNat_pow 100 5
  have hlo : (158 : R) / 100 < fifthRoot (10 : R) := by
    apply Classical.byContradiction; intro hnot
    have hle := not_lt_iff_le.mp hnot
    have hpow_le : pow (fifthRoot (10 : R)) 5 ≤ pow ((158 : R) / 100) 5 := by
      by_cases heq : fifthRoot (10 : R) = (158 : R) / 100
      · rw [heq]; exact le_refl' _
      · exact le_of_lt (pow_strictMono (le_of_lt (fifthRoot_pos ten_pos)) (lt_of_le_of_ne hle heq) 5 (by decide))
    rw [fifthRoot_pow ten_pos, pow_div_distrib _ h100ne 5, h100_5,
        le_div_iff (ofNat_pos (by decide)),
        show (10 : R) = ofNat 10 from rfl, show (158 : R) = ofNat 158 from rfl,
        ofNat_pow, ← ofNat_mul] at hpow_le
    exact not_le_of_lt (ofNat_lt_ofNat (R := R) (by decide : 158 ^ 5 < 10 * 100 ^ 5)) hpow_le
  have hhi : fifthRoot (10 : R) < (159 : R) / 100 := by
    apply Classical.byContradiction; intro hnot
    have hle := not_lt_iff_le.mp hnot
    have hpow_le : pow ((159 : R) / 100) 5 ≤ pow (fifthRoot (10 : R)) 5 := by
      by_cases heq : (159 : R) / 100 = fifthRoot (10 : R)
      · rw [heq]; exact le_refl' _
      · exact le_of_lt (pow_strictMono (le_of_lt (div_pos (ofNat_pos (by decide)) h100))
          (lt_of_le_of_ne hle heq) 5 (by decide))
    rw [fifthRoot_pow ten_pos, pow_div_distrib _ h100ne 5, h100_5,
        div_le_iff (ofNat_pos (by decide)),
        show (10 : R) = ofNat 10 from rfl, show (159 : R) = ofNat 159 from rfl,
        ofNat_pow, ← ofNat_mul] at hpow_le
    exact not_le_of_lt (ofNat_lt_ofNat (R := R) (by decide : 10 * 100 ^ 5 < 159 ^ 5)) hpow_le
  exact ⟨hmul, hlo, hhi⟩

/-- **Section 3.6 (AI Governance vs next-highest cases):**
    The ratio `ι(AI) / ι(Security) = 10^(3/5) ∈ (3.98, 3.99)` ("about four times"). -/
theorem ai_vs_next_highest :
    let ιAI := tragedyIndex (R := R) .High .High .Extreme .Extreme .Extreme
    let ιSec := tragedyIndex (R := R) .Low .Extreme .High .Extreme .High
    (398 : R) / 100 < ιAI / ιSec ∧ ιAI / ιSec < (399 : R) / 100 := by
  intro ιAI ιSec
  have hAI : ιAI = indexOfSum (R := R) 18 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hSec : ιSec = indexOfSum (R := R) 15 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hratio : ιAI / ιSec = fifthRoot (1000 : R) := by
    rw [hAI, hSec]
    unfold indexOfSum
    rw [← fifthRoot_div (pow10_pos 18) (pow10_pos 15)]
    have hdiv : pow (10 : R) 18 / pow (10 : R) 15 = 1000 := by
      have h18 : pow (10 : R) 18 = pow (10 : R) 3 * pow (10 : R) 15 := by
        rw [← pow_add_exp]
      rw [h18, mul_div_cancel_right (ne_of_gt (pow10_pos 15))]
      change pow (ofNat 10 : R) 3 = ofNat 1000; rw [ofNat_pow]
    rw [hdiv]
  rw [hratio]
  have h1000 : (0 : R) < 1000 := ofNat_pos (by decide)
  have h100 : (0 : R) < 100 := ofNat_pos (by decide)
  have h100ne : (100 : R) ≠ 0 := ne_of_gt h100
  have h100_5 : pow (100 : R) 5 = ofNat (100 ^ 5) := ofNat_pow 100 5
  constructor
  · apply Classical.byContradiction; intro hnot
    have hle := not_lt_iff_le.mp hnot
    have hpow_le : pow (fifthRoot (1000 : R)) 5 ≤ pow ((398 : R) / 100) 5 := by
      by_cases heq : fifthRoot (1000 : R) = (398 : R) / 100
      · rw [heq]; exact le_refl' _
      · exact le_of_lt (pow_strictMono (le_of_lt (fifthRoot_pos h1000)) (lt_of_le_of_ne hle heq) 5 (by decide))
    rw [fifthRoot_pow h1000, pow_div_distrib _ h100ne 5, h100_5,
        le_div_iff (ofNat_pos (by decide)),
        show (1000 : R) = ofNat 1000 from rfl, show (398 : R) = ofNat 398 from rfl,
        ofNat_pow, ← ofNat_mul] at hpow_le
    exact not_le_of_lt (ofNat_lt_ofNat (R := R) (by decide : 398 ^ 5 < 1000 * 100 ^ 5)) hpow_le
  · apply Classical.byContradiction; intro hnot
    have hle := not_lt_iff_le.mp hnot
    have hpow_le : pow ((399 : R) / 100) 5 ≤ pow (fifthRoot (1000 : R)) 5 := by
      by_cases heq : (399 : R) / 100 = fifthRoot (1000 : R)
      · rw [heq]; exact le_refl' _
      · exact le_of_lt (pow_strictMono (le_of_lt (div_pos (ofNat_pos (by decide)) h100))
          (lt_of_le_of_ne hle heq) 5 (by decide))
    rw [fifthRoot_pow h1000, pow_div_distrib _ h100ne 5, h100_5,
        div_le_iff (ofNat_pos (by decide)),
        show (1000 : R) = ofNat 1000 from rfl, show (399 : R) = ofNat 399 from rfl,
        ofNat_pow, ← ofNat_mul] at hpow_le
    exact not_le_of_lt (ofNat_lt_ofNat (R := R) (by decide : 1000 * 100 ^ 5 < 399 ^ 5)) hpow_le

/-- **Section 3.6 (Geometric vs Arithmetic Mean):** One Extreme with four Lows (`S = 8`)
    gives Index in `[39.5, 40.5)` ("about 40", strictly below five Mediums = 100),
    whereas the arithmetic mean is `2008` ("about 2,000"). -/
theorem one_extreme_four_low :
    let ι := tragedyIndex (R := R) .Extreme .Low .Low .Low .Low
    ((40 : R) - 1 / 2 ≤ ι ∧ ι < (40 : R) + 1 / 2) ∧
    ι < tragedyIndex (R := R) .Medium .Medium .Medium .Medium .Medium ∧
    (intensity (R := R) .Extreme + intensity .Low + intensity .Low +
      intensity .Low + intensity .Low) / 5 = 2008 := by
  intro ι
  have h8 : ι = indexOfSum (R := R) 8 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have h10 : tragedyIndex (R := R) .Medium .Medium .Medium .Medium .Medium = indexOfSum (R := R) 10 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  refine ⟨?_, ?_, ?_⟩
  · rw [h8]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [h8, h10]; exact (index_order_iff 8 10).mp (by decide)
  · have h5ne : (5 : R) ≠ 0 := ne_of_gt (ofNat_pos (by decide))
    apply mul_right_cancel h5ne
    rw [mul_div_cancel h5ne]
    unfold intensity gradeExp
    change pow (ofNat 10 : R) 4 + pow (ofNat 10 : R) 1 + pow (ofNat 10 : R) 1 +
      pow (ofNat 10 : R) 1 + pow (ofNat 10 : R) 1 = ofNat 2008 * ofNat 5
    repeat rw [ofNat_pow]
    repeat rw [← ofNat_add]
    rw [← ofNat_mul]

/-- **Table 3 Complete Rounding & Ranking Verification:**
    Verifies every single printed Index value in Table 3 (Hockey Helmets `16`,
    Public Goods `40`, Commons `100`, Space Debris `158`, Productivity `251`,
    Antibiotics `398`, Security/Bank Runs/Climate `1000`, illustrative current AI `1585`,
    Transformative AI Governance `3981`) and their exact strict ordering. -/
theorem index_table_all_values_and_ranking :
    let ιHockey := tragedyIndex (R := R) .Low .Low .Low .Low .Medium
    let ιPubGood := tragedyIndex (R := R) .Medium .Low .Low .Medium .Medium
    let ιCommons := tragedyIndex (R := R) .Medium .Medium .Medium .Medium .Medium
    let ιDebris := tragedyIndex (R := R) .Medium .Medium .Medium .Medium .High
    let ιProd := tragedyIndex (R := R) .High .Medium .Medium .Medium .High
    let ιAntib := tragedyIndex (R := R) .Extreme .Medium .Medium .Medium .High
    let ιSec := tragedyIndex (R := R) .Low .Extreme .High .Extreme .High
    let ιBank := tragedyIndex (R := R) .Extreme .High .High .Medium .High
    let ιClim := tragedyIndex (R := R) .High .High .Medium .Extreme .High
    let ιCurAI := tragedyIndex (R := R) .High .High .High .High .Extreme
    let ιAI := tragedyIndex (R := R) .High .High .Extreme .Extreme .Extreme
    ((16 : R) - 1 / 2 ≤ ιHockey ∧ ιHockey < 16 + 1 / 2) ∧
    ((40 : R) - 1 / 2 ≤ ιPubGood ∧ ιPubGood < 40 + 1 / 2) ∧
    (ιCommons = 100) ∧
    ((158 : R) - 1 / 2 ≤ ιDebris ∧ ιDebris < 158 + 1 / 2) ∧
    ((251 : R) - 1 / 2 ≤ ιProd ∧ ιProd < 251 + 1 / 2) ∧
    ((398 : R) - 1 / 2 ≤ ιAntib ∧ ιAntib < 398 + 1 / 2) ∧
    (ιSec = 1000 ∧ ιBank = 1000 ∧ ιClim = 1000) ∧
    ((1585 : R) - 1 / 2 ≤ ιCurAI ∧ ιCurAI < 1585 + 1 / 2) ∧
    ((3981 : R) - 1 / 2 ≤ ιAI ∧ ιAI < 3981 + 1 / 2) ∧
    (ιHockey < ιPubGood ∧ ιPubGood < ιCommons ∧ ιCommons < ιDebris ∧
     ιDebris < ιProd ∧ ιProd < ιAntib ∧ ιAntib < ιSec ∧
     ιSec < ιCurAI ∧ ιCurAI < ιAI) := by
  intro ιHockey ιPubGood ιCommons ιDebris ιProd ιAntib ιSec ιBank ιClim ιCurAI ιAI
  have hH : ιHockey = indexOfSum (R := R) 6 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hPG : ιPubGood = indexOfSum (R := R) 8 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hC : ιCommons = indexOfSum (R := R) 10 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hD : ιDebris = indexOfSum (R := R) 11 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hP : ιProd = indexOfSum (R := R) 12 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hA : ιAntib = indexOfSum (R := R) 13 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hS : ιSec = indexOfSum (R := R) 15 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hCA : ιCurAI = indexOfSum (R := R) 16 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hAI : ιAI = indexOfSum (R := R) 18 :=
    (product_of_intensities (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hex := index_table_exact (R := R)
  refine ⟨?_, ?_, hex.1, ?_, ?_, ?_, ⟨hex.2.1, hex.2.2.1, hex.2.2.2⟩, ?_, ?_, ?_⟩
  · rw [hH]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hPG]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hD]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hP]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hA]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hCA]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hAI]; exact indexOfSum_rounded (by decide) (by decide) (by decide)
  · rw [hH, hPG, hC, hD, hP, hA, hS, hCA, hAI]
    exact ⟨(index_order_iff 6 8).mp (by decide), (index_order_iff 8 10).mp (by decide),
           (index_order_iff 10 11).mp (by decide), (index_order_iff 11 12).mp (by decide),
           (index_order_iff 12 13).mp (by decide), (index_order_iff 13 15).mp (by decide),
           (index_order_iff 15 16).mp (by decide), (index_order_iff 16 18).mp (by decide)⟩

end IndexTheorems
end TragedyIndex
end Tragedy
