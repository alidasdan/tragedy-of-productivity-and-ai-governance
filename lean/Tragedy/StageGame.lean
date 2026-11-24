import Tragedy.OrderedField

/-!
# Stage-Game Framework, Mixed Strategies, Theorem 7, and Section 3.7 Measures

Formalizes:
- Definitions 1–4 (C1–C4) and Definition 6 (Levels 1 and 2)
- Independent mixed strategies over `Fin n → Action` and exact multilinear expectation
- **Theorem 7 (`thm:main`)**:
  - Part (a): Nash equilibrium characterization of `s^D` and `s^C` (pure and mixed)
  - Part (b): C3 + C4 imply Level 2 (`s^D` is unique mixed NE, strict, Pareto-dominated by `s^C`)
  - Part (c): Explicit 2-player asymmetric counterexample to the converse of (b)
    (satisfies C1, strict C2, C4, and Level 2, yet C3 fails)
  - Part (d): For symmetric anonymous games, unique pure NE `s^D` implies C3, hence
    Level 2 ↔ C3 ∧ C4
- **Section 3.7**:
  - Symmetric 2-player equivalence: `C3 ∧ C4 ↔ T > R ∧ R > P ∧ P > S`
  - Price of Anarchy counterexample (`T=10, R=3, P=1, S=0`): `U_coop / U_nash = 3`, `PoA = 5`
-/

namespace Tragedy
open OrderedField

inductive Action where
  | C : Action
  | D : Action
  deriving DecidableEq, Repr

abbrev Profile (n : Nat) := Fin n → Action

def allC (n : Nat) : Profile n := fun _ => Action.C
def allD (n : Nat) : Profile n := fun _ => Action.D

def update {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun j => if j = i then x else f j

theorem update_same {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (x : α) :
    update f i x i = x := by
  unfold update; simp

theorem update_other {α : Type} {n : Nat} (f : Fin n → α) {i j : Fin n} (hji : j ≠ i) (x : α) :
    update f i x j = f j := by
  unfold update; simp [hji]

theorem update_self {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    update f i (f i) = f := by
  funext j; unfold update
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem update_overwrite {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (x y : α) :
    update (update f i x) i y = update f i y := by
  funext j; unfold update
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  obtain ⟨v, hv⟩ := i
  match v with
  | 0 => left; rfl
  | 1 => right; rfl

theorem update_comm {α : Type} {n : Nat} (f : Fin n → α) {i j : Fin n} (hij : i ≠ j) (x y : α) :
    update (update f i x) j y = update (update f j y) i x := by
  funext k; unfold update
  by_cases hkj : k = j
  · subst hkj; simp [hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hkj, hki]

structure StageGame (n : Nat) (R : Type) where
  U : Fin n → Profile n → R

section StageGameTheory
variable {n : Nat} {R : Type} [OrderedField R]

/-- Gain from defecting for player `i` against the opponent profile in `s`. -/
def gain (G : StageGame n R) (i : Fin n) (s : Profile n) : R :=
  G.U i (update s i .D) - G.U i (update s i .C)

/-- Gain from defecting when all others cooperate (`G_i = g_i(s^C_{-i})`). -/
def gainAtC (G : StageGame n R) (i : Fin n) : R := gain G i (allC n)

/-- Reward payoff `R_i = U_i(s^C)`. -/
def rewardPayoff (G : StageGame n R) (i : Fin n) : R := G.U i (allC n)

/-- Punishment payoff `P_i = U_i(s^D)`. -/
def punishPayoff (G : StageGame n R) (i : Fin n) : R := G.U i (allD n)

/-- Cooperative surplus `v_i = R_i - P_i`. -/
def surplus (G : StageGame n R) (i : Fin n) : R := rewardPayoff G i - punishPayoff G i

/-- C1: Multiple independent players (`n ≥ 2`). -/
def CondC1 (n : Nat) : Prop := 2 ≤ n

/-- C2 (negative externalities): one player's defection lowers others' payoffs. -/
def CondC2 (G : StageGame n R) : Prop :=
  ∀ i j s, j ≠ i → G.U i (update s j .D) ≤ G.U i (update s j .C)

/-- Strict negative externalities. -/
def CondC2Strict (G : StageGame n R) : Prop :=
  ∀ i j s, j ≠ i → G.U i (update s j .D) < G.U i (update s j .C)

/-- C3: Strict dominance of defection for every player against every opponent profile. -/
def CondC3 (G : StageGame n R) : Prop :=
  ∀ i s, G.U i (update s i .C) < G.U i (update s i .D)

theorem condC3_iff_gain_pos (G : StageGame n R) :
    CondC3 G ↔ ∀ i s, 0 < gain G i s := by
  constructor
  · intro h i s; exact sub_pos.mpr (h i s)
  · intro h i s; exact sub_pos.mp (h i s)

/-- C4: Universal cooperation strictly Pareto-dominates universal defection. -/
def CondC4 (G : StageGame n R) : Prop :=
  ∀ i, G.U i (allD n) < G.U i (allC n)

theorem condC4_iff_surplus_pos (G : StageGame n R) :
    CondC4 G ↔ ∀ i, 0 < surplus G i := by
  constructor
  · intro h i; exact sub_pos.mpr (h i)
  · intro h i; exact sub_pos.mp (h i)

/-! ### Independent Mixed Strategies and Multilinear Expectation -/

/-- A mixed strategy profile `σ : Fin n → R`, where `σ i ∈ [0, 1]` is player `i`'s
    probability of playing `C` (and `1 - σ i` is the probability of playing `D`). -/
def IsMixed (σ : Fin n → R) : Prop := ∀ i, 0 ≤ σ i ∧ σ i ≤ 1

/-- Embed a pure profile `s` as a degenerate mixed profile (`C ↦ 1`, `D ↦ 0`). -/
def pureMixed (s : Profile n) : Fin n → R :=
  fun i => match s i with
    | .C => 1
    | .D => 0

theorem isMixed_pureMixed (s : Profile n) : IsMixed (R := R) (pureMixed s) := by
  intro i; unfold pureMixed
  cases s i
  · exact ⟨zero_le_one, le_refl' 1⟩
  · exact ⟨le_refl' 0, zero_le_one⟩

theorem isMixed_update {σ : Fin n → R} (hσ : IsMixed σ) (i : Fin n) {q : R}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsMixed (update σ i q) := by
  intro j; unfold update
  by_cases hji : j = i
  · simp [hji]; exact ⟨hq0, hq1⟩
  · simp [hji]; exact hσ j

theorem pureMixed_update_C (s : Profile n) (i : Fin n) :
    pureMixed (R := R) (update s i .C) = update (pureMixed s) i 1 := by
  funext j; unfold pureMixed update
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

theorem pureMixed_update_D (s : Profile n) (i : Fin n) :
    pureMixed (R := R) (update s i .D) = update (pureMixed s) i 0 := by
  funext j; unfold pureMixed update
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

/-- Extend a profile on `Fin k` by assigning action `a` to player `Fin.last k`. -/
def snocAction {k : Nat} (s : Profile k) (a : Action) : Profile (k + 1) :=
  Fin.lastCases a s

@[simp] theorem snocAction_last {k : Nat} (s : Profile k) (a : Action) :
    snocAction s a (Fin.last k) = a := Fin.lastCases_last

@[simp] theorem snocAction_castSucc {k : Nat} (s : Profile k) (a : Action) (j : Fin k) :
    snocAction s a j.castSucc = s j := Fin.lastCases_castSucc j

theorem snocAction_eq {k : Nat} (s : Profile (k + 1)) :
    snocAction (fun j : Fin k => s j.castSucc) (s (Fin.last k)) = s := by
  funext i
  refine Fin.lastCases (motive := fun i => snocAction (fun j : Fin k => s j.castSucc) (s (Fin.last k)) i = s i) ?_ ?_ i
  · exact snocAction_last _ _
  · intro j; exact snocAction_castSucc _ _ j

theorem update_snocAction_last {k : Nat} (s : Profile k) (a b : Action) :
    update (snocAction s a) (Fin.last k) b = snocAction s b := by
  funext i
  refine Fin.lastCases (motive := fun i => update (snocAction s a) (Fin.last k) b i = snocAction s b i) ?_ ?_ i
  · rw [update_same, snocAction_last]
  · intro j
    have hne : j.castSucc ≠ Fin.last k := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    rw [update_other _ hne, snocAction_castSucc, snocAction_castSucc]

theorem update_snocAction_castSucc {k : Nat} (s : Profile k) (a b : Action) (j : Fin k) :
    update (snocAction s a) j.castSucc b = snocAction (update s j b) a := by
  funext i
  refine Fin.lastCases (motive := fun i => update (snocAction s a) j.castSucc b i = snocAction (update s j b) a i) ?_ ?_ i
  · have hne : Fin.last k ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
    rw [update_other _ hne, snocAction_last, snocAction_last]
  · intro m
    by_cases hmj : m = j
    · subst hmj; rw [update_same, snocAction_castSucc, update_same]
    · have hne : m.castSucc ≠ j.castSucc := fun h => hmj (Fin.castSucc_inj.mp h)
      rw [update_other _ hne, snocAction_castSucc, snocAction_castSucc, update_other _ hmj]

/-- Exact expected value of `f : Profile k → R` under independent mixed profile `σ`. -/
def expect : {k : Nat} → (Fin k → R) → (Profile k → R) → R
  | 0, _, f => f Fin.elim0
  | k + 1, σ, f =>
      σ (Fin.last k) * expect (fun i : Fin k => σ i.castSucc) (fun s => f (snocAction s .C)) +
      (1 - σ (Fin.last k)) * expect (fun i : Fin k => σ i.castSucc) (fun s => f (snocAction s .D))

theorem expect_congr {k : Nat} (σ : Fin k → R) {f g : Profile k → R} (h : ∀ s, f s = g s) :
    expect σ f = expect σ g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [expect]
    rw [ih _ (fun s => h (snocAction s .C)), ih _ (fun s => h (snocAction s .D))]

theorem expect_const {k : Nat} (σ : Fin k → R) (c : R) :
    expect σ (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expect, ih]
    rw [← right_distrib, add_comm' (σ (Fin.last m)), sub_add_cancel, one_mul']

theorem expect_add {k : Nat} (σ : Fin k → R) (f g : Profile k → R) :
    expect σ (fun s => f s + g s) = expect σ f + expect σ g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expect, ih, left_distrib']
    exact add_add_add_comm _ _ _ _

theorem expect_sub {k : Nat} (σ : Fin k → R) (f g : Profile k → R) :
    expect σ (fun s => f s - g s) = expect σ f - expect σ g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expect, ih, mul_sub]
    repeat rw [sub_eq_add_neg]
    rw [neg_add_rev]
    exact add_add_add_comm _ _ _ _

theorem expect_le {k : Nat} {σ : Fin k → R} (hσ : IsMixed σ)
    {f g : Profile k → R} (h : ∀ s, f s ≤ g s) :
    expect σ f ≤ expect σ g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [expect]
    have hσ' : IsMixed (fun i : Fin m => σ i.castSucc) := fun i => hσ i.castSucc
    have h1 := mul_le_mul_of_nonneg_left (ih hσ' (fun s => h (snocAction s .C))) (hσ (Fin.last m)).1
    have h2 := mul_le_mul_of_nonneg_left (ih hσ' (fun s => h (snocAction s .D)))
      (sub_nonneg.mpr (hσ (Fin.last m)).2)
    exact add_le_add h1 h2

theorem expect_lt {k : Nat} {σ : Fin k → R} (hσ : IsMixed σ)
    {f g : Profile k → R} (h : ∀ s, f s < g s) :
    expect σ f < expect σ g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [expect]
    have hσ' : IsMixed (fun i : Fin m => σ i.castSucc) := fun i => hσ i.castSucc
    have hC := ih hσ' (fun s => h (snocAction s .C))
    have hD := ih hσ' (fun s => h (snocAction s .D))
    have hp0 := (hσ (Fin.last m)).1
    have hp1 := (hσ (Fin.last m)).2
    by_cases hp : σ (Fin.last m) = 0
    · rw [hp, zero_mul, zero_add', sub_zero, one_mul', zero_mul, zero_add', one_mul']
      exact hD
    · have hp_pos : 0 < σ (Fin.last m) := lt_of_le_of_ne hp0 (Ne.symm hp)
      have h1 := mul_lt_mul_of_pos_left hC hp_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hD) (sub_nonneg.mpr hp1)
      exact add_lt_add_of_lt_of_le h1 h2

theorem expect_pureMixed {k : Nat} (s : Profile k) (f : Profile k → R) :
    expect (R := R) (pureMixed s) f = f s := by
  induction k with
  | zero =>
    have heq : s = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [heq]; rfl
  | succ m ih =>
    simp only [expect]
    have hcast : (fun i : Fin m => pureMixed (R := R) s i.castSucc) =
        pureMixed (fun i : Fin m => s i.castSucc) := rfl
    rw [hcast, ih, ih]
    unfold pureMixed
    cases hlast : s (Fin.last m)
    · simp only [one_mul', sub_self, zero_mul, add_zero]
      rw [← hlast, snocAction_eq]
    · simp only [zero_mul, zero_add', sub_zero, one_mul']
      rw [← hlast, snocAction_eq]

theorem expect_update_one {k : Nat} (σ : Fin k → R) (f : Profile k → R) (i : Fin k) :
    expect (update σ i 1) f = expect σ (fun s => f (update s i .C)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (motive := fun i =>
      expect (update σ i 1) f = expect σ (fun s => f (update s i .C))) ?_ ?_ i
    · simp only [expect, update_same, one_mul', sub_self, zero_mul, add_zero]
      have hcast : (fun j : Fin m => update σ (Fin.last m) 1 j.castSucc) =
          (fun j : Fin m => σ j.castSucc) := by
        funext j
        exact update_other σ (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)) 1
      rw [hcast]
      have hC : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .C) (Fin.last m) .C)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .C)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      have hD : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .D) (Fin.last m) .C)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .C)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      rw [hC, hD, ← right_distrib, add_comm' (σ (Fin.last m)), sub_add_cancel, one_mul']
    · intro j
      simp only [expect]
      have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      rw [update_other σ hne 1]
      have hcast : (fun l : Fin m => update σ j.castSucc 1 l.castSucc) =
          update (fun l : Fin m => σ l.castSucc) j 1 := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      rw [hcast, ih, ih]
      congr 1
      · congr 1; exact expect_congr _ (fun s => by rw [update_snocAction_castSucc])
      · congr 1; exact expect_congr _ (fun s => by rw [update_snocAction_castSucc])

theorem expect_update_zero {k : Nat} (σ : Fin k → R) (f : Profile k → R) (i : Fin k) :
    expect (update σ i 0) f = expect σ (fun s => f (update s i .D)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (motive := fun i =>
      expect (update σ i 0) f = expect σ (fun s => f (update s i .D))) ?_ ?_ i
    · simp only [expect, update_same, zero_mul, zero_add', sub_zero, one_mul']
      have hcast : (fun j : Fin m => update σ (Fin.last m) 0 j.castSucc) =
          (fun j : Fin m => σ j.castSucc) := by
        funext j
        exact update_other σ (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)) 0
      rw [hcast]
      have hC : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .C) (Fin.last m) .D)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .D)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      have hD : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .D) (Fin.last m) .D)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .D)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      rw [hC, hD, ← right_distrib, add_comm' (σ (Fin.last m)), sub_add_cancel, one_mul']
    · intro j
      simp only [expect]
      have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      rw [update_other σ hne 0]
      have hcast : (fun l : Fin m => update σ j.castSucc 0 l.castSucc) =
          update (fun l : Fin m => σ l.castSucc) j 0 := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      rw [hcast, ih, ih]
      congr 1
      · congr 1; exact expect_congr _ (fun s => by rw [update_snocAction_castSucc])
      · congr 1; exact expect_congr _ (fun s => by rw [update_snocAction_castSucc])

theorem expect_split {k : Nat} (σ : Fin k → R) (f : Profile k → R) (i : Fin k) :
    expect σ f = σ i * expect (update σ i 1) f + (1 - σ i) * expect (update σ i 0) f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (motive := fun i =>
      expect σ f = σ i * expect (update σ i 1) f + (1 - σ i) * expect (update σ i 0) f) ?_ ?_ i
    · rw [expect_update_one, expect_update_zero]
      simp only [expect]
      have hC1 : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .C) (Fin.last m) .C)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .C)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      have hC2 : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .D) (Fin.last m) .C)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .C)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      have hD1 : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .C) (Fin.last m) .D)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .D)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      have hD2 : expect (fun j : Fin m => σ j.castSucc) (fun s => f (update (snocAction s .D) (Fin.last m) .D)) =
          expect (fun j : Fin m => σ j.castSucc) (fun s => f (snocAction s .D)) :=
        expect_congr _ (fun s => by rw [update_snocAction_last])
      rw [hC1, hC2, hD1, hD2, ← right_distrib, ← right_distrib,
          add_comm' (σ (Fin.last m)), sub_add_cancel, one_mul', one_mul']
    · intro j
      simp only [expect]
      have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      rw [update_other σ hne 1, update_other σ hne 0]
      have hcast1 : (fun l : Fin m => update σ j.castSucc 1 l.castSucc) =
          update (fun l : Fin m => σ l.castSucc) j 1 := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      have hcast0 : (fun l : Fin m => update σ j.castSucc 0 l.castSucc) =
          update (fun l : Fin m => σ l.castSucc) j 0 := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      rw [hcast1, hcast0]
      let p := σ (Fin.last m)
      let q := σ j.castSucc
      let a1 := expect (update (fun l : Fin m => σ l.castSucc) j 1) (fun s => f (snocAction s .C))
      let a0 := expect (update (fun l : Fin m => σ l.castSucc) j 0) (fun s => f (snocAction s .C))
      let b1 := expect (update (fun l : Fin m => σ l.castSucc) j 1) (fun s => f (snocAction s .D))
      let b0 := expect (update (fun l : Fin m => σ l.castSucc) j 0) (fun s => f (snocAction s .D))
      have ihC := ih (fun l : Fin m => σ l.castSucc) (fun s => f (snocAction s .C)) j
      have ihD := ih (fun l : Fin m => σ l.castSucc) (fun s => f (snocAction s .D)) j
      rw [ihC, ihD]
      change p * (q * a1 + (1 - q) * a0) + (1 - p) * (q * b1 + (1 - q) * b0) =
        q * (p * a1 + (1 - p) * b1) + (1 - q) * (p * a0 + (1 - p) * b0)
      rw [left_distrib', left_distrib', left_distrib', left_distrib']
      rw [← mul_assoc' p q a1, mul_comm' p q, mul_assoc' q p a1]
      rw [← mul_assoc' p (1 - q) a0, mul_comm' p (1 - q), mul_assoc' (1 - q) p a0]
      rw [← mul_assoc' (1 - p) q b1, mul_comm' (1 - p) q, mul_assoc' q (1 - p) b1]
      rw [← mul_assoc' (1 - p) (1 - q) b0, mul_comm' (1 - p) (1 - q), mul_assoc' (1 - q) (1 - p) b0]
      exact add_add_add_comm _ _ _ _

/-- Expected payoff for player `i` under mixed profile `σ`. -/
def expectedPayoff (G : StageGame n R) (i : Fin n) (σ : Fin n → R) : R :=
  expect σ (G.U i)

/-- Expected gain from defecting for player `i` against the opponent mixture in `σ`. -/
def expectedGain (G : StageGame n R) (i : Fin n) (σ : Fin n → R) : R :=
  expect σ (fun s => gain G i s)

theorem expectedPayoff_update_sub (G : StageGame n R) (i : Fin n) (σ : Fin n → R) (q : R) :
    expectedPayoff G i (update σ i q) - expectedPayoff G i σ =
      (σ i - q) * expectedGain G i σ := by
  unfold expectedPayoff expectedGain
  have h1 : expect (update σ i q) (G.U i) =
      q * expect (update σ i 1) (G.U i) + (1 - q) * expect (update σ i 0) (G.U i) := by
    rw [expect_split (update σ i q) (G.U i) i, update_same, update_overwrite, update_overwrite]
  have h2 : expect σ (G.U i) =
      σ i * expect (update σ i 1) (G.U i) + (1 - σ i) * expect (update σ i 0) (G.U i) :=
    expect_split σ (G.U i) i
  have hg : expect σ (fun s => gain G i s) =
      expect (update σ i 0) (G.U i) - expect (update σ i 1) (G.U i) := by
    unfold gain
    rw [expect_sub, ← expect_update_zero, ← expect_update_one]
  rw [h1, h2, hg]
  let uC := expect (update σ i 1) (G.U i)
  let uD := expect (update σ i 0) (G.U i)
  change (q * uC + (1 - q) * uD) - (σ i * uC + (1 - σ i) * uD) = (σ i - q) * (uD - uC)
  rw [sub_mul 1 q uD, one_mul', sub_mul 1 (σ i) uD, one_mul']
  rw [sub_mul (σ i) q (uD - uC), mul_sub, mul_sub]
  -- Expand both sides as sums of four terms
  have hL : (q * uC + (uD - q * uD)) - (σ i * uC + (uD - σ i * uD)) =
      (σ i * uD - σ i * uC) - (q * uD - q * uC) := by
    repeat rw [sub_eq_add_neg]
    repeat rw [neg_add_rev]
    repeat rw [neg_neg]
    calc
      (q * uC + (uD + -(q * uD))) + (-(σ i * uC) + (-uD + σ i * uD))
        = (q * uC + -(σ i * uC)) + ((uD + -(q * uD)) + (-uD + σ i * uD)) := add_add_add_comm _ _ _ _
      _ = (q * uC + -(σ i * uC)) + ((uD + -uD) + (-(q * uD) + σ i * uD)) := by
          rw [add_add_add_comm uD (-(q * uD)) (-uD) (σ i * uD)]
      _ = (q * uC + -(σ i * uC)) + (σ i * uD + -(q * uD)) := by
          rw [add_neg, zero_add', add_comm' (-(q * uD)) (σ i * uD)]
      _ = (q * uC + -(q * uD)) + (-(σ i * uC) + σ i * uD) := by
          rw [add_comm' (σ i * uD) (-(q * uD))]
          exact add_add_add_comm (q * uC) (-(σ i * uC)) (-(q * uD)) (σ i * uD)
      _ = (σ i * uD + -(σ i * uC)) + (-(q * uD) + q * uC) := by
          rw [add_comm' (q * uC) (-(q * uD)), add_comm' (-(σ i * uC)) (σ i * uD), add_comm']
  exact hL

/-! ### Equilibrium Definitions (Definition 6) -/

def IsPureNE (G : StageGame n R) (s : Profile n) : Prop :=
  ∀ i a, G.U i (update s i a) ≤ G.U i s

def IsStrictPureNE (G : StageGame n R) (s : Profile n) : Prop :=
  ∀ i a, a ≠ s i → G.U i (update s i a) < G.U i s

def IsMixedNE (G : StageGame n R) (σ : Fin n → R) : Prop :=
  IsMixed σ ∧ ∀ i q, 0 ≤ q → q ≤ 1 → expectedPayoff G i (update σ i q) ≤ expectedPayoff G i σ

def IsStrictMixedNE (G : StageGame n R) (σ : Fin n → R) : Prop :=
  IsMixed σ ∧ ∀ i q, 0 ≤ q → q ≤ 1 → q ≠ σ i →
    expectedPayoff G i (update σ i q) < expectedPayoff G i σ

/-- Level 1 (Definition 6): `s^D` is a Nash equilibrium and `v_i > 0` for every player. -/
def Level1 (G : StageGame n R) : Prop :=
  IsMixedNE G (pureMixed (allD n)) ∧ CondC4 G

/-- Level 2 (Definition 6): `s^D` is the unique Nash equilibrium (pure or mixed)
    and `v_i > 0` for every player. -/
def Level2 (G : StageGame n R) : Prop :=
  IsMixedNE G (pureMixed (allD n)) ∧
  (∀ σ, IsMixedNE G σ → σ = pureMixed (allD n)) ∧
  CondC4 G

theorem isMixedNE_of_pure {G : StageGame n R} {s : Profile n} :
    IsMixedNE G (pureMixed s) ↔ IsPureNE G s := by
  constructor
  · intro ⟨_, hne⟩ i a
    cases a
    · have h := hne i 1 zero_le_one (le_refl' 1)
      unfold expectedPayoff at h
      rw [← pureMixed_update_C, expect_pureMixed, expect_pureMixed] at h
      exact h
    · have h := hne i 0 (le_refl' 0) zero_le_one
      unfold expectedPayoff at h
      rw [← pureMixed_update_D, expect_pureMixed, expect_pureMixed] at h
      exact h
  · intro hpure
    refine ⟨isMixed_pureMixed s, fun i q hq0 hq1 => ?_⟩
    rw [← sub_nonpos, expectedPayoff_update_sub]
    have hgain : expectedGain G i (pureMixed s) = gain G i s := expect_pureMixed s _
    rw [hgain]
    unfold pureMixed
    cases hsi : s i
    · -- s i = C, so 1 - q ≥ 0 and gain ≤ 0
      have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have h2 : gain G i s ≤ 0 := by
        unfold gain
        have hC : update s i .C = s := by rw [← hsi, update_self]
        rw [hC, sub_nonpos]; exact hpure i .D
      have h3 := mul_le_mul_of_nonneg_left h2 h1
      rw [mul_zero] at h3; exact h3
    · -- s i = D, so 0 - q ≤ 0 and gain ≥ 0
      have h1 : 0 - q ≤ 0 := sub_nonpos.mpr hq0
      have h2 : 0 ≤ gain G i s := by
        unfold gain
        have hD : update s i .D = s := by rw [← hsi, update_self]
        rw [hD, sub_nonneg]; exact hpure i .C
      have h3 := mul_le_mul_of_nonpos_left h2 h1
      rw [mul_zero] at h3; exact h3

/-! ### Theorem 7: The Tragedy Conditions and the Stage Game (`thm:main`) -/

/-- **Theorem 7(a), first half:** `s^D` is a Nash equilibrium (pure or mixed)
    iff `g_i(s^D_{-i}) ≥ 0` for every player `i`. -/
theorem thm_main_a_allD (G : StageGame n R) :
    IsMixedNE G (pureMixed (allD n)) ↔ ∀ i, 0 ≤ gain G i (allD n) := by
  rw [isMixedNE_of_pure]
  constructor
  · intro hne i
    unfold gain
    have hD : update (allD n) i .D = allD n := update_self (allD n) i
    rw [hD, sub_nonneg]
    exact hne i .C
  · intro hg i a
    cases a
    · have hD : update (allD n) i .D = allD n := update_self (allD n) i
      have := hg i; unfold gain at this; rw [hD, sub_nonneg] at this; exact this
    · have hD : update (allD n) i .D = allD n := update_self (allD n) i
      rw [hD]; exact le_refl' _

/-- **Theorem 7(a), second half:** `s^C` is a Nash equilibrium (pure or mixed)
    iff `G_i ≤ 0` for every player `i`. -/
theorem thm_main_a_allC (G : StageGame n R) :
    IsMixedNE G (pureMixed (allC n)) ↔ ∀ i, gainAtC G i ≤ 0 := by
  rw [isMixedNE_of_pure]
  constructor
  · intro hne i
    unfold gainAtC gain
    have hC : update (allC n) i .C = allC n := update_self (allC n) i
    rw [hC, sub_nonpos]
    exact hne i .D
  · intro hg i a
    cases a
    · have hC : update (allC n) i .C = allC n := update_self (allC n) i
      rw [hC]; exact le_refl' _
    · have hC : update (allC n) i .C = allC n := update_self (allC n) i
      have := hg i; unfold gainAtC gain at this; rw [hC, sub_nonpos] at this; exact this

/-- **Theorem 7(b):** If Conditions 3 and 4 hold, then `s^D` is the unique Nash
    equilibrium (in pure or mixed strategies), it is strict, and it is strictly
    Pareto-dominated by `s^C` (i.e., Level 2 holds). -/
theorem thm_main_b (G : StageGame n R) (hC3 : CondC3 G) (hC4 : CondC4 G) :
    IsStrictMixedNE G (pureMixed (allD n)) ∧ Level2 G := by
  have hgain_pos : ∀ i s, 0 < gain G i s := (condC3_iff_gain_pos G).mp hC3
  have hstrict : IsStrictMixedNE G (pureMixed (allD n)) := by
    refine ⟨isMixed_pureMixed (allD n), fun i q hq0 hq1 hqne => ?_⟩
    rw [← sub_neg, expectedPayoff_update_sub]
    have hD0 : pureMixed (R := R) (allD n) i = 0 := rfl
    rw [hD0] at hqne ⊢
    have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqne)
    have h0q : 0 - q = -q := by rw [sub_eq_add_neg, zero_add']
    rw [h0q, neg_mul, ← neg_pos, neg_neg]
    have hg : expectedGain G i (pureMixed (allD n)) = gain G i (allD n) :=
      expect_pureMixed (allD n) _
    rw [hg]
    exact mul_pos hqpos (hgain_pos i (allD n))
  have hne : IsMixedNE G (pureMixed (allD n)) :=
    ⟨hstrict.1, fun i q hq0 hq1 => by
      by_cases hq : q = pureMixed (allD n) i
      · rw [hq, update_self]; exact le_refl' _
      · exact le_of_lt (hstrict.2 i q hq0 hq1 hq)⟩
  have huniq : ∀ σ, IsMixedNE G σ → σ = pureMixed (allD n) := by
    intro σ ⟨hσmix, hσne⟩
    funext i
    have hD0 : pureMixed (R := R) (allD n) i = 0 := rfl
    rw [hD0]
    apply Classical.byContradiction; intro hne0
    have hpos : 0 < σ i := lt_of_le_of_ne (hσmix i).1 (Ne.symm hne0)
    have heg : 0 < expectedGain G i σ := by
      unfold expectedGain
      have h0 : expect σ (fun _ => (0 : R)) = 0 := expect_const σ 0
      rw [← h0]
      exact expect_lt hσmix (fun s => hgain_pos i s)
    have hdev := hσne i 0 (le_refl' 0) zero_le_one
    rw [← sub_nonpos, expectedPayoff_update_sub, sub_zero] at hdev
    exact not_le_of_lt (mul_pos hpos heg) hdev
  exact ⟨hstrict, hne, huniq, hC4⟩

/-! ### Theorem 7(c): Counterexample to the Converse of (b) -/

/-- Counterexample payoffs from the proof of Theorem 7(c):
    `(C,C)=(3,3), (C,D)=(0,4), (D,C)=(2,0), (D,D)=(1,1)`. -/
def counterexGame (R : Type) [OrderedField R] : StageGame 2 R where
  U := fun i s =>
    match i.val, s 0, s 1 with
    | 0, .C, .C => 3
    | 0, .C, .D => 0
    | 0, .D, .C => 2
    | 0, .D, .D => 1
    | _, .C, .C => 3
    | _, .C, .D => 4
    | _, .D, .C => 0
    | _, .D, .D => 1

private theorem zero_lt_two' : (0 : R) < 2 := two_pos
private theorem one_lt_two : (1 : R) < 2 := by
  rw [two_eq_one_add_one]
  have := add_lt_add_left zero_lt_one (1 : R); rw [add_zero] at this; exact this
private theorem two_lt_three : (2 : R) < 3 := by
  have h3 : (3 : R) = 2 + 1 := rfl
  rw [h3]; have := add_lt_add_left zero_lt_one (2 : R); rw [add_zero] at this; exact this
private theorem three_lt_four : (3 : R) < 4 := by
  have h4 : (4 : R) = 3 + 1 := rfl
  rw [h4]; have := add_lt_add_left zero_lt_one (3 : R); rw [add_zero] at this; exact this

/-- **Theorem 7(c):** The converse of (b) is false in general. `counterexGame`
    satisfies C1 (`n = 2`), strict C2 (negative externalities), C4, and Level 2
    (unique mixed NE `s^D`, Pareto-dominated by `s^C`), yet C3 fails. -/
theorem thm_main_c :
    CondC1 2 ∧
    CondC2Strict (counterexGame R) ∧
    CondC4 (counterexGame R) ∧
    Level2 (counterexGame R) ∧
    ¬ CondC3 (counterexGame R) := by
  let G := counterexGame R
  have h13 : (1 : R) < 3 := lt_trans one_lt_two two_lt_three
  have h01 : (0 : R) < 1 := zero_lt_one
  have h03 : (0 : R) < 3 := lt_trans h01 h13
  have h14 : (1 : R) < 4 := lt_trans h13 three_lt_four
  have hC1 : CondC1 2 := Nat.le_refl 2
  have hC2 : CondC2Strict G := by
    intro i j s hji
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hji
    · cases h0 : s 0 <;> simp [G, counterexGame, update, h0]
      · exact h03
      · exact one_lt_two
    · cases h1 : s 1 <;> simp [G, counterexGame, update, h1]
      · exact h03
      · exact h14
    · exact absurd rfl hji
  have hC4 : CondC4 G := by
    intro i; rcases fin2_cases i with rfl | rfl <;> simp [G, counterexGame, allC, allD] <;> exact h13
  have hnotC3 : ¬ CondC3 G := by
    intro h
    have h0 := h 0 (allC 2)
    simp [G, counterexGame, update, allC] at h0
    exact not_le_of_lt two_lt_three (le_of_lt h0)
  have hne : IsMixedNE G (pureMixed (allD 2)) := by
    rw [thm_main_a_allD]
    intro i; rcases fin2_cases i with rfl | rfl <;> simp [G, counterexGame, gain, update, allD, sub_zero]
    · exact zero_le_one
    · exact zero_le_one
  have hcol_dom : ∀ s, 0 < gain G 1 s := by
    intro s; cases h0 : s 0 <;> simp [G, counterexGame, gain, update, h0]
    · exact sub_pos.mpr three_lt_four
    · exact sub_pos.mpr h01
  have huniq : ∀ σ, IsMixedNE G σ → σ = pureMixed (allD 2) := by
    intro σ ⟨hσmix, hσne⟩
    have hσ1 : σ 1 = 0 := by
      apply Classical.byContradiction; intro hne0
      have hpos : 0 < σ 1 := lt_of_le_of_ne (hσmix _).1 (Ne.symm hne0)
      have heg : 0 < expectedGain G 1 σ := by
        unfold expectedGain
        rw [← expect_const σ 0]
        exact expect_lt hσmix hcol_dom
      have hdev := hσne 1 0 (le_refl' 0) zero_le_one
      rw [← sub_nonpos, expectedPayoff_update_sub, sub_zero] at hdev
      exact not_le_of_lt (mul_pos hpos heg) hdev
    have hσ0 : σ 0 = 0 := by
      apply Classical.byContradiction; intro hne0
      have hpos : 0 < σ 0 := lt_of_le_of_ne (hσmix _).1 (Ne.symm hne0)
      have heg : expectedGain G 0 σ = 1 := by
        unfold expectedGain expect
        have hlast : Fin.last 1 = (1 : Fin 2) := rfl
        rw [hlast, hσ1, zero_mul, zero_add', sub_zero, one_mul']
        have hD : expect (fun i : Fin 1 => σ i.castSucc)
            (fun s => gain G 0 (snocAction s .D)) = 1 := by
          rw [← expect_const (fun i : Fin 1 => σ i.castSucc) 1]
          apply expect_congr; intro s
          have h1 : snocAction s .D 1 = Action.D := by rw [← hlast]; exact snocAction_last s .D
          simp [G, counterexGame, gain, update, h1, sub_zero]
        exact hD
      have hdev := hσne 0 0 (le_refl' 0) zero_le_one
      rw [← sub_nonpos, expectedPayoff_update_sub, sub_zero, heg, mul_one] at hdev
      exact not_le_of_lt hpos hdev
    funext i; rcases fin2_cases i with rfl | rfl
    · exact hσ0
    · exact hσ1
  exact ⟨hC1, hC2, hC4, ⟨hne, huniq, hC4⟩, hnotC3⟩

/-! ### Theorem 7(d): Symmetric Anonymous Games -/

@[simp] def actInd : Action → Nat
  | .C => 1
  | .D => 0

/-- Count of cooperators in `s : Profile n`. -/
def countC : {k : Nat} → Profile k → Nat
  | 0, _ => 0
  | k + 1, s => countC (fun i : Fin k => s i.castSucc) + actInd (s (Fin.last k))

/-- Count of *other* cooperators faced by player `i` in `s`. -/
def countOtherC {k : Nat} (s : Profile k) (i : Fin k) : Nat :=
  countC s - actInd (s i)

theorem countC_le {k : Nat} (s : Profile k) : countC s ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countC]
    cases s (Fin.last m) <;> simp only [actInd]
    · exact Nat.add_le_add_right (ih _) 1
    · exact Nat.le_trans (ih _) (Nat.le_succ m)

theorem countC_ge_actInd {k : Nat} (s : Profile k) (i : Fin k) : actInd (s i) ≤ countC s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [countC]
    refine Fin.lastCases (motive := fun i => actInd (s i) ≤ countC (fun j : Fin m => s j.castSucc) + actInd (s (Fin.last m))) ?_ ?_ i
    · omega
    · intro j
      have h := ih (fun l : Fin m => s l.castSucc) j
      omega

theorem countC_allC (k : Nat) : countC (allC k) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [countC]
    have hcast : (fun i : Fin m => allC (m + 1) i.castSucc) = allC m := rfl
    rw [hcast, ih]; simp [allC]

theorem countC_allD (k : Nat) : countC (allD k) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [countC]
    have hcast : (fun i : Fin m => allD (m + 1) i.castSucc) = allD m := rfl
    rw [hcast, ih]; simp [allD]

theorem countC_update_C {k : Nat} (s : Profile k) (i : Fin k) :
    countC (update s i .C) = countOtherC s i + 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (motive := fun i => countC (update s i .C) = countOtherC s i + 1) ?_ ?_ i
    · unfold countOtherC
      simp only [countC, update_same, actInd]
      have hcast : (fun j : Fin m => update s (Fin.last m) .C j.castSucc) =
          (fun j : Fin m => s j.castSucc) := by
        funext j; exact update_other s (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)) .C
      rw [hcast]
      cases s (Fin.last m) <;> simp
    · intro j
      have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      have hcast : (fun l : Fin m => update s j.castSucc .C l.castSucc) =
          update (fun l : Fin m => s l.castSucc) j .C := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      have hsub := ih (fun l : Fin m => s l.castSucc) j
      have hpos : actInd (s j.castSucc) ≤ countC (fun l : Fin m => s l.castSucc) :=
        countC_ge_actInd (fun l : Fin m => s l.castSucc) j
      unfold countOtherC at hsub ⊢
      simp only [countC, update_other s hne .C, hcast, hsub]
      cases s (Fin.last m) <;> cases h2 : s j.castSucc <;> simp only [h2, actInd] at hpos ⊢ <;> omega

theorem countC_update_D {k : Nat} (s : Profile k) (i : Fin k) :
    countC (update s i .D) = countOtherC s i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (motive := fun i => countC (update s i .D) = countOtherC s i) ?_ ?_ i
    · unfold countOtherC
      simp only [countC, update_same, actInd]
      have hcast : (fun j : Fin m => update s (Fin.last m) .D j.castSucc) =
          (fun j : Fin m => s j.castSucc) := by
        funext j; exact update_other s (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)) .D
      rw [hcast]
      cases s (Fin.last m) <;> simp
    · intro j
      have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      have hcast : (fun l : Fin m => update s j.castSucc .D l.castSucc) =
          update (fun l : Fin m => s l.castSucc) j .D := by
        funext l; unfold update
        by_cases hlj : l = j
        · simp [hlj]
        · have hne' : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.castSucc_inj.mp h); simp [hlj, hne']
      have hsub := ih (fun l : Fin m => s l.castSucc) j
      have hpos : actInd (s j.castSucc) ≤ countC (fun l : Fin m => s l.castSucc) :=
        countC_ge_actInd (fun l : Fin m => s l.castSucc) j
      unfold countOtherC at hsub ⊢
      simp only [countC, update_other s hne .D, hcast, hsub]
      cases s (Fin.last m) <;> cases h2 : s j.castSucc <;> simp only [h2, actInd] at hpos ⊢ <;> omega

theorem countOtherC_update {k : Nat} (s : Profile k) (i : Fin k) (a : Action) :
    countOtherC (update s i a) i = countOtherC s i := by
  cases a
  · change countC (update s i .C) - actInd (update s i .C i) = countOtherC s i
    rw [countC_update_C, update_same]; simp only [actInd]; omega
  · change countC (update s i .D) - actInd (update s i .D i) = countOtherC s i
    rw [countC_update_D, update_same]; simp only [actInd]; omega

/-- Profile where players `0, …, m-1` cooperate and players `m, …, n-1` defect. -/
def firstMCoop (n m : Nat) : Profile n :=
  fun i => if i.val < m then Action.C else Action.D

theorem countC_firstMCoop (n m : Nat) (hm : m ≤ n) :
    countC (firstMCoop n m) = m := by
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hm
    subst this; rfl
  | succ k ih =>
    simp only [countC, firstMCoop]
    have hcast : (fun i : Fin k => if i.castSucc.val < m then Action.C else Action.D) =
        firstMCoop k m := rfl
    rw [hcast]
    by_cases hmk : m ≤ k
    · have hlt : ¬ k < m := by omega
      simp [Fin.last, hlt, ih hmk]
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have hcastC : firstMCoop k (k + 1) = allC k := by
        funext i; unfold firstMCoop allC
        simp [Nat.lt_succ_of_lt i.isLt]
      rw [hcastC, countC_allC]
      simp [Fin.last]

/-- A stage game is symmetric and anonymous if payoffs depend only on own action
    and the number `k` of other cooperators (`uC k`, `uD k`). -/
def IsSymmAnon (G : StageGame n R) (uC uD : Nat → R) : Prop :=
  ∀ i s, G.U i s = match s i with
    | .C => uC (countOtherC s i)
    | .D => uD (countOtherC s i)

/-- **Theorem 7(d):** In a symmetric anonymous game (`n ≥ 2`), if `s^D` is the
    unique Nash equilibrium in pure strategies, then Condition 3 holds. -/
theorem thm_main_d (hn : 2 ≤ n) (G : StageGame n R) (uC uD : Nat → R)
    (hsym : IsSymmAnon G uC uD)
    (huniqPure : IsPureNE G (allD n) ∧ ∀ s, IsPureNE G s → s = allD n) :
    CondC3 G := by
  let d : Nat → R := fun k => uD k - uC k
  have hd_pos : ∀ t, t < n → 0 < d (n - 1 - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hnotNE : ¬ IsPureNE G (allC n) := by
        intro hne
        have heq := huniqPure.2 (allC n) hne
        have h0 := congrFun heq ⟨0, by omega⟩
        simp [allC, allD] at h0
      apply Classical.byContradiction; intro hnot
      have hle : d (n - 1) ≤ 0 := not_lt_iff_le.mp hnot
      apply hnotNE
      intro i a
      cases a
      · have hC : update (allC n) i .C = allC n := update_self (allC n) i
        rw [hC]; exact le_refl' _
      · rw [hsym i (update (allC n) i .D), hsym i (allC n), update_same,
            countOtherC_update]
        have hc : countOtherC (allC n) i = n - 1 := by
          unfold countOtherC; rw [countC_allC]; simp [allC]
        rw [hc]
        exact sub_nonpos.mp hle
    | succ r ih =>
      intro hsr
      have hr : r < n := Nat.lt_of_succ_lt hsr
      have hprev : 0 < d (n - 1 - r) := ih hr
      let m := n - 1 - r
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ n := by omega
      have hm_sub : n - 1 - (r + 1) = m - 1 := by omega
      rw [hm_sub]
      let s := firstMCoop n m
      have hs_ne : s ≠ allD n := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp [s, firstMCoop, allD] at h0
        omega
      have hnotNE : ¬ IsPureNE G s := fun hne => hs_ne (huniqPure.2 s hne)
      apply Classical.byContradiction; intro hnot
      have hle : d (m - 1) ≤ 0 := not_lt_iff_le.mp hnot
      apply hnotNE
      intro i a
      have hcnt : countC s = m := countC_firstMCoop n m hm_le
      cases hsi : s i
      · cases a
        · rw [← hsi, update_self]; exact le_refl' _
        · rw [hsym i (update s i .D), hsym i s, update_same, hsi, countOtherC_update]
          have hoth : countOtherC s i = m - 1 := by
            unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
          rw [hoth]
          exact sub_nonpos.mp hle
      · cases a
        · rw [hsym i (update s i .C), hsym i s, update_same, hsi, countOtherC_update]
          have hoth : countOtherC s i = m := by
            unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
          rw [hoth]
          exact le_of_lt (sub_pos.mp hprev)
        · rw [← hsi, update_self]; exact le_refl' _
  intro i s
  have hoth_lt : countOtherC s i < n := by
    have h1 := countC_le s
    cases hsi : s i
    · have hpos : 1 ≤ countC s := by
        have := countC_ge_actInd s i; rw [hsi] at this; exact this
      unfold countOtherC; rw [hsi]; simp only [actInd]; omega
    · have hlt : countC s < n := by
        have h2 := countC_update_C s i
        have hle := countC_le (update s i .C)
        unfold countOtherC at h2; rw [hsi] at h2; simp only [actInd] at h2; omega
      unfold countOtherC; rw [hsi]; simp only [actInd]; omega
  rw [hsym i (update s i .C), hsym i (update s i .D), update_same, update_same,
      countOtherC_update, countOtherC_update]
  have ht : n - 1 - countOtherC s i < n := by omega
  have heq : n - 1 - (n - 1 - countOtherC s i) = countOtherC s i := by omega
  have hpos := hd_pos (n - 1 - countOtherC s i) ht
  rw [heq] at hpos
  exact sub_pos.mp hpos

/-- **Theorem 7(d), equivalence:** For identical players (`n ≥ 2`),
    Level 2 holds iff Conditions 3 and 4 hold. -/
theorem thm_main_d_iff (hn : 2 ≤ n) (G : StageGame n R) (uC uD : Nat → R)
    (hsym : IsSymmAnon G uC uD) :
    Level2 G ↔ CondC3 G ∧ CondC4 G := by
  constructor
  · intro ⟨hne, huniq, hC4⟩
    have hpureNE : IsPureNE G (allD n) := isMixedNE_of_pure.mp hne
    have hpureUniq : ∀ s, IsPureNE G s → s = allD n := by
      intro s hs
      have hmix := isMixedNE_of_pure.mpr hs
      have heq := huniq (pureMixed s) hmix
      funext i
      have hi := congrFun heq i
      unfold pureMixed allD at hi
      cases hsi : s i
      · rw [hsi] at hi; exact absurd hi.symm OrderedField.zero_ne_one
      · rfl
    exact ⟨thm_main_d hn G uC uD hsym ⟨hpureNE, hpureUniq⟩, hC4⟩
  · intro ⟨hC3, hC4⟩
    exact (thm_main_b G hC3 hC4).2

/-! ### Section 3.7: Game-Theoretic Measures (Symmetric 2-Player PD & PoA Example) -/

/-- A symmetric 2-player game parameterized by standard payoffs `T, R_pay, P_pay, S`. -/
def symmTwoPlayer (T R_pay P_pay S : R) : StageGame 2 R where
  U := fun i s =>
    let me := s i
    let other := s (if i = 0 then 1 else 0)
    match me, other with
    | .C, .C => R_pay
    | .C, .D => S
    | .D, .C => T
    | .D, .D => P_pay

/-- **Section 3.7:** In a symmetric two-player game, Conditions 3 and 4 together
    are exactly the prisoner's dilemma ordering `T > R > P > S`. -/
theorem symm_two_player_pd_iff (T R_pay P_pay S : R) :
    CondC3 (symmTwoPlayer T R_pay P_pay S) ∧ CondC4 (symmTwoPlayer T R_pay P_pay S) ↔
      (R_pay < T ∧ P_pay < R_pay ∧ S < P_pay) := by
  constructor
  · intro ⟨hC3, hC4⟩
    have hTR := hC3 0 (allC 2)
    have hPS := hC3 0 (allD 2)
    have hRP := hC4 0
    simp [symmTwoPlayer, update, allC, allD] at hTR hPS hRP
    exact ⟨hTR, hRP, hPS⟩
  · intro ⟨hTR, hRP, hPS⟩
    constructor
    · intro i s
      rcases fin2_cases i with rfl | rfl
      · cases h1 : s 1 <;> simp [symmTwoPlayer, update, h1]
        · exact hTR
        · exact hPS
      · cases h0 : s 0 <;> simp [symmTwoPlayer, update, h0]
        · exact hTR
        · exact hPS
    · intro i; rcases fin2_cases i with rfl | rfl <;> simp [symmTwoPlayer, allC, allD] <;> exact hRP

/-- Total additive welfare `W(s) = ∑_i U_i(s)`. -/
def totalWelfare (G : StageGame n R) (s : Profile n) : R :=
  finSum (fun i => G.U i s)

/-- **Section 3.7 PoA Counterexample:** Symmetric 2-player game with
    `T = 10, R = 3, P = 1, S = 0` satisfies C1, strict C2, C3, C4;
    `W(s^C) = 6`, `W(s^D) = 2`, `W(C,D) = 10`, so `U_coop / U_nash = 3`
    while `max_s W(s) / W(s^D) = 5`. -/
theorem poa_counterexample :
    let G := symmTwoPlayer (10 : R) 3 1 0
    CondC3 G ∧ CondC4 G ∧ CondC2Strict G ∧
    totalWelfare G (allC 2) = 6 ∧
    totalWelfare G (allD 2) = 2 ∧
    totalWelfare G (update (allC 2) 0 .D) = 10 ∧
    (∀ s, totalWelfare G s ≤ 10) ∧
    totalWelfare G (allC 2) / totalWelfare G (allD 2) = 3 ∧
    totalWelfare G (update (allC 2) 0 .D) / totalWelfare G (allD 2) = 5 := by
  intro G
  have h01 : (0 : R) < 1 := zero_lt_one
  have h13 : (1 : R) < 3 := lt_trans one_lt_two two_lt_three
  have h3_10 : (3 : R) < 10 := by
    have h3 : (3 : R) = ofNat 3 := rfl
    have h10 : (10 : R) = ofNat 3 + ofNat 7 := by rw [← ofNat_add]; rfl
    rw [h3, h10]; have := add_lt_add_left (ofNat_pos (R := R) (n := 7) (by decide)) (ofNat 3)
    rw [add_zero] at this; exact this
  have h1_10 : (1 : R) < 10 := lt_trans h13 h3_10
  have h03 : (0 : R) < 3 := lt_trans h01 h13
  have hPD := (symm_two_player_pd_iff (10 : R) 3 1 0).mpr ⟨h3_10, h13, h01⟩
  have hC2 : CondC2Strict G := by
    intro i j s hji
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hji
    · cases h0 : s 0 <;> simp [G, symmTwoPlayer, update, h0]
      · exact h03
      · exact h1_10
    · cases h1 : s 1 <;> simp [G, symmTwoPlayer, update, h1]
      · exact h03
      · exact h1_10
    · exact absurd rfl hji
  have hWC : totalWelfare G (allC 2) = 6 := by
    unfold totalWelfare; rw [finSum_two]
    have : G.U 0 (allC 2) + G.U 1 (allC 2) = 3 + 3 := rfl
    change G.U 0 (allC 2) + G.U 1 (allC 2) = 6
    rw [this]; change ofNat 3 + ofNat 3 = ofNat 6; rw [← ofNat_add]
  have hWD : totalWelfare G (allD 2) = 2 := by
    unfold totalWelfare; rw [finSum_two]
    have : G.U 0 (allD 2) + G.U 1 (allD 2) = 1 + 1 := rfl
    change G.U 0 (allD 2) + G.U 1 (allD 2) = 2
    rw [this]; exact two_eq_one_add_one.symm
  have hWDC : totalWelfare G (update (allC 2) 0 .D) = 10 := by
    unfold totalWelfare; rw [finSum_two]
    have h0 : G.U 0 (update (allC 2) 0 .D) = 10 := by simp [G, symmTwoPlayer, update, allC]
    have h1 : G.U 1 (update (allC 2) 0 .D) = 0 := by simp [G, symmTwoPlayer, update, allC]
    change G.U 0 (update (allC 2) 0 .D) + G.U 1 (update (allC 2) 0 .D) = 10
    rw [h0, h1, add_zero]
  have hWmax : ∀ s, totalWelfare G s ≤ 10 := by
    intro s; unfold totalWelfare; rw [finSum_two]
    change G.U 0 s + G.U 1 s ≤ 10
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [G, symmTwoPlayer, h0, h1]
    · have : (3 : R) + 3 = ofNat 6 := by change ofNat 3 + ofNat 3 = ofNat 6; rw [← ofNat_add]
      rw [this]
      have h10 : (10 : R) = ofNat 6 + ofNat 4 := by rw [← ofNat_add]; rfl
      rw [h10]; have := add_le_add_left' (ofNat_nonneg (R := R) 4) (ofNat 6)
      rw [add_zero] at this; exact this
    · rw [zero_add']; exact le_refl' 10
    · rw [add_zero]; exact le_refl' 10
    · rw [← two_eq_one_add_one]
      have h10 : (10 : R) = ofNat 2 + ofNat 8 := by rw [← ofNat_add]; rfl
      rw [h10]; have := add_le_add_left' (ofNat_nonneg (R := R) 8) (ofNat 2)
      rw [add_zero] at this; exact this
  have h2ne : (2 : R) ≠ 0 := ne_of_gt two_pos
  have hratio1 : (6 : R) / 2 = 3 := by
    apply mul_right_cancel h2ne
    rw [mul_div_cancel h2ne]
    change (6 : R) = ofNat 3 * ofNat 2; rw [← ofNat_mul]; rfl
  have hratio2 : (10 : R) / 2 = 5 := by
    apply mul_right_cancel h2ne
    rw [mul_div_cancel h2ne]
    change (10 : R) = ofNat 5 * ofNat 2; rw [← ofNat_mul]; rfl
  exact ⟨hPD.1, hPD.2, hC2, hWC, hWD, hWDC, hWmax,
    by rw [hWC, hWD]; exact hratio1,
    by rw [hWDC, hWD]; exact hratio2⟩

/-! ### Additional Supporting Stage-Game Theorems (Sections 3.2, 3.8, and 5) -/

/-- Weak negative externalities: one player's defection weakly lowers every other player's payoff. -/
def CondC2Weak (G : StageGame n R) : Prop :=
  ∀ (i j : Fin n) (s : Profile n), j ≠ i → G.U i (update s j .D) ≤ G.U i (update s j .C)

/-- **After Proposition 8:** Negative externalities imply the defector floor
    `U_i(D, s_{-i}) ≥ P_i = U_i(s^D)` for every player `i` and profile `s`. -/
theorem condC2Weak_implies_defectorFloor (G : StageGame n R) (hC2 : CondC2Weak G)
    (i : Fin n) (s : Profile n) :
    punishPayoff G i ≤ G.U i (update s i .D) := by
  -- Flip players 0, 1, ..., n-1 from s to D one by one; player i is already D.
  let step : Nat → Profile n := fun k j => if j.val < k then Action.D else update s i .D j
  have hstep_mono : ∀ k, k ≤ n → G.U i (step k) ≤ G.U i (update s i .D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : step 0 = update s i .D := by funext j; simp [step]
      rw [h0]; exact le_refl' _
    | succ m ih =>
      intro hsm
      have hm : m < n := by omega
      let j0 : Fin n := ⟨m, hm⟩
      have hstep_upd : step (m + 1) = update (step m) j0 .D := by
        funext j; unfold step update
        by_cases hj : j = j0
        · subst hj; simp [j0]
        · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          have hiff : (j.val < m + 1) ↔ (j.val < m) := by omega
          simp [hj, hiff]
      rw [hstep_upd]
      by_cases hji : j0 = i
      · subst hji
        have hD : step j0.val j0 = Action.D := by
          unfold step; simp [update_same]
        have hself : update (step j0.val) j0 .D = step j0.val := by
          rw [← hD, update_self]
        rw [hself]
        exact ih (by omega)
      · have hstep_le : G.U i (update (step m) j0 .D) ≤ G.U i (step m) := by
          cases hjm : step m j0
          · have hC : update (step m) j0 .C = step m := by rw [← hjm, update_self]
            have h := hC2 i j0 (step m) hji
            rw [hC] at h; exact h
          · have hD : update (step m) j0 .D = step m := by rw [← hjm, update_self]
            rw [hD]; exact le_refl' _
        exact le_trans' hstep_le (ih (by omega))
  have hallD : step n = allD n := by
    funext j; unfold step allD; simp [j.isLt]
  have hfin := hstep_mono n (Nat.le_refl n)
  rw [hallD] at hfin
  exact hfin

/-- **Section 5 (Scope paragraph):** Level 1 holds iff `g_i(s^D_{-i}) ≥ 0` and `v_i > 0`
    for every player `i`. -/
theorem level1_iff (G : StageGame n R) :
    Level1 G ↔ (∀ i, 0 ≤ gain G i (allD n)) ∧ CondC4 G := by
  unfold Level1
  rw [thm_main_a_allD]

/-- **Section 3.7 (PoA mixed certificate & welfare-loss identities):**
    For `G = symmTwoPlayer 10 3 1 0`, expected welfare under *any* mixed profile `σ`
    is at most `10`, `s^D` is the unique mixed NE with welfare `2`, and for any
    `W_opt > 0`, `W_ne > 0`, `1 - 1 / (W_opt / W_ne) = (W_opt - W_ne) / W_opt`. -/
def expectedWelfare (G : StageGame n R) (σ : Fin n → R) : R :=
  expect σ (totalWelfare G)

theorem poa_mixed_certificate :
    let G := symmTwoPlayer (10 : R) 3 1 0
    (∀ σ, IsMixed σ → expectedWelfare G σ ≤ 10) ∧
    Level2 G ∧
    expectedWelfare G (pureMixed (allD 2)) = 2 := by
  intro G
  have hpoa := poa_counterexample (R := R)
  have huniq := (thm_main_b G hpoa.1 hpoa.2.1).2
  refine ⟨fun σ hσ => ?_, huniq, ?_⟩
  · unfold expectedWelfare
    rw [← expect_const σ (10 : R)]
    exact expect_le hσ hpoa.2.2.2.2.2.2.1
  · unfold expectedWelfare
    rw [expect_pureMixed]
    exact hpoa.2.2.2.2.1

theorem fraction_lost_eq {W_opt W_ne : R} (hopt : 0 < W_opt) (hne : 0 < W_ne) :
    1 - 1 / (W_opt / W_ne) = (W_opt - W_ne) / W_opt := by
  have hopt_ne : W_opt ≠ 0 := ne_of_gt hopt
  have hne_ne : W_ne ≠ 0 := ne_of_gt hne
  have hinv : 1 / (W_opt / W_ne) = W_ne / W_opt := by
    apply mul_right_cancel (ne_of_gt (div_pos hopt hne))
    rw [mul_div_cancel (ne_of_gt (div_pos hopt hne)),
        div_mul_div W_ne W_opt W_opt W_ne hopt_ne hne_ne,
        mul_comm' W_ne W_opt, div_self (mul_ne_zero hopt_ne hne_ne)]
  rw [hinv, sub_div, div_self hopt_ne]

theorem symmetric_welfare_ratio (hn : 0 < n) (G : StageGame n R) (R_pay P_pay : R)
    (hR : ∀ i, G.U i (allC n) = R_pay) (hP : ∀ i, G.U i (allD n) = P_pay) (hPne : P_pay ≠ 0) :
    totalWelfare G (allC n) / totalWelfare G (allD n) = R_pay / P_pay := by
  have hWC : totalWelfare G (allC n) = ofNat n * R_pay := by
    unfold totalWelfare; rw [finSum_congr hR, finSum_const]
  have hWD : totalWelfare G (allD n) = ofNat n * P_pay := by
    unfold totalWelfare; rw [finSum_congr hP, finSum_const]
  have hn_ne : (ofNat n : R) ≠ 0 := ne_of_gt (ofNat_pos hn)
  rw [hWC, hWD, div_eq_div_iff (mul_ne_zero hn_ne hPne) hPne,
      mul_assoc', mul_comm' R_pay P_pay, ← mul_assoc', mul_comm' (ofNat n) P_pay,
      mul_comm' (P_pay * ofNat n) R_pay]

/-- **Section 5 (Three-player warning):** With `n = 3` players, checking only the two
    uniform comparisons `g_i(s^C_{-i}) > 0` and `g_i(s^D_{-i}) > 0` does NOT imply
    Condition 3 (dominance), even in a symmetric anonymous game satisfying C4. -/
def threePlayerCounterex (R : Type) [OrderedField R] : StageGame 3 R where
  U := fun i s =>
    let k := countOtherC s i
    match s i with
    | .C => if k = 2 then 2 else if k = 1 then 1 else 0
    | .D => if k = 2 then 3 else if k = 1 then 0 else 1

theorem three_player_uniform_not_C3 :
    let G := threePlayerCounterex R
    (∀ i, 0 < gain G i (allC 3)) ∧
    (∀ i, 0 < gain G i (allD 3)) ∧
    CondC4 G ∧
    ¬ CondC3 G := by
  intro G
  have h23 : (2 : R) < 3 := two_lt_three
  have h01 : (0 : R) < 1 := zero_lt_one
  have h12 : (1 : R) < 2 := one_lt_two
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold gain G threePlayerCounterex
    have hc : countOtherC (allC 3) i = 2 := by
      unfold countOtherC; rw [countC_allC]; simp [allC]
    simp only [update_same, countOtherC_update, hc, ↓reduceIte]
    exact sub_pos.mpr h23
  · unfold gain G threePlayerCounterex
    have hc : countOtherC (allD 3) i = 0 := by
      unfold countOtherC; rw [countC_allD]; simp [allD]
    simp only [update_same, countOtherC_update, hc]
    exact sub_pos.mpr h01
  · unfold G threePlayerCounterex
    have hcC : countOtherC (allC 3) i = 2 := by
      unfold countOtherC; rw [countC_allC]; simp [allC]
    have hcD : countOtherC (allD 3) i = 0 := by
      unfold countOtherC; rw [countC_allD]; simp [allD]
    simp only [allC, allD, hcC, hcD]
    exact h12
  · intro hC3
    let s : Profile 3 := fun j => if j.val = 0 then Action.C else Action.D
    have h1 := hC3 ⟨1, by decide⟩ s
    unfold G threePlayerCounterex at h1
    have hcnt : countC s = 1 := by
      have hs : s = firstMCoop 3 1 := by
        funext j; unfold s firstMCoop
        by_cases h0 : j.val = 0
        · simp [h0]
        · have h1 : ¬ j.val < 1 := by omega
          simp only [h0, h1, ↓reduceIte]
      rw [hs]; exact countC_firstMCoop 3 1 (by decide)
    have hc : countOtherC s ⟨1, by decide⟩ = 1 := by
      unfold countOtherC; rw [hcnt]
      change 1 - actInd (if (1 : Nat) = 0 then Action.C else Action.D) = 1
      decide
    simp only [update_same, countOtherC_update, hc] at h1
    exact not_le_of_lt h1 zero_le_one

end StageGameTheory
end Tragedy
