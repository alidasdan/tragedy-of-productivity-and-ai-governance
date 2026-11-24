import Tragedy.OrderedField
import Tragedy.StageGame

/-!
# Infinitely Repeated Games and Proposition 8 (`prop:trigger`)

Formalizes the full infinite-horizon discounted repeated game with:
1. Binary public-signal monitoring (`alarm : Bool`, zero false alarms under `s^C`,
   single-deviator detection probability `ψ_i ∈ (0, 1]`), arbitrary mixed public
   strategies, exact Bellman recursion, and the **One-Shot Deviation Principle**
   proved from continuity at infinity (`pub_osdp`).
   - **Proposition 8(i)**: The trigger arrangement is a perfect public equilibrium
     iff `(1 - δ) * G_i ≤ δ * ψ_i * v_i` for every player `i` (equivalently
     `τ_i ≤ ψ_i * δ / (1 - δ)`).
   - **Proposition 8(ii)**: Assuming in addition `U_i(D, s_{-i}) ≥ P_i` for all
     `i, s_{-i}`, a perfect public equilibrium in which `s^C` is played in every
     period on path exists iff `(1 - δ) * G_i ≤ δ * ψ_i * v_i` for every `i`.
2. Perfect monitoring (public history of full action profiles `List (Profile n)`),
   arbitrary mixed behavioral strategies, exact Bellman recursion, and the
   **One-Shot Deviation Principle** (`perf_osdp`).
   - **Proposition 8(iii)**: Assuming `U_i(D, s_{-i}) ≥ P_i` for all `i, s_{-i}`,
     a subgame-perfect equilibrium in which `s^C` is played in every period on
     path exists iff `(1 - δ) * G_i ≤ δ * v_i` for every `i`.
-/

namespace Tragedy
open OrderedField CompleteOrderedField

section Bounds
variable {n : Nat} {R : Type} [OrderedField R]

/-- Finite enumeration of uniform payoff bounds for any function `f : Profile k → R`. -/
noncomputable def minProfile : {k : Nat} → (Profile k → R) → R
  | 0, f => f Fin.elim0
  | k + 1, f =>
      -(maxVal (-minProfile (fun s : Profile k => f (snocAction s .C)))
               (-minProfile (fun s : Profile k => f (snocAction s .D))))

noncomputable def maxProfile : {k : Nat} → (Profile k → R) → R
  | 0, f => f Fin.elim0
  | k + 1, f =>
      maxVal (maxProfile (fun s : Profile k => f (snocAction s .C)))
             (maxProfile (fun s : Profile k => f (snocAction s .D)))

theorem minProfile_le {k : Nat} (f : Profile k → R) (s : Profile k) :
    minProfile f ≤ f s := by
  induction k with
  | zero =>
    have heq : s = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [heq]; exact le_refl' _
  | succ m ih =>
    simp only [minProfile]
    rw [← snocAction_eq s]
    cases s (Fin.last m)
    · have h1 := le_maxVal_left (-minProfile (fun s' : Profile m => f (snocAction s' .C)))
        (-minProfile (fun s' : Profile m => f (snocAction s' .D)))
      have h2 := neg_le_neg h1; rw [neg_neg] at h2
      exact le_trans' h2 (ih (fun s' => f (snocAction s' .C)) (fun j => s j.castSucc))
    · have h1 := le_maxVal_right (-minProfile (fun s' : Profile m => f (snocAction s' .C)))
        (-minProfile (fun s' : Profile m => f (snocAction s' .D)))
      have h2 := neg_le_neg h1; rw [neg_neg] at h2
      exact le_trans' h2 (ih (fun s' => f (snocAction s' .D)) (fun j => s j.castSucc))

theorem le_maxProfile {k : Nat} (f : Profile k → R) (s : Profile k) :
    f s ≤ maxProfile f := by
  induction k with
  | zero =>
    have heq : s = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [heq]; exact le_refl' _
  | succ m ih =>
    simp only [maxProfile]
    rw [← snocAction_eq s]
    cases s (Fin.last m)
    · exact le_trans' (ih (fun s' => f (snocAction s' .C)) (fun j => s j.castSucc)) (le_maxVal_left _ _)
    · exact le_trans' (ih (fun s' => f (snocAction s' .D)) (fun j => s j.castSucc)) (le_maxVal_right _ _)

theorem expect_bounds {k : Nat} {σ : Fin k → R} (hσ : IsMixed σ) (f : Profile k → R) :
    minProfile f ≤ expect σ f ∧ expect σ f ≤ maxProfile f := by
  constructor
  · rw [← expect_const σ (minProfile f)]
    exact expect_le hσ (minProfile_le f)
  · rw [← expect_const σ (maxProfile f)]
    exact expect_le hσ (le_maxProfile f)

end Bounds

/-! ### Part I: Binary Public-Signal Repeated Game (Proposition 8(i) and 8(ii)) -/

section PublicMonitoring
variable {n : Nat} {R : Type} [CompleteOrderedField R]

/-- Public history of binary alarm signals (`true` = alarm, `false` = no alarm),
    stored most-recent first (`b :: h`). -/
abbrev PubHist := List Bool

/-- Mixed public strategy: assigns cooperation probability `σ h ∈ [0, 1]` to each public history. -/
abbrev PubStrat (R : Type) := PubHist → R

def IsValidPubStrat (τ : PubStrat R) : Prop :=
  ∀ h, 0 ≤ τ h ∧ τ h ≤ 1

def IsValidPubProfile (σ : Fin n → PubStrat R) : Prop :=
  ∀ i, IsValidPubStrat (σ i)

theorem isMixed_pubAt {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (h : PubHist) :
    IsMixed (fun i => σ i h) := fun i => hσ i h

/-- Binary public signal model from Section 3.2:
    no false alarms under `s^C`, single-deviator alarm probability `ψ_i ∈ (0, 1]`. -/
structure PublicSignal (n : Nat) (R : Type) [OrderedField R] where
  alarmProb : Profile n → R
  ψ : Fin n → R
  prob_bounds : ∀ s, 0 ≤ alarmProb s ∧ alarmProb s ≤ 1
  no_false_alarm : alarmProb (allC n) = 0
  ψ_pos : ∀ i, 0 < ψ i
  ψ_le_one : ∀ i, ψ i ≤ 1
  single_dev : ∀ i, alarmProb (update (allC n) i .D) = ψ i

/-- Expected stage payoff of player `i` at relative period `t` starting from public history `h`. -/
def pubPeriodPayoff (G : StageGame n R) (sig : PublicSignal n R)
    (σ : Fin n → PubStrat R) (i : Fin n) : Nat → PubHist → R
  | 0, h => expectedPayoff G i (fun j => σ j h)
  | t + 1, h =>
      let pA := expect (fun j => σ j h) sig.alarmProb
      pA * pubPeriodPayoff G sig σ i t (true :: h) +
      (1 - pA) * pubPeriodPayoff G sig σ i t (false :: h)

theorem expect_alarmProb_bounds (sig : PublicSignal n R) {σ : Fin n → R} (hσ : IsMixed σ) :
    0 ≤ expect σ sig.alarmProb ∧ expect σ sig.alarmProb ≤ 1 := by
  constructor
  · rw [← expect_const σ 0]; exact expect_le hσ (fun s => (sig.prob_bounds s).1)
  · rw [← expect_const σ 1]; exact expect_le hσ (fun s => (sig.prob_bounds s).2)

theorem pubPeriodPayoff_bounds (G : StageGame n R) (sig : PublicSignal n R)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n) (t : Nat) (h : PubHist) :
    minProfile (G.U i) ≤ pubPeriodPayoff G sig σ i t h ∧
    pubPeriodPayoff G sig σ i t h ≤ maxProfile (G.U i) := by
  induction t generalizing h with
  | zero => exact expect_bounds (isMixed_pubAt hσ h) (G.U i)
  | succ k ih =>
    simp only [pubPeriodPayoff]
    have hp := expect_alarmProb_bounds sig (isMixed_pubAt hσ h)
    have hT := ih (true :: h)
    have hF := ih (false :: h)
    constructor
    · calc
        minProfile (G.U i)
          = expect (fun j => σ j h) sig.alarmProb * minProfile (G.U i) +
            (1 - expect (fun j => σ j h) sig.alarmProb) * minProfile (G.U i) := by
              rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
        _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left hT.1 hp.1)
            (mul_le_mul_of_nonneg_left hF.1 (sub_nonneg.mpr hp.2))
    · calc
        _ ≤ expect (fun j => σ j h) sig.alarmProb * maxProfile (G.U i) +
            (1 - expect (fun j => σ j h) sig.alarmProb) * maxProfile (G.U i) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hT.2 hp.1)
            (mul_le_mul_of_nonneg_left hF.2 (sub_nonneg.mpr hp.2))
        _ = maxProfile (G.U i) := by
          rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']

/-- Continuation value (discounted average payoff) of player `i` under `σ` starting at `h`. -/
noncomputable def pubContVal (G : StageGame n R) (sig : PublicSignal n R) (δ : R)
    (σ : Fin n → PubStrat R) (i : Fin n) (h : PubHist) : R :=
  discAvg δ (fun t => pubPeriodPayoff G sig σ i t h)

theorem pubContVal_bounds (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n) (h : PubHist) :
    minProfile (G.U i) ≤ pubContVal G sig δ σ i h ∧
    pubContVal G sig δ σ i h ≤ maxProfile (G.U i) := by
  have hb := fun t => pubPeriodPayoff_bounds G sig hσ i t h
  unfold pubContVal
  constructor
  · rw [← discAvg_const hδ0 hδ1 (minProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 (fun _ => ⟨le_refl' _, le_refl' _⟩) hb (fun t => (hb t).1)
  · rw [← discAvg_const hδ0 hδ1 (maxProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 hb (fun _ => ⟨le_refl' _, le_refl' _⟩) (fun t => (hb t).2)

/-- Exact Bellman recursion for `pubContVal`. -/
theorem pubContVal_bellman (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n) (h : PubHist) :
    pubContVal G sig δ σ i h =
      (1 - δ) * expectedPayoff G i (fun j => σ j h) +
      δ * (expect (fun j => σ j h) sig.alarmProb * pubContVal G sig δ σ i (true :: h) +
           (1 - expect (fun j => σ j h) sig.alarmProb) * pubContVal G sig δ σ i (false :: h)) := by
  unfold pubContVal
  rw [discAvg_bellman hδ0 hδ1 (fun t => pubPeriodPayoff_bounds G sig hσ i t h)]
  congr 1
  congr 1
  simp only [pubPeriodPayoff]
  have hT := fun t => pubPeriodPayoff_bounds G sig hσ i t (true :: h)
  have hF := fun t => pubPeriodPayoff_bounds G sig hσ i t (false :: h)
  have hp := expect_alarmProb_bounds sig (isMixed_pubAt hσ h)
  let pA := expect (fun j => σ j h) sig.alarmProb
  have hTb : ∀ t, pA * minProfile (G.U i) ≤ pA * pubPeriodPayoff G sig σ i t (true :: h) ∧
      pA * pubPeriodPayoff G sig σ i t (true :: h) ≤ pA * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hT t).1 hp.1, mul_le_mul_of_nonneg_left (hT t).2 hp.1⟩
  have hFb : ∀ t, (1 - pA) * minProfile (G.U i) ≤ (1 - pA) * pubPeriodPayoff G sig σ i t (false :: h) ∧
      (1 - pA) * pubPeriodPayoff G sig σ i t (false :: h) ≤ (1 - pA) * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hF t).1 (sub_nonneg.mpr hp.2),
     mul_le_mul_of_nonneg_left (hF t).2 (sub_nonneg.mpr hp.2)⟩
  rw [discAvg_add hδ0 hδ1 hTb hFb,
      discAvg_smul hδ0 hδ1 pA hT,
      discAvg_smul hδ0 hδ1 (1 - pA) hF]

/-- Private history of a player under binary public monitoring:
    list of `(own_action, public_alarm)` pairs, most recent first. -/
abbrev PrivHist := List (Action × Bool)

/-- Public projection of a private history. -/
def pubProj (h : PrivHist) : PubHist := h.map Prod.snd

/-- General mixed behavioral strategy conditioning on own past actions AND public alarms. -/
abbrev PrivStrat (R : Type) := PrivHist → R

def IsValidPrivStrat (τ : PrivStrat R) : Prop :=
  ∀ h, 0 ≤ τ h ∧ τ h ≤ 1

/-- Lift a public strategy to a private-history strategy ignoring own past actions. -/
def liftPub (τ : PubStrat R) : PrivStrat R := fun h => τ (pubProj h)

theorem isValidPrivStrat_liftPub {τ : PubStrat R} (hτ : IsValidPubStrat τ) :
    IsValidPrivStrat (liftPub τ) := fun h => hτ (pubProj h)

/-- Expected stage payoff at relative period `t` when opponents play public profile `σ`
    and player `i` deviates with an arbitrary private-history strategy `τ : PrivStrat R`
    starting from private history `h`. -/
def privPeriodPayoff (G : StageGame n R) (sig : PublicSignal n R)
    (σ : Fin n → PubStrat R) (i : Fin n) (τ : PrivStrat R) : Nat → PrivHist → R
  | 0, h => expectedPayoff G i (update (fun j => σ j (pubProj h)) i (τ h))
  | t + 1, h =>
      let hp := pubProj h
      let q := τ h
      let pAC := expect (update (fun j => σ j hp) i 1) sig.alarmProb
      let pAD := expect (update (fun j => σ j hp) i 0) sig.alarmProb
      q * (pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) +
           (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h)) +
      (1 - q) * (pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) +
                 (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h))

theorem privPeriodPayoff_bounds (G : StageGame n R) (sig : PublicSignal n R)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n)
    {τ : PrivStrat R} (hτ : IsValidPrivStrat τ) (t : Nat) (h : PrivHist) :
    minProfile (G.U i) ≤ privPeriodPayoff G sig σ i τ t h ∧
    privPeriodPayoff G sig σ i τ t h ≤ maxProfile (G.U i) := by
  induction t generalizing h with
  | zero =>
    exact expect_bounds (isMixed_update (isMixed_pubAt hσ (pubProj h)) i (hτ h).1 (hτ h).2) (G.U i)
  | succ k ih =>
    simp only [privPeriodPayoff]
    have hq := hτ h
    have hpC := expect_alarmProb_bounds sig
      (isMixed_update (isMixed_pubAt hσ (pubProj h)) i zero_le_one (le_refl' 1))
    have hpD := expect_alarmProb_bounds sig
      (isMixed_update (isMixed_pubAt hσ (pubProj h)) i (le_refl' 0) zero_le_one)
    have hCT := ih ((.C, true) :: h)
    have hCF := ih ((.C, false) :: h)
    have hDT := ih ((.D, true) :: h)
    have hDF := ih ((.D, false) :: h)
    have hC_lo : minProfile (G.U i) ≤
        expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb *
          privPeriodPayoff G sig σ i τ k ((.C, true) :: h) +
        (1 - expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb) *
          privPeriodPayoff G sig σ i τ k ((.C, false) :: h) := by
      calc
        minProfile (G.U i)
          = expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb * minProfile (G.U i) +
            (1 - expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb) * minProfile (G.U i) := by
              rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hCT.1 hpC.1)
            (mul_le_mul_of_nonneg_left hCF.1 (sub_nonneg.mpr hpC.2))
    have hD_lo : minProfile (G.U i) ≤
        expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb *
          privPeriodPayoff G sig σ i τ k ((.D, true) :: h) +
        (1 - expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb) *
          privPeriodPayoff G sig σ i τ k ((.D, false) :: h) := by
      calc
        minProfile (G.U i)
          = expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb * minProfile (G.U i) +
            (1 - expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb) * minProfile (G.U i) := by
              rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hDT.1 hpD.1)
            (mul_le_mul_of_nonneg_left hDF.1 (sub_nonneg.mpr hpD.2))
    have hC_hi :
        expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb *
          privPeriodPayoff G sig σ i τ k ((.C, true) :: h) +
        (1 - expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb) *
          privPeriodPayoff G sig σ i τ k ((.C, false) :: h) ≤ maxProfile (G.U i) := by
      calc
        _ ≤ expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb * maxProfile (G.U i) +
            (1 - expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb) * maxProfile (G.U i) :=
          add_le_add (mul_le_mul_of_nonneg_left hCT.2 hpC.1)
            (mul_le_mul_of_nonneg_left hCF.2 (sub_nonneg.mpr hpC.2))
        _ = maxProfile (G.U i) := by
          rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
    have hD_hi :
        expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb *
          privPeriodPayoff G sig σ i τ k ((.D, true) :: h) +
        (1 - expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb) *
          privPeriodPayoff G sig σ i τ k ((.D, false) :: h) ≤ maxProfile (G.U i) := by
      calc
        _ ≤ expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb * maxProfile (G.U i) +
            (1 - expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb) * maxProfile (G.U i) :=
          add_le_add (mul_le_mul_of_nonneg_left hDT.2 hpD.1)
            (mul_le_mul_of_nonneg_left hDF.2 (sub_nonneg.mpr hpD.2))
        _ = maxProfile (G.U i) := by
          rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
    constructor
    · calc
        minProfile (G.U i)
          = τ h * minProfile (G.U i) + (1 - τ h) * minProfile (G.U i) := by
              rw [← right_distrib, add_comm' (τ h), sub_add_cancel, one_mul']
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hC_lo hq.1)
            (mul_le_mul_of_nonneg_left hD_lo (sub_nonneg.mpr hq.2))
    · calc
        _ ≤ τ h * maxProfile (G.U i) + (1 - τ h) * maxProfile (G.U i) :=
          add_le_add (mul_le_mul_of_nonneg_left hC_hi hq.1)
            (mul_le_mul_of_nonneg_left hD_hi (sub_nonneg.mpr hq.2))
        _ = maxProfile (G.U i) := by
          rw [← right_distrib, add_comm' (τ h), sub_add_cancel, one_mul']

/-- Continuation value of an arbitrary private-history strategy `τ` against public profile `σ`. -/
noncomputable def privContVal (G : StageGame n R) (sig : PublicSignal n R) (δ : R)
    (σ : Fin n → PubStrat R) (i : Fin n) (τ : PrivStrat R) (h : PrivHist) : R :=
  discAvg δ (fun t => privPeriodPayoff G sig σ i τ t h)

theorem privContVal_bounds (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n)
    {τ : PrivStrat R} (hτ : IsValidPrivStrat τ) (h : PrivHist) :
    minProfile (G.U i) ≤ privContVal G sig δ σ i τ h ∧
    privContVal G sig δ σ i τ h ≤ maxProfile (G.U i) := by
  have hb := fun t => privPeriodPayoff_bounds G sig hσ i hτ t h
  unfold privContVal
  constructor
  · rw [← discAvg_const hδ0 hδ1 (minProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 (fun _ => ⟨le_refl' _, le_refl' _⟩) hb (fun t => (hb t).1)
  · rw [← discAvg_const hδ0 hδ1 (maxProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 hb (fun _ => ⟨le_refl' _, le_refl' _⟩) (fun t => (hb t).2)

/-- Exact Bellman recursion for `privContVal` under arbitrary private-history strategies. -/
theorem privContVal_bellman (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n)
    {τ : PrivStrat R} (hτ : IsValidPrivStrat τ) (h : PrivHist) :
    let hp := pubProj h
    let q := τ h
    let pAC := expect (update (fun j => σ j hp) i 1) sig.alarmProb
    let pAD := expect (update (fun j => σ j hp) i 0) sig.alarmProb
    privContVal G sig δ σ i τ h =
      (1 - δ) * expectedPayoff G i (update (fun j => σ j hp) i q) +
      δ * (q * (pAC * privContVal G sig δ σ i τ ((.C, true) :: h) +
                (1 - pAC) * privContVal G sig δ σ i τ ((.C, false) :: h)) +
           (1 - q) * (pAD * privContVal G sig δ σ i τ ((.D, true) :: h) +
                      (1 - pAD) * privContVal G sig δ σ i τ ((.D, false) :: h))) := by
  intro hp q pAC pAD
  unfold privContVal
  rw [discAvg_bellman hδ0 hδ1 (fun t => privPeriodPayoff_bounds G sig hσ i hτ t h)]
  congr 1; congr 1
  simp only [privPeriodPayoff]
  have hCT := fun t => privPeriodPayoff_bounds G sig hσ i hτ t ((.C, true) :: h)
  have hCF := fun t => privPeriodPayoff_bounds G sig hσ i hτ t ((.C, false) :: h)
  have hDT := fun t => privPeriodPayoff_bounds G sig hσ i hτ t ((.D, true) :: h)
  have hDF := fun t => privPeriodPayoff_bounds G sig hσ i hτ t ((.D, false) :: h)
  have hq := hτ h
  have hpC := expect_alarmProb_bounds sig (isMixed_update (isMixed_pubAt hσ hp) i zero_le_one (le_refl' 1))
  have hpD := expect_alarmProb_bounds sig (isMixed_update (isMixed_pubAt hσ hp) i (le_refl' 0) zero_le_one)
  have hCTb : ∀ t, pAC * minProfile (G.U i) ≤ pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) ∧
      pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) ≤ pAC * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hCT t).1 hpC.1, mul_le_mul_of_nonneg_left (hCT t).2 hpC.1⟩
  have hCFb : ∀ t, (1 - pAC) * minProfile (G.U i) ≤ (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h) ∧
      (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h) ≤ (1 - pAC) * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hCF t).1 (sub_nonneg.mpr hpC.2),
     mul_le_mul_of_nonneg_left (hCF t).2 (sub_nonneg.mpr hpC.2)⟩
  have hDTb : ∀ t, pAD * minProfile (G.U i) ≤ pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) ∧
      pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) ≤ pAD * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hDT t).1 hpD.1, mul_le_mul_of_nonneg_left (hDT t).2 hpD.1⟩
  have hDFb : ∀ t, (1 - pAD) * minProfile (G.U i) ≤ (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h) ∧
      (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h) ≤ (1 - pAD) * maxProfile (G.U i) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hDF t).1 (sub_nonneg.mpr hpD.2),
     mul_le_mul_of_nonneg_left (hDF t).2 (sub_nonneg.mpr hpD.2)⟩
  have hCb : ∀ t, pAC * minProfile (G.U i) + (1 - pAC) * minProfile (G.U i) ≤
      pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) +
      (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h) ∧
      pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) +
      (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h) ≤
      pAC * maxProfile (G.U i) + (1 - pAC) * maxProfile (G.U i) := fun t =>
    ⟨add_le_add (hCTb t).1 (hCFb t).1, add_le_add (hCTb t).2 (hCFb t).2⟩
  have hDb : ∀ t, pAD * minProfile (G.U i) + (1 - pAD) * minProfile (G.U i) ≤
      pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) +
      (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h) ∧
      pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) +
      (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h) ≤
      pAD * maxProfile (G.U i) + (1 - pAD) * maxProfile (G.U i) := fun t =>
    ⟨add_le_add (hDTb t).1 (hDFb t).1, add_le_add (hDTb t).2 (hDFb t).2⟩
  have hqCb : ∀ t, q * (pAC * minProfile (G.U i) + (1 - pAC) * minProfile (G.U i)) ≤
      q * (pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) +
           (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h)) ∧
      q * (pAC * privPeriodPayoff G sig σ i τ t ((.C, true) :: h) +
           (1 - pAC) * privPeriodPayoff G sig σ i τ t ((.C, false) :: h)) ≤
      q * (pAC * maxProfile (G.U i) + (1 - pAC) * maxProfile (G.U i)) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hCb t).1 hq.1, mul_le_mul_of_nonneg_left (hCb t).2 hq.1⟩
  have hqDb : ∀ t, (1 - q) * (pAD * minProfile (G.U i) + (1 - pAD) * minProfile (G.U i)) ≤
      (1 - q) * (pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) +
                 (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h)) ∧
      (1 - q) * (pAD * privPeriodPayoff G sig σ i τ t ((.D, true) :: h) +
                 (1 - pAD) * privPeriodPayoff G sig σ i τ t ((.D, false) :: h)) ≤
      (1 - q) * (pAD * maxProfile (G.U i) + (1 - pAD) * maxProfile (G.U i)) := fun t =>
    ⟨mul_le_mul_of_nonneg_left (hDb t).1 (sub_nonneg.mpr hq.2),
     mul_le_mul_of_nonneg_left (hDb t).2 (sub_nonneg.mpr hq.2)⟩
  rw [discAvg_add hδ0 hδ1 hqCb hqDb,
      discAvg_smul hδ0 hδ1 q hCb, discAvg_smul hδ0 hδ1 (1 - q) hDb,
      discAvg_add hδ0 hδ1 hCTb hCFb, discAvg_add hδ0 hδ1 hDTb hDFb,
      discAvg_smul hδ0 hδ1 pAC hCT, discAvg_smul hδ0 hδ1 (1 - pAC) hCF,
      discAvg_smul hδ0 hδ1 pAD hDT, discAvg_smul hδ0 hδ1 (1 - pAD) hDF]

/-- Lifting any public strategy `τ` agrees identically with `pubPeriodPayoff` on `pubProj h`. -/
theorem privPeriodPayoff_liftPub (G : StageGame n R) (sig : PublicSignal n R)
    (σ : Fin n → PubStrat R) (i : Fin n) (τ : PubStrat R) :
    ∀ t h, privPeriodPayoff G sig σ i (liftPub τ) t h =
      pubPeriodPayoff G sig (update σ i τ) i t (pubProj h) := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [privPeriodPayoff, pubPeriodPayoff, liftPub]
    have hcur : (fun j => update σ i τ j (pubProj h)) = update (fun j => σ j (pubProj h)) i (τ (pubProj h)) := by
      funext j; unfold update
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hcur]
  | succ k ih =>
    intro h
    simp only [privPeriodPayoff, pubPeriodPayoff, liftPub]
    have hcur : (fun j => update σ i τ j (pubProj h)) = update (fun j => σ j (pubProj h)) i (τ (pubProj h)) := by
      funext j; unfold update
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hcur]
    have hCT : pubProj ((.C, true) :: h) = true :: pubProj h := rfl
    have hCF : pubProj ((.C, false) :: h) = false :: pubProj h := rfl
    have hDT : pubProj ((.D, true) :: h) = true :: pubProj h := rfl
    have hDF : pubProj ((.D, false) :: h) = false :: pubProj h := rfl
    rw [ih ((.C, true) :: h), ih ((.C, false) :: h), ih ((.D, true) :: h), ih ((.D, false) :: h),
        hCT, hCF, hDT, hDF]
    let m := update (fun j => σ j (pubProj h)) i (τ (pubProj h))
    let q := τ (pubProj h)
    let pAC := expect (update (fun j => σ j (pubProj h)) i 1) sig.alarmProb
    let pAD := expect (update (fun j => σ j (pubProj h)) i 0) sig.alarmProb
    have hpA : expect m sig.alarmProb = q * pAC + (1 - q) * pAD := by
      rw [expect_split m sig.alarmProb i]
      have hm_i : m i = q := update_same _ _ _
      have hm1 : update m i 1 = update (fun j => σ j (pubProj h)) i 1 := update_overwrite _ _ _ _
      have hm0 : update m i 0 = update (fun j => σ j (pubProj h)) i 0 := update_overwrite _ _ _ _
      rw [hm_i, hm1, hm0]
    have h1mpA : 1 - (q * pAC + (1 - q) * pAD) = q * (1 - pAC) + (1 - q) * (1 - pAD) := by
      rw [mul_sub q 1 pAC, mul_one, mul_sub (1 - q) 1 pAD, mul_one]
      have hq1 : q + (1 - q) = 1 := by rw [add_comm', sub_add_cancel]
      symm
      calc
        (q - q * pAC) + ((1 - q) - (1 - q) * pAD)
          = (q + (1 - q)) + (-(q * pAC) + -((1 - q) * pAD)) := by
              rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_add_add_comm _ _ _ _
        _ = 1 + -(q * pAC + (1 - q) * pAD) := by rw [hq1, neg_add_rev]
        _ = 1 - (q * pAC + (1 - q) * pAD) := rfl
    let vT := pubPeriodPayoff G sig (update σ i τ) i k (true :: pubProj h)
    let vF := pubPeriodPayoff G sig (update σ i τ) i k (false :: pubProj h)
    change q * (pAC * vT + (1 - pAC) * vF) + (1 - q) * (pAD * vT + (1 - pAD) * vF) =
      expect m sig.alarmProb * vT + (1 - expect m sig.alarmProb) * vF
    rw [hpA, h1mpA, left_distrib' q, left_distrib' (1 - q), right_distrib, right_distrib,
        ← mul_assoc' q pAC vT, ← mul_assoc' q (1 - pAC) vF,
        ← mul_assoc' (1 - q) pAD vT, ← mul_assoc' (1 - q) (1 - pAD) vF]
    exact add_add_add_comm _ _ _ _

theorem privContVal_liftPub (G : StageGame n R) (sig : PublicSignal n R)
    (δ : R) (σ : Fin n → PubStrat R) (i : Fin n) (τ : PubStrat R) (h : PrivHist) :
    privContVal G sig δ σ i (liftPub τ) h =
      pubContVal G sig δ (update σ i τ) i (pubProj h) := by
  unfold privContVal pubContVal
  exact discAvg_congr (fun t => privPeriodPayoff_liftPub G sig σ i τ t h)

/-- One-shot deviation of player `i` at history `h` to cooperation probability `q`. -/
def pubOneShot (σ : Fin n → PubStrat R) (i : Fin n) (h0 : PubHist) (q : R) : PubStrat R :=
  fun h => if h = h0 then q else σ i h

theorem isValidPubStrat_oneShot {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ)
    (i : Fin n) (h0 : PubHist) {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsValidPubStrat (pubOneShot σ i h0 q) := by
  intro h; unfold pubOneShot
  by_cases hh : h = h0
  · simp [hh]; exact ⟨hq0, hq1⟩
  · simp [hh]; exact hσ i h

/-- **Textbook Perfect Public Equilibrium (PPE):** `σ` is a valid public strategy profile
    such that after *every* private history `h : PrivHist` (own past actions + public alarms),
    no player `i` has a profitable deviation among *all* valid mixed behavioral strategies
    `τ : PrivStrat R` (which may condition on both own past actions and public alarms). -/
def IsPPE (G : StageGame n R) (sig : PublicSignal n R) (δ : R)
    (σ : Fin n → PubStrat R) : Prop :=
  IsValidPubProfile σ ∧
  ∀ i (τ : PrivStrat R), IsValidPrivStrat τ → ∀ h : PrivHist,
    privContVal G sig δ σ i τ h ≤ pubContVal G sig δ σ i (pubProj h)

/-- Every textbook PPE in particular resists all public-strategy deviations after any public history. -/
theorem isPPE_pubDev {G : StageGame n R} {sig : PublicSignal n R} {δ : R}
    {σ : Fin n → PubStrat R} (hppe : IsPPE G sig δ σ)
    (i : Fin n) (τ : PubStrat R) (hτ : IsValidPubStrat τ) (hp : PubHist) :
    pubContVal G sig δ (update σ i τ) i hp ≤ pubContVal G sig δ σ i hp := by
  let h : PrivHist := hp.map (fun b => (Action.D, b))
  have hproj : pubProj h = hp := by
    unfold pubProj h
    induction hp with
    | nil => rfl
    | cons b bs ih => simp [ih]
  have hdev := hppe.2 i (liftPub τ) (isValidPrivStrat_liftPub hτ) h
  rw [privContVal_liftPub, hproj] at hdev
  exact hdev

/-- One-shot deviation value at `h` when player `i` plays `q` today and follows `σ` thereafter. -/
noncomputable def pubOneShotVal (G : StageGame n R) (sig : PublicSignal n R) (δ : R)
    (σ : Fin n → PubStrat R) (i : Fin n) (h : PubHist) (q : R) : R :=
  let m := update (fun j => σ j h) i q
  (1 - δ) * expectedPayoff G i m +
  δ * (expect m sig.alarmProb * pubContVal G sig δ σ i (true :: h) +
       (1 - expect m sig.alarmProb) * pubContVal G sig δ σ i (false :: h))

/-- A one-shot deviation at `h0` strictly matches `pubOneShotVal` because `h0` never recurs
    in its strict extensions (`true :: h0`, `false :: h0`, ...). -/
theorem pubPeriodPayoff_strictExt (G : StageGame n R) (sig : PublicSignal n R)
    (σ : Fin n → PubStrat R) (i : Fin n) (h0 : PubHist) (q : R) :
    ∀ t h, h0.length < h.length →
      pubPeriodPayoff G sig (update σ i (pubOneShot σ i h0 q)) i t h =
      pubPeriodPayoff G sig σ i t h := by
  intro t
  induction t with
  | zero =>
    intro h hlen
    simp only [pubPeriodPayoff]
    have hneq : h ≠ h0 := fun heq => Nat.lt_irrefl _ (heq ▸ hlen)
    have hfn : (fun j => update σ i (pubOneShot σ i h0 q) j h) = (fun j => σ j h) := by
      funext j; unfold update pubOneShot
      by_cases hj : j = i
      · subst hj; simp [hneq]
      · simp [hj]
    rw [hfn]
  | succ k ih =>
    intro h hlen
    simp only [pubPeriodPayoff]
    have hneq : h ≠ h0 := fun heq => Nat.lt_irrefl _ (heq ▸ hlen)
    have hfn : (fun j => update σ i (pubOneShot σ i h0 q) j h) = (fun j => σ j h) := by
      funext j; unfold update pubOneShot
      by_cases hj : j = i
      · subst hj; simp [hneq]
      · simp [hj]
    rw [hfn, ih (true :: h) (by simp; omega), ih (false :: h) (by simp; omega)]

theorem pubContVal_oneShot (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ) (i : Fin n) (h : PubHist)
    {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pubContVal G sig δ (update σ i (pubOneShot σ i h q)) i h =
      pubOneShotVal G sig δ σ i h q := by
  have hσ' : IsValidPubProfile (update σ i (pubOneShot σ i h q)) := by
    intro j; unfold update
    by_cases hj : j = i
    · subst hj; simp; exact isValidPubStrat_oneShot hσ j h hq0 hq1
    · simp [hj]; exact hσ j
  rw [pubContVal_bellman G sig hδ0 hδ1 hσ' i h]
  have hcur : (fun j => update σ i (pubOneShot σ i h q) j h) = update (fun j => σ j h) i q := by
    funext j; unfold update pubOneShot
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hT : pubContVal G sig δ (update σ i (pubOneShot σ i h q)) i (true :: h) =
      pubContVal G sig δ σ i (true :: h) := by
    unfold pubContVal
    exact discAvg_congr (fun t => pubPeriodPayoff_strictExt G sig σ i h q t (true :: h) (by simp))
  have hF : pubContVal G sig δ (update σ i (pubOneShot σ i h q)) i (false :: h) =
      pubContVal G sig δ σ i (false :: h) := by
    unfold pubContVal
    exact discAvg_congr (fun t => pubPeriodPayoff_strictExt G sig σ i h q t (false :: h) (by simp))
  rw [hcur, hT, hF]
  rfl

/-- **Full One-Shot Deviation Principle for PPE** (against ALL private-history deviations,
    proved from continuity at infinity): if no player has a profitable public one-shot
    deviation at any public history `hp`, then `σ` is a full textbook PPE (resistant to
    every arbitrary private-history mixed strategy `τ : PrivStrat R`). -/
theorem pub_osdp (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PubStrat R} (hσ : IsValidPubProfile σ)
    (hosd : ∀ i hp q, 0 ≤ q → q ≤ 1 →
      pubOneShotVal G sig δ σ i hp q ≤ pubContVal G sig δ σ i hp) :
    IsPPE G sig δ σ := by
  refine ⟨hσ, fun i τ hτ h => ?_⟩
  let B := maxProfile (G.U i) - minProfile (G.U i)
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr
    (le_trans' (minProfile_le (G.U i) (allD n)) (le_maxProfile (G.U i) (allD n)))
  -- Key induction over ALL private histories h': after horizon T, gain ≤ δ^T * B
  have hbound : ∀ T (h' : PrivHist),
      privContVal G sig δ σ i τ h' ≤ pubContVal G sig δ σ i (pubProj h') + pow δ T * B := by
    intro T
    induction T with
    | zero =>
      intro h'
      rw [pow_zero, one_mul']
      have h1 := (privContVal_bounds G sig hδ0 hδ1 hσ i hτ h').2
      have h2 := (pubContVal_bounds G sig hδ0 hδ1 hσ i (pubProj h')).1
      have h3 := add_le_add_right h2 B
      rw [add_comm' (minProfile (G.U i)) B, sub_add_cancel] at h3
      exact le_trans' h1 h3
    | succ k ih =>
      intro h'
      rw [privContVal_bellman G sig hδ0 hδ1 hσ i hτ h']
      let hp := pubProj h'
      let q := τ h'
      let m := update (fun j => σ j hp) i q
      let pAC := expect (update (fun j => σ j hp) i 1) sig.alarmProb
      let pAD := expect (update (fun j => σ j hp) i 0) sig.alarmProb
      have hq := hτ h'
      have hpC := expect_alarmProb_bounds sig (isMixed_update (isMixed_pubAt hσ hp) i zero_le_one (le_refl' 1))
      have hpD := expect_alarmProb_bounds sig (isMixed_update (isMixed_pubAt hσ hp) i (le_refl' 0) zero_le_one)
      let vT := pubContVal G sig δ σ i (true :: hp)
      let vF := pubContVal G sig δ σ i (false :: hp)
      have hC_step :
          pAC * privContVal G sig δ σ i τ ((.C, true) :: h') +
          (1 - pAC) * privContVal G sig δ σ i τ ((.C, false) :: h') ≤
          (pAC * vT + (1 - pAC) * vF) + pow δ k * B := by
        calc
          _ ≤ pAC * (vT + pow δ k * B) + (1 - pAC) * (vF + pow δ k * B) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (ih ((.C, true) :: h')) hpC.1)
              (mul_le_mul_of_nonneg_left (ih ((.C, false) :: h')) (sub_nonneg.mpr hpC.2))
          _ = (pAC * vT + (1 - pAC) * vF) + (pAC * (pow δ k * B) + (1 - pAC) * (pow δ k * B)) := by
            rw [left_distrib', left_distrib']; exact add_add_add_comm _ _ _ _
          _ = _ := by congr 1; rw [← right_distrib, add_comm' pAC, sub_add_cancel, one_mul']
      have hD_step :
          pAD * privContVal G sig δ σ i τ ((.D, true) :: h') +
          (1 - pAD) * privContVal G sig δ σ i τ ((.D, false) :: h') ≤
          (pAD * vT + (1 - pAD) * vF) + pow δ k * B := by
        calc
          _ ≤ pAD * (vT + pow δ k * B) + (1 - pAD) * (vF + pow δ k * B) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (ih ((.D, true) :: h')) hpD.1)
              (mul_le_mul_of_nonneg_left (ih ((.D, false) :: h')) (sub_nonneg.mpr hpD.2))
          _ = (pAD * vT + (1 - pAD) * vF) + (pAD * (pow δ k * B) + (1 - pAD) * (pow δ k * B)) := by
            rw [left_distrib', left_distrib']; exact add_add_add_comm _ _ _ _
          _ = _ := by congr 1; rw [← right_distrib, add_comm' pAD, sub_add_cancel, one_mul']
      -- Recombine q*(pAC*vT + (1-pAC)*vF) + (1-q)*(pAD*vT + (1-pAD)*vF) = pA*vT + (1-pA)*vF
      have hpA : expect m sig.alarmProb = q * pAC + (1 - q) * pAD := by
        rw [expect_split m sig.alarmProb i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = update (fun j => σ j hp) i 1 := update_overwrite _ _ _ _
        have hm0 : update m i 0 = update (fun j => σ j hp) i 0 := update_overwrite _ _ _ _
        rw [hm_i, hm1, hm0]
      have h1mpA : 1 - (q * pAC + (1 - q) * pAD) = q * (1 - pAC) + (1 - q) * (1 - pAD) := by
        rw [mul_sub q 1 pAC, mul_one, mul_sub (1 - q) 1 pAD, mul_one]
        have hq1 : q + (1 - q) = 1 := by rw [add_comm', sub_add_cancel]
        symm
        calc
          (q - q * pAC) + ((1 - q) - (1 - q) * pAD)
            = (q + (1 - q)) + (-(q * pAC) + -((1 - q) * pAD)) := by
                rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_add_add_comm _ _ _ _
          _ = 1 + -(q * pAC + (1 - q) * pAD) := by rw [hq1, neg_add_rev]
          _ = 1 - (q * pAC + (1 - q) * pAD) := rfl
      have hrecomb :
          q * (pAC * vT + (1 - pAC) * vF) + (1 - q) * (pAD * vT + (1 - pAD) * vF) =
          expect m sig.alarmProb * vT + (1 - expect m sig.alarmProb) * vF := by
        rw [hpA, h1mpA, left_distrib' q, left_distrib' (1 - q), right_distrib, right_distrib,
            ← mul_assoc' q pAC vT, ← mul_assoc' q (1 - pAC) vF,
            ← mul_assoc' (1 - q) pAD vT, ← mul_assoc' (1 - q) (1 - pAD) vF]
        exact add_add_add_comm _ _ _ _
      have hcont :
          q * (pAC * privContVal G sig δ σ i τ ((.C, true) :: h') +
               (1 - pAC) * privContVal G sig δ σ i τ ((.C, false) :: h')) +
          (1 - q) * (pAD * privContVal G sig δ σ i τ ((.D, true) :: h') +
                     (1 - pAD) * privContVal G sig δ σ i τ ((.D, false) :: h')) ≤
          (expect m sig.alarmProb * vT + (1 - expect m sig.alarmProb) * vF) + pow δ k * B := by
        calc
          _ ≤ q * ((pAC * vT + (1 - pAC) * vF) + pow δ k * B) +
              (1 - q) * ((pAD * vT + (1 - pAD) * vF) + pow δ k * B) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hC_step hq.1)
              (mul_le_mul_of_nonneg_left hD_step (sub_nonneg.mpr hq.2))
          _ = (q * (pAC * vT + (1 - pAC) * vF) + (1 - q) * (pAD * vT + (1 - pAD) * vF)) +
              (q * (pow δ k * B) + (1 - q) * (pow δ k * B)) := by
            rw [left_distrib' q (pAC * vT + (1 - pAC) * vF) (pow δ k * B),
                left_distrib' (1 - q) (pAD * vT + (1 - pAD) * vF) (pow δ k * B)]
            exact add_add_add_comm _ _ _ _
          _ = (expect m sig.alarmProb * vT + (1 - expect m sig.alarmProb) * vF) + pow δ k * B := by
            rw [hrecomb, ← right_distrib, add_comm' q, sub_add_cancel, one_mul']
      have hmul := mul_le_mul_of_nonneg_left hcont hδ0
      rw [left_distrib' δ (expect m sig.alarmProb * vT + (1 - expect m sig.alarmProb) * vF) (pow δ k * B),
          ← mul_assoc' δ (pow δ k) B, mul_comm' δ (pow δ k), ← pow_succ] at hmul
      have hadd := add_le_add_left' hmul ((1 - δ) * expectedPayoff G i m)
      rw [← add_assoc'] at hadd
      have hosd' := hosd i hp q hq.1 hq.2
      exact le_trans' hadd (add_le_add_right hosd' (pow δ (k + 1) * B))
  -- Take T → ∞ via pow_tendsto_zero
  apply Classical.byContradiction; intro hnot
  have hlt : pubContVal G sig δ σ i (pubProj h) < privContVal G sig δ σ i τ h := lt_of_not_le hnot
  have hdiff : 0 < privContVal G sig δ σ i τ h - pubContVal G sig δ σ i (pubProj h) :=
    sub_pos.mpr hlt
  have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos hB_nonneg zero_lt_one
  obtain ⟨N, hN⟩ := pow_tendsto_zero hδ0 hδ1 (div_pos hdiff hB1)
  have hpow := hN N (Nat.le_refl N)
  have hle1 : pow δ N * B ≤ pow δ N * (B + 1) :=
    mul_le_mul_of_nonneg_left (by
      have := add_le_add_left' zero_le_one B; rw [add_zero] at this; exact this) (pow_nonneg hδ0 N)
  have hlt2 : pow δ N * (B + 1) < privContVal G sig δ σ i τ h - pubContVal G sig δ σ i (pubProj h) := by
    have := mul_lt_mul_of_pos_right hpow hB1
    rw [mul_div_cancel (ne_of_gt hB1)] at this; exact this
  have hcontra := sub_le_sub (hbound N h) (le_refl' (pubContVal G sig δ σ i (pubProj h)))
  rw [add_comm' (pubContVal G sig δ σ i (pubProj h)), add_sub_cancel] at hcontra
  exact lt_irrefl _ (lt_of_le_of_lt hcontra (lt_of_le_of_lt hle1 hlt2))

/-- The trigger arrangement: cooperate as long as no alarm has occurred, defect forever after. -/
def hasAlarm : PubHist → Bool
  | [] => false
  | true :: _ => true
  | false :: h => hasAlarm h

private theorem update_allC_C {k : Nat} (i : Fin k) : update (allC k) i .C = allC k :=
  update_self (allC k) i

private theorem payoff_dev_C (G : StageGame n R) (i : Fin n) :
    G.U i (update (allC n) i .D) = rewardPayoff G i + gainAtC G i := by
  unfold rewardPayoff gainAtC gain
  rw [update_allC_C, add_comm', sub_add_cancel]

def triggerStrat : Fin n → PubStrat R :=
  fun _ h => if hasAlarm h then 0 else 1

theorem isValidPubProfile_trigger : IsValidPubProfile (n := n) (R := R) triggerStrat := by
  intro i h; unfold triggerStrat
  cases hasAlarm h
  · exact ⟨zero_le_one, le_refl' 1⟩
  · exact ⟨le_refl' 0, zero_le_one⟩

theorem trigger_at_alarm (h : PubHist) (ha : hasAlarm h = true) :
    (fun j : Fin n => triggerStrat (R := R) j h) = pureMixed (allD n) := by
  funext j; unfold triggerStrat pureMixed allD; simp [ha]

theorem trigger_at_noAlarm (h : PubHist) (ha : hasAlarm h = false) :
    (fun j : Fin n => triggerStrat (R := R) j h) = pureMixed (allC n) := by
  funext j; unfold triggerStrat pureMixed allC; simp [ha]

theorem trigger_payoff_alarm (G : StageGame n R) (sig : PublicSignal n R) (i : Fin n) :
    ∀ t h, hasAlarm h = true → pubPeriodPayoff G sig triggerStrat i t h = punishPayoff G i := by
  intro t
  induction t with
  | zero =>
    intro h ha
    simp only [pubPeriodPayoff, trigger_at_alarm h ha, expectedPayoff, expect_pureMixed]
    rfl
  | succ k ih =>
    intro h ha
    simp only [pubPeriodPayoff]
    rw [ih (true :: h) rfl, ih (false :: h) ha, ← right_distrib,
        add_comm' (expect _ _), sub_add_cancel, one_mul']

theorem trigger_payoff_noAlarm (G : StageGame n R) (sig : PublicSignal n R) (i : Fin n) :
    ∀ t h, hasAlarm h = false → pubPeriodPayoff G sig triggerStrat i t h = rewardPayoff G i := by
  intro t
  induction t with
  | zero =>
    intro h ha
    simp only [pubPeriodPayoff, trigger_at_noAlarm h ha, expectedPayoff, expect_pureMixed]
    rfl
  | succ k ih =>
    intro h ha
    simp only [pubPeriodPayoff, trigger_at_noAlarm h ha, expect_pureMixed, sig.no_false_alarm,
        zero_mul, zero_add', sub_zero, one_mul']
    exact ih (false :: h) ha

theorem trigger_contVal_alarm (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin n) (h : PubHist) (ha : hasAlarm h = true) :
    pubContVal G sig δ triggerStrat i h = punishPayoff G i := by
  unfold pubContVal
  rw [discAvg_congr (fun t => trigger_payoff_alarm G sig i t h ha), discAvg_const hδ0 hδ1]

theorem trigger_contVal_noAlarm (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin n) (h : PubHist) (ha : hasAlarm h = false) :
    pubContVal G sig δ triggerStrat i h = rewardPayoff G i := by
  unfold pubContVal
  rw [discAvg_congr (fun t => trigger_payoff_noAlarm G sig i t h ha), discAvg_const hδ0 hδ1]

/-- Key algebraic identity for the one-shot deviation from universal cooperation. -/
theorem trigger_ineq_iff (δ ψ R_pay G_pay P_pay : R) :
    (1 - δ) * (R_pay + G_pay) + δ * ((1 - ψ) * R_pay + ψ * P_pay) ≤ R_pay ↔
      (1 - δ) * G_pay ≤ δ * ψ * (R_pay - P_pay) := by
  have hLHS : ((1 - δ) * (R_pay + G_pay) + δ * ((1 - ψ) * R_pay + ψ * P_pay)) - R_pay =
      (1 - δ) * G_pay - δ * ψ * (R_pay - P_pay) := by
    rw [left_distrib' (1 - δ) R_pay G_pay, left_distrib' δ, sub_mul 1 δ R_pay, one_mul',
        sub_mul 1 ψ R_pay, one_mul', mul_sub δ R_pay (ψ * R_pay), mul_sub (δ * ψ) R_pay P_pay]
    rw [← mul_assoc' δ ψ R_pay, ← mul_assoc' δ ψ P_pay]
    repeat rw [sub_eq_add_neg]
    rw [neg_add_rev, neg_neg]
    calc
      (((R_pay + -(δ * R_pay)) + (1 + -δ) * G_pay) +
        ((δ * R_pay + -(δ * ψ * R_pay)) + δ * ψ * P_pay)) + -R_pay
        = (((R_pay + -(δ * R_pay)) + (δ * R_pay + -(δ * ψ * R_pay))) +
           ((1 + -δ) * G_pay + δ * ψ * P_pay)) + -R_pay := by
          congr 1
          exact add_add_add_comm (R_pay + -(δ * R_pay)) ((1 + -δ) * G_pay)
            (δ * R_pay + -(δ * ψ * R_pay)) (δ * ψ * P_pay)
      _ = ((R_pay + -(δ * ψ * R_pay)) + ((1 + -δ) * G_pay + δ * ψ * P_pay)) + -R_pay := by
          congr 2
          calc
            (R_pay + -(δ * R_pay)) + (δ * R_pay + -(δ * ψ * R_pay))
              = R_pay + ((-(δ * R_pay) + δ * R_pay) + -(δ * ψ * R_pay)) := by
                rw [add_assoc', ← add_assoc' (-(δ * R_pay))]
            _ = R_pay + -(δ * ψ * R_pay) := by rw [neg_add, zero_add']
      _ = (R_pay + -R_pay) + (-(δ * ψ * R_pay) + ((1 + -δ) * G_pay + δ * ψ * P_pay)) := by
          rw [add_assoc' R_pay (-(δ * ψ * R_pay)), add_assoc' R_pay _ (-R_pay),
              add_comm' _ (-R_pay), ← add_assoc' R_pay (-R_pay)]
      _ = (1 + -δ) * G_pay + (-(δ * ψ * R_pay) + δ * ψ * P_pay) := by
          rw [add_neg, zero_add', ← add_assoc', add_comm' (-(δ * ψ * R_pay)) ((1 + -δ) * G_pay),
              add_assoc']
  rw [← sub_nonpos, hLHS, sub_nonpos]

/-- Equivalent temptation-ratio form `τ_i ≤ ψ_i * δ / (1 - δ)`. -/
theorem trigger_ineq_tau_iff {δ ψ G_pay v : R} (hδ1 : δ < 1) (hv : 0 < v) :
    (1 - δ) * G_pay ≤ δ * ψ * v ↔ G_pay / v ≤ ψ * (δ / (1 - δ)) := by
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [div_le_iff hv]
  have hmul : ψ * (δ / (1 - δ)) * v = (δ * ψ * v) / (1 - δ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc' ψ δ, mul_comm' ψ δ,
        mul_assoc' (δ * ψ), mul_comm' (OrderedField.inv (1 - δ)) v, ← mul_assoc']
  rw [hmul, le_div_iff h1mδ, mul_comm' G_pay (1 - δ)]

/-- **Proposition 8(i) (`prop:trigger`):** In the binary public-signal repeated game,
    the trigger arrangement is a perfect public equilibrium iff
    `(1 - δ) * G_i ≤ δ * ψ_i * v_i` for every player `i`. -/
theorem prop_trigger_i (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hDne : IsMixedNE G (pureMixed (allD n))) :
    IsPPE G sig δ triggerStrat ↔
      ∀ i, (1 - δ) * gainAtC G i ≤ δ * sig.ψ i * surplus G i := by
  constructor
  · intro hppe i
    have hdev := isPPE_pubDev hppe i (pubOneShot triggerStrat i [] 0)
      (isValidPubStrat_oneShot isValidPubProfile_trigger i [] (le_refl' 0) zero_le_one) []
    rw [pubContVal_oneShot G sig hδ0 hδ1 isValidPubProfile_trigger i [] (le_refl' 0) zero_le_one,
        trigger_contVal_noAlarm G sig hδ0 hδ1 i [] rfl] at hdev
    unfold pubOneShotVal at hdev
    dsimp only at hdev
    rw [trigger_at_noAlarm [] rfl, ← pureMixed_update_D] at hdev
    rw [trigger_contVal_alarm G sig hδ0 hδ1 i [true] rfl,
        trigger_contVal_noAlarm G sig hδ0 hδ1 i [false] rfl] at hdev
    simp only [expectedPayoff, expect_pureMixed, sig.single_dev] at hdev
    rw [payoff_dev_C G i, add_comm' (sig.ψ i * punishPayoff G i)] at hdev
    exact (trigger_ineq_iff δ (sig.ψ i) (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mp hdev
  · intro hineq
    apply pub_osdp G sig hδ0 hδ1 isValidPubProfile_trigger
    intro i h q hq0 hq1
    unfold pubOneShotVal
    dsimp only
    cases ha : hasAlarm h
    · -- No alarm yet: cooperation phase
      rw [trigger_at_noAlarm h ha,
          trigger_contVal_alarm G sig hδ0 hδ1 i (true :: h) rfl,
          trigger_contVal_noAlarm G sig hδ0 hδ1 i (false :: h) ha,
          trigger_contVal_noAlarm G sig hδ0 hδ1 i h ha]
      let m := update (pureMixed (R := R) (allC n)) i q
      have hexpU : expectedPayoff G i m =
          q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i) := by
        unfold expectedPayoff
        rw [expect_split m (G.U i) i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC n) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed, payoff_dev_C G i]; rfl
      have hexpA : expect m sig.alarmProb = (1 - q) * sig.ψ i := by
        rw [expect_split m sig.alarmProb i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC n) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed, sig.no_false_alarm,
            sig.single_dev, mul_zero, zero_add']
      change (1 - δ) * expectedPayoff G i m +
        δ * (expect m sig.alarmProb * punishPayoff G i +
             (1 - expect m sig.alarmProb) * rewardPayoff G i) ≤ rewardPayoff G i
      rw [hexpU, hexpA]
      let V_dev := (1 - δ) * (rewardPayoff G i + gainAtC G i) +
        δ * ((1 - sig.ψ i) * rewardPayoff G i + sig.ψ i * punishPayoff G i)
      have hVdev_le : V_dev ≤ rewardPayoff G i :=
        (trigger_ineq_iff δ (sig.ψ i) (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mpr (hineq i)
      have hlin : (1 - δ) * (q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i)) +
          δ * (((1 - q) * sig.ψ i) * punishPayoff G i +
               (1 - (1 - q) * sig.ψ i) * rewardPayoff G i) =
          q * rewardPayoff G i + (1 - q) * V_dev := by
        have h1m : 1 - (1 - q) * sig.ψ i = q + (1 - q) * (1 - sig.ψ i) := by
          rw [mul_sub (1 - q) 1 (sig.ψ i), mul_one, sub_eq_add_neg (1 - q),
              ← add_assoc' q (1 - q), add_comm' q (1 - q), sub_add_cancel, ← sub_eq_add_neg]
        rw [h1m, right_distrib q, left_distrib' (1 - δ), left_distrib' δ, left_distrib' δ]
        have hqR : (1 - δ) * (q * rewardPayoff G i) + δ * (q * rewardPayoff G i) = q * rewardPayoff G i := by
          rw [← right_distrib, sub_add_cancel, one_mul']
        have h1q : (1 - δ) * ((1 - q) * (rewardPayoff G i + gainAtC G i)) =
            (1 - q) * ((1 - δ) * (rewardPayoff G i + gainAtC G i)) := by
          rw [← mul_assoc', mul_comm' (1 - δ) (1 - q), mul_assoc']
        have h1q2 : δ * (((1 - q) * sig.ψ i) * punishPayoff G i) +
            δ * (((1 - q) * (1 - sig.ψ i)) * rewardPayoff G i) =
            (1 - q) * (δ * ((1 - sig.ψ i) * rewardPayoff G i + sig.ψ i * punishPayoff G i)) := by
          rw [left_distrib' δ, left_distrib' (1 - q), add_comm' ((1 - q) * (δ * ((1 - sig.ψ i) * rewardPayoff G i)))]
          congr 1
          · rw [mul_assoc' (1 - q) (sig.ψ i), ← mul_assoc' δ (1 - q), mul_comm' δ (1 - q),
                mul_assoc' (1 - q) δ]
          · rw [mul_assoc' (1 - q) (1 - sig.ψ i), ← mul_assoc' δ (1 - q), mul_comm' δ (1 - q),
                mul_assoc' (1 - q) δ]
        calc
          ((1 - δ) * (q * rewardPayoff G i) + (1 - δ) * ((1 - q) * (rewardPayoff G i + gainAtC G i))) +
            (δ * (((1 - q) * sig.ψ i) * punishPayoff G i) +
             (δ * (q * rewardPayoff G i) + δ * (((1 - q) * (1 - sig.ψ i)) * rewardPayoff G i)))
            = ((1 - δ) * (q * rewardPayoff G i) + (1 - δ) * ((1 - q) * (rewardPayoff G i + gainAtC G i))) +
              (δ * (q * rewardPayoff G i) +
               (δ * (((1 - q) * sig.ψ i) * punishPayoff G i) +
                δ * (((1 - q) * (1 - sig.ψ i)) * rewardPayoff G i))) := by
              congr 1
              rw [← add_assoc', add_comm' (δ * (((1 - q) * sig.ψ i) * punishPayoff G i)) (δ * (q * rewardPayoff G i)),
                  add_assoc']
          _ = ((1 - δ) * (q * rewardPayoff G i) + δ * (q * rewardPayoff G i)) +
              ((1 - δ) * ((1 - q) * (rewardPayoff G i + gainAtC G i)) +
               (δ * (((1 - q) * sig.ψ i) * punishPayoff G i) +
                δ * (((1 - q) * (1 - sig.ψ i)) * rewardPayoff G i))) :=
              add_add_add_comm _ _ _ _
          _ = q * rewardPayoff G i + (1 - q) * V_dev := by rw [hqR, h1q, h1q2, ← left_distrib']
      rw [hlin]
      calc
        q * rewardPayoff G i + (1 - q) * V_dev
          ≤ q * rewardPayoff G i + (1 - q) * rewardPayoff G i :=
            add_le_add_left' (mul_le_mul_of_nonneg_left hVdev_le (sub_nonneg.mpr hq1)) _
        _ = rewardPayoff G i := by rw [← right_distrib, add_comm' q, sub_add_cancel, one_mul']
    · -- Alarm already occurred: punishment phase (repeats stage NE `s^D` forever)
      rw [trigger_at_alarm h ha,
          trigger_contVal_alarm G sig hδ0 hδ1 i (true :: h) rfl,
          trigger_contVal_alarm G sig hδ0 hδ1 i (false :: h) ha,
          trigger_contVal_alarm G sig hδ0 hδ1 i h ha]
      rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
      have hstage : expectedPayoff G i (update (pureMixed (allD n)) i q) ≤ punishPayoff G i := by
        have := hDne.2 i q hq0 hq1
        unfold expectedPayoff at this
        rw [expect_pureMixed] at this
        exact this
      calc
        (1 - δ) * expectedPayoff G i (update (pureMixed (allD n)) i q) + δ * punishPayoff G i
          ≤ (1 - δ) * punishPayoff G i + δ * punishPayoff G i :=
            add_le_add_right (mul_le_mul_of_nonneg_left hstage (le_of_lt (sub_pos.mpr hδ1))) _
        _ = punishPayoff G i := by rw [← right_distrib, sub_add_cancel, one_mul']

/-- Under `U_i(D, s_{-i}) ≥ P_i`, playing `D` forever secures at least `P_i` after any history. -/
theorem pub_minmax_ge_P (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hmin : ∀ i s, punishPayoff G i ≤ G.U i (update s i .D))
    {σ : Fin n → PubStrat R} (hppe : IsPPE G sig δ σ) (i : Fin n) (h : PubHist) :
    punishPayoff G i ≤ pubContVal G sig δ σ i h := by
  let alwaysD : PubStrat R := fun _ => 0
  have hvalidD : IsValidPubStrat alwaysD := fun _ => ⟨le_refl' 0, zero_le_one⟩
  have hσD : IsValidPubProfile (update σ i alwaysD) := by
    intro j; unfold update
    by_cases hj : j = i
    · subst hj; simp; exact hvalidD
    · simp [hj]; exact hppe.1 j
  have hper : ∀ t h', punishPayoff G i ≤ pubPeriodPayoff G sig (update σ i alwaysD) i t h' := by
    intro t
    induction t with
    | zero =>
      intro h'
      simp only [pubPeriodPayoff, expectedPayoff]
      have hfn : (fun j => update σ i alwaysD j h') = update (fun j => σ j h') i 0 := by
        funext j; unfold update alwaysD
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hfn, expect_update_zero, ← expect_const (fun j => σ j h') (punishPayoff G i)]
      exact expect_le (isMixed_pubAt hppe.1 h') (hmin i)
    | succ k ih =>
      intro h'
      simp only [pubPeriodPayoff]
      have hp := expect_alarmProb_bounds sig (isMixed_pubAt hσD h')
      calc
        punishPayoff G i
          = expect (fun j => update σ i alwaysD j h') sig.alarmProb * punishPayoff G i +
            (1 - expect (fun j => update σ i alwaysD j h') sig.alarmProb) * punishPayoff G i := by
              rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
        _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left (ih (true :: h')) hp.1)
            (mul_le_mul_of_nonneg_left (ih (false :: h')) (sub_nonneg.mpr hp.2))
  have hvalD : punishPayoff G i ≤ pubContVal G sig δ (update σ i alwaysD) i h := by
    unfold pubContVal
    rw [← discAvg_const hδ0 hδ1 (punishPayoff G i)]
    exact discAvg_mono hδ0 hδ1 (fun _ => ⟨le_refl' _, le_refl' _⟩)
      (fun t => pubPeriodPayoff_bounds G sig hσD i t h) (fun t => hper t h)
  exact le_trans' hvalD (isPPE_pubDev hppe i alwaysD hvalidD h)

/-- **Proposition 8(i), temptation-ratio form (`iff`):** Under `v_i > 0` for all `i`,
    the trigger arrangement is a full PPE iff `τ_i ≤ ψ_i * δ / (1 - δ)` for every player `i`. -/
theorem prop_trigger_i_tau (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hDne : IsMixedNE G (pureMixed (allD n)))
    (hC4 : CondC4 G) :
    IsPPE G sig δ triggerStrat ↔
      ∀ i, gainAtC G i / surplus G i ≤ sig.ψ i * (δ / (1 - δ)) := by
  rw [prop_trigger_i G sig hδ0 hδ1 hDne]
  constructor
  · intro h i
    exact (trigger_ineq_tau_iff hδ1 (sub_pos.mpr (hC4 i))).mp (h i)
  · intro h i
    exact (trigger_ineq_tau_iff hδ1 (sub_pos.mpr (hC4 i))).mpr (h i)

/-- **Section 3.6 (Larger surplus makes cooperation easier to sustain):**
    If `(1 - δ) * G ≤ δ * ψ * v1` and `v1 ≤ v2` with `0 ≤ δ` and `0 < ψ`,
    then `(1 - δ) * G ≤ δ * ψ * v2`. -/
theorem larger_surplus_easier {δ ψ G_pay v1 v2 : R}
    (hδ0 : 0 ≤ δ) (hψ : 0 < ψ) (hv : v1 ≤ v2)
    (h1 : (1 - δ) * G_pay ≤ δ * ψ * v1) :
    (1 - δ) * G_pay ≤ δ * ψ * v2 :=
  le_trans' h1 (mul_le_mul_of_nonneg_left hv (mul_nonneg' hδ0 (le_of_lt hψ)))

/-- **Section 3.7 (`τ < 1` is not by itself sufficient):**
    Even when `τ = 1/2 < 1`, with `ψ = 1/2` and `δ = 1/3`, `τ > ψ * δ / (1 - δ) = 1/4`,
    so the trigger arrangement fails. -/
theorem tau_below_one_not_enough :
    let τ : R := 1 / 2
    let ψ : R := 1 / 2
    let δ : R := 1 / 3
    τ < 1 ∧ 0 < ψ ∧ ψ ≤ 1 ∧ 0 ≤ δ ∧ δ < 1 ∧ ¬ (τ ≤ ψ * (δ / (1 - δ))) := by
  intro τ ψ δ
  have h2 : (0 : R) < 2 := two_pos
  have h3 : (0 : R) < 3 := ofNat_pos (by decide)
  have h4 : (0 : R) < 4 := ofNat_pos (by decide)
  have h1mδ : (1 : R) - 1 / 3 = 2 / 3 := by
    apply mul_right_cancel (ne_of_gt h3)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h3), mul_div_cancel (ne_of_gt h3)]
    apply add_right_cancel (c := (1 : R)); rw [sub_add_cancel]; rfl
  have hrhs : ψ * (δ / (1 - δ)) = 1 / 4 := by
    change (1 / 2 : R) * ((1 / 3) / (1 - 1 / 3)) = 1 / 4
    rw [h1mδ]
    have hd : (1 / 3 : R) / (2 / 3) = 1 / 2 := by
      rw [div_eq_div_iff (ne_of_gt (div_pos two_pos h3)) (ne_of_gt h2)]
      apply mul_right_cancel (ne_of_gt h3)
      rw [mul_assoc' (1 / 3 : R), mul_comm' (2 : R) 3, ← mul_assoc', mul_div_cancel (ne_of_gt h3),
          one_mul', one_mul', mul_div_cancel (ne_of_gt h3)]
    rw [hd, div_mul_div _ _ _ _ (ne_of_gt h2) (ne_of_gt h2), mul_one]
    congr 1; change ofNat 2 * ofNat 2 = ofNat 4; rw [← ofNat_mul]
  have hltNat : ∀ {a b : Nat}, a < b → (ofNat a : R) < ofNat b := fun {a b} hab => by
    have hk : 0 < b - a := Nat.sub_pos_of_lt hab
    have hba : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
    rw [← hba, ofNat_add]; have := add_lt_add_left (ofNat_pos (R := R) hk) (ofNat a); rw [add_zero] at this; exact this
  refine ⟨?_, div_pos zero_lt_one h2, ?_, le_of_lt (div_pos zero_lt_one h3), ?_, ?_⟩
  · rw [div_lt_iff h2, one_mul']; exact hltNat (by decide)
  · rw [div_le_iff h2, one_mul']; exact le_of_lt (hltNat (by decide))
  · rw [div_lt_iff h3, one_mul']; exact hltNat (by decide)
  · rw [hrhs]
    apply not_le_of_lt
    rw [div_lt_iff h4, div_mul_eq_mul_div, one_mul', lt_div_iff h2, one_mul']
    exact hltNat (by decide)

/-- **Proposition 8(ii) (`prop:trigger`):** Under the binary no-false-alarm signal and
    `U_i(D, s_{-i}) ≥ P_i`, a perfect public equilibrium in which `s^C` is played in
    every period on the equilibrium path exists iff `(1 - δ) * G_i ≤ δ * ψ_i * v_i`
    for every player `i`. -/
theorem prop_trigger_ii (G : StageGame n R) (sig : PublicSignal n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hDne : IsMixedNE G (pureMixed (allD n)))
    (hmin : ∀ i s, punishPayoff G i ≤ G.U i (update s i .D)) :
    (∃ σ : Fin n → PubStrat R,
      IsPPE G sig δ σ ∧ ∀ k, (fun i => σ i (List.replicate k false)) = pureMixed (allC n)) ↔
      ∀ i, (1 - δ) * gainAtC G i ≤ δ * sig.ψ i * surplus G i := by
  constructor
  · intro ⟨σ, hppe, honpath⟩ i
    -- On any no-alarm history `List.replicate k false`, σ yields R_i in every period
    have honpath_pay : ∀ t k, pubPeriodPayoff G sig σ i t (List.replicate k false) = rewardPayoff G i := by
      intro t
      induction t with
      | zero =>
        intro k
        simp only [pubPeriodPayoff, honpath k, expectedPayoff, expect_pureMixed]
        rfl
      | succ m ih =>
        intro k
        simp only [pubPeriodPayoff, honpath k, expect_pureMixed, sig.no_false_alarm,
            zero_mul, zero_add', sub_zero, one_mul']
        have hrep : false :: List.replicate k false = List.replicate (k + 1) false := rfl
        rw [hrep]
        exact ih (k + 1)
    have hval0 : pubContVal G sig δ σ i [] = rewardPayoff G i := by
      change discAvg δ (fun t => pubPeriodPayoff G sig σ i t (List.replicate 0 false)) = rewardPayoff G i
      rw [discAvg_congr (fun t => honpath_pay t 0), discAvg_const hδ0 hδ1]
    have hvalF : pubContVal G sig δ σ i [false] = rewardPayoff G i := by
      change discAvg δ (fun t => pubPeriodPayoff G sig σ i t (List.replicate 1 false)) = rewardPayoff G i
      rw [discAvg_congr (fun t => honpath_pay t 1), discAvg_const hδ0 hδ1]
    have hvalT : punishPayoff G i ≤ pubContVal G sig δ σ i [true] :=
      pub_minmax_ge_P G sig hδ0 hδ1 hmin hppe i [true]
    -- One-shot deviation to D at period 0 (h = [])
    have hdev := isPPE_pubDev hppe i (pubOneShot σ i [] 0)
      (isValidPubStrat_oneShot hppe.1 i [] (le_refl' 0) zero_le_one) []
    rw [pubContVal_oneShot G sig hδ0 hδ1 hppe.1 i [] (le_refl' 0) zero_le_one, hval0] at hdev
    unfold pubOneShotVal at hdev
    dsimp only at hdev
    have h0eq : (fun j => σ j []) = pureMixed (allC n) := honpath 0
    rw [h0eq, ← pureMixed_update_D, hvalF] at hdev
    simp only [expectedPayoff, expect_pureMixed, sig.single_dev] at hdev
    rw [payoff_dev_C G i] at hdev
    have hlower : (1 - δ) * (rewardPayoff G i + gainAtC G i) +
        δ * ((1 - sig.ψ i) * rewardPayoff G i + sig.ψ i * punishPayoff G i) ≤
        rewardPayoff G i := by
      have h1 : δ * ((1 - sig.ψ i) * rewardPayoff G i + sig.ψ i * punishPayoff G i) ≤
          δ * (sig.ψ i * pubContVal G sig δ σ i [true] + (1 - sig.ψ i) * rewardPayoff G i) := by
        rw [add_comm' ((1 - sig.ψ i) * rewardPayoff G i)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hvalT (le_of_lt (sig.ψ_pos i))) _) hδ0
      exact le_trans' (add_le_add_left' h1 _) hdev
    exact (trigger_ineq_iff δ (sig.ψ i) (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mp hlower
  · intro hineq
    refine ⟨triggerStrat, (prop_trigger_i G sig hδ0 hδ1 hDne).mpr hineq, fun k => ?_⟩
    have hno : hasAlarm (List.replicate k false) = false := by
      induction k with
      | zero => rfl
      | succ m ih => exact ih
    exact trigger_at_noAlarm (List.replicate k false) hno

end PublicMonitoring

/-! ### Part II: Perfect-Monitoring Repeated Game (Proposition 8(iii)) -/

section PerfectMonitoring
variable {n : Nat} {R : Type} [CompleteOrderedField R]

/-- Perfect-monitoring history: list of past realized action profiles, most recent first. -/
abbrev PerfHist (n : Nat) := List (Profile n)

/-- Mixed behavioral strategy under perfect monitoring. -/
abbrev PerfStrat (n : Nat) (R : Type) := PerfHist n → R

def IsValidPerfStrat (τ : PerfStrat n R) : Prop :=
  ∀ h, 0 ≤ τ h ∧ τ h ≤ 1

def IsValidPerfProfile (σ : Fin n → PerfStrat n R) : Prop :=
  ∀ i, IsValidPerfStrat (σ i)

theorem isMixed_perfAt {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ) (h : PerfHist n) :
    IsMixed (fun i => σ i h) := fun i => hσ i h

/-- Exact expected stage payoff of player `i` at relative period `t` from history `h`. -/
def perfPeriodPayoff (G : StageGame n R) (σ : Fin n → PerfStrat n R) (i : Fin n) :
    Nat → PerfHist n → R
  | 0, h => expectedPayoff G i (fun j => σ j h)
  | t + 1, h => expect (fun j => σ j h) (fun s => perfPeriodPayoff G σ i t (s :: h))

theorem perfPeriodPayoff_bounds (G : StageGame n R)
    {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ) (i : Fin n) (t : Nat) (h : PerfHist n) :
    minProfile (G.U i) ≤ perfPeriodPayoff G σ i t h ∧
    perfPeriodPayoff G σ i t h ≤ maxProfile (G.U i) := by
  induction t generalizing h with
  | zero => exact expect_bounds (isMixed_perfAt hσ h) (G.U i)
  | succ k ih =>
    simp only [perfPeriodPayoff]
    constructor
    · rw [← expect_const (fun j => σ j h) (minProfile (G.U i))]
      exact expect_le (isMixed_perfAt hσ h) (fun s => (ih (s :: h)).1)
    · rw [← expect_const (fun j => σ j h) (maxProfile (G.U i))]
      exact expect_le (isMixed_perfAt hσ h) (fun s => (ih (s :: h)).2)

/-- Continuation value (discounted average payoff) under perfect monitoring. -/
noncomputable def perfContVal (G : StageGame n R) (δ : R)
    (σ : Fin n → PerfStrat n R) (i : Fin n) (h : PerfHist n) : R :=
  discAvg δ (fun t => perfPeriodPayoff G σ i t h)

theorem perfContVal_bounds (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ) (i : Fin n) (h : PerfHist n) :
    minProfile (G.U i) ≤ perfContVal G δ σ i h ∧
    perfContVal G δ σ i h ≤ maxProfile (G.U i) := by
  have hb := fun t => perfPeriodPayoff_bounds G hσ i t h
  unfold perfContVal
  constructor
  · rw [← discAvg_const hδ0 hδ1 (minProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 (fun _ => ⟨le_refl' _, le_refl' _⟩) hb (fun t => (hb t).1)
  · rw [← discAvg_const hδ0 hδ1 (maxProfile (G.U i))]
    exact discAvg_mono hδ0 hδ1 hb (fun _ => ⟨le_refl' _, le_refl' _⟩) (fun t => (hb t).2)

/-- Linearity of `discAvg` through `expect`: `discAvg δ (fun t => expect σ (F t)) = expect σ (fun s => discAvg δ (fun t => F t s))`. -/
theorem discAvg_expect {k : Nat} {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : Fin k → R) (hσ : IsMixed σ) (F : Nat → Profile k → R) {a b : R}
    (hF : ∀ t s, a ≤ F t s ∧ F t s ≤ b) :
    discAvg δ (fun t => expect σ (F t)) = expect σ (fun s => discAvg δ (fun t => F t s)) := by
  induction k with
  | zero =>
    simp only [expect]
  | succ m ih =>
    simp only [expect]
    have hσ' : IsMixed (fun j : Fin m => σ j.castSucc) := fun j => hσ j.castSucc
    have hp := hσ (Fin.last m)
    have hFC : ∀ t (s : Profile m), a ≤ F t (snocAction s .C) ∧ F t (snocAction s .C) ≤ b :=
      fun t s => hF t (snocAction s .C)
    have hFD : ∀ t (s : Profile m), a ≤ F t (snocAction s .D) ∧ F t (snocAction s .D) ≤ b :=
      fun t s => hF t (snocAction s .D)
    have hCbd : ∀ t, a ≤ expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .C)) ∧
        expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .C)) ≤ b := fun t =>
      ⟨by rw [← expect_const _ a]; exact expect_le hσ' (fun s => (hFC t s).1),
       by rw [← expect_const _ b]; exact expect_le hσ' (fun s => (hFC t s).2)⟩
    have hDbd : ∀ t, a ≤ expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .D)) ∧
        expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .D)) ≤ b := fun t =>
      ⟨by rw [← expect_const _ a]; exact expect_le hσ' (fun s => (hFD t s).1),
       by rw [← expect_const _ b]; exact expect_le hσ' (fun s => (hFD t s).2)⟩
    have hCbd' : ∀ t, σ (Fin.last m) * a ≤ σ (Fin.last m) * expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .C)) ∧
        σ (Fin.last m) * expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .C)) ≤ σ (Fin.last m) * b := fun t =>
      ⟨mul_le_mul_of_nonneg_left (hCbd t).1 hp.1, mul_le_mul_of_nonneg_left (hCbd t).2 hp.1⟩
    have hDbd' : ∀ t, (1 - σ (Fin.last m)) * a ≤ (1 - σ (Fin.last m)) * expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .D)) ∧
        (1 - σ (Fin.last m)) * expect (fun j : Fin m => σ j.castSucc) (fun s => F t (snocAction s .D)) ≤ (1 - σ (Fin.last m)) * b := fun t =>
      ⟨mul_le_mul_of_nonneg_left (hDbd t).1 (sub_nonneg.mpr hp.2),
       mul_le_mul_of_nonneg_left (hDbd t).2 (sub_nonneg.mpr hp.2)⟩
    rw [discAvg_add hδ0 hδ1 hCbd' hDbd',
        discAvg_smul hδ0 hδ1 (σ (Fin.last m)) hCbd,
        discAvg_smul hδ0 hδ1 (1 - σ (Fin.last m)) hDbd,
        ih _ hσ' (fun t s => F t (snocAction s .C)) hFC,
        ih _ hσ' (fun t s => F t (snocAction s .D)) hFD]

theorem perfContVal_bellman (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ) (i : Fin n) (h : PerfHist n) :
    perfContVal G δ σ i h =
      (1 - δ) * expectedPayoff G i (fun j => σ j h) +
      δ * expect (fun j => σ j h) (fun s => perfContVal G δ σ i (s :: h)) := by
  unfold perfContVal
  rw [discAvg_bellman hδ0 hδ1 (fun t => perfPeriodPayoff_bounds G hσ i t h)]
  congr 1; congr 1
  simp only [perfPeriodPayoff]
  exact discAvg_expect hδ0 hδ1 (fun j => σ j h) (isMixed_perfAt hσ h)
    (fun t s => perfPeriodPayoff G σ i t (s :: h))
    (fun t s => perfPeriodPayoff_bounds G hσ i t (s :: h))

/-- Subgame-perfect equilibrium (SPE) under perfect monitoring. -/
def IsSPE (G : StageGame n R) (δ : R) (σ : Fin n → PerfStrat n R) : Prop :=
  IsValidPerfProfile σ ∧
  ∀ i (τ : PerfStrat n R), IsValidPerfStrat τ → ∀ h,
    perfContVal G δ (update σ i τ) i h ≤ perfContVal G δ σ i h

noncomputable def perfOneShot (σ : Fin n → PerfStrat n R) (i : Fin n) (h0 : PerfHist n) (q : R) :
    PerfStrat n R :=
  letI := Classical.propDecidable
  fun h => if h = h0 then q else σ i h

theorem isValidPerfStrat_oneShot {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ)
    (i : Fin n) (h0 : PerfHist n) {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsValidPerfStrat (perfOneShot σ i h0 q) := by
  intro h; unfold perfOneShot
  by_cases hh : h = h0
  · simp [hh]; exact ⟨hq0, hq1⟩
  · simp [hh]; exact hσ i h

noncomputable def perfOneShotVal (G : StageGame n R) (δ : R)
    (σ : Fin n → PerfStrat n R) (i : Fin n) (h : PerfHist n) (q : R) : R :=
  let m := update (fun j => σ j h) i q
  (1 - δ) * expectedPayoff G i m +
  δ * expect m (fun s => perfContVal G δ σ i (s :: h))

theorem perfPeriodPayoff_strictExt (G : StageGame n R)
    (σ : Fin n → PerfStrat n R) (i : Fin n) (h0 : PerfHist n) (q : R) :
    ∀ t h, h0.length < h.length →
      perfPeriodPayoff G (update σ i (perfOneShot σ i h0 q)) i t h =
      perfPeriodPayoff G σ i t h := by
  intro t
  induction t with
  | zero =>
    intro h hlen
    simp only [perfPeriodPayoff]
    have hneq : h ≠ h0 := fun heq => Nat.lt_irrefl _ (heq ▸ hlen)
    have hfn : (fun j => update σ i (perfOneShot σ i h0 q) j h) = (fun j => σ j h) := by
      funext j; unfold update perfOneShot
      by_cases hj : j = i
      · subst hj; simp [hneq]
      · simp [hj]
    rw [hfn]
  | succ k ih =>
    intro h hlen
    simp only [perfPeriodPayoff]
    have hneq : h ≠ h0 := fun heq => Nat.lt_irrefl _ (heq ▸ hlen)
    have hfn : (fun j => update σ i (perfOneShot σ i h0 q) j h) = (fun j => σ j h) := by
      funext j; unfold update perfOneShot
      by_cases hj : j = i
      · subst hj; simp [hneq]
      · simp [hj]
    rw [hfn]
    exact expect_congr _ (fun s => ih (s :: h) (by simp; omega))

theorem perfContVal_oneShot (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ) (i : Fin n) (h : PerfHist n)
    {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    perfContVal G δ (update σ i (perfOneShot σ i h q)) i h =
      perfOneShotVal G δ σ i h q := by
  have hσ' : IsValidPerfProfile (update σ i (perfOneShot σ i h q)) := by
    intro j; unfold update
    by_cases hj : j = i
    · subst hj; simp; exact isValidPerfStrat_oneShot hσ j h hq0 hq1
    · simp [hj]; exact hσ j
  rw [perfContVal_bellman G hδ0 hδ1 hσ' i h]
  have hcur : (fun j => update σ i (perfOneShot σ i h q) j h) = update (fun j => σ j h) i q := by
    funext j; unfold update perfOneShot
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hcur]
  unfold perfOneShotVal
  congr 1; congr 1
  apply expect_congr; intro s
  unfold perfContVal
  exact discAvg_congr (fun t => perfPeriodPayoff_strictExt G σ i h q t (s :: h) (by simp))

/-- **One-Shot Deviation Principle for SPE** under perfect monitoring. -/
theorem perf_osdp (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : Fin n → PerfStrat n R} (hσ : IsValidPerfProfile σ)
    (hosd : ∀ i h q, 0 ≤ q → q ≤ 1 →
      perfOneShotVal G δ σ i h q ≤ perfContVal G δ σ i h) :
    IsSPE G δ σ := by
  refine ⟨hσ, fun i τ hτ h => ?_⟩
  have hσ' : IsValidPerfProfile (update σ i τ) := by
    intro j; unfold update
    by_cases hj : j = i
    · subst hj; simp; exact hτ
    · simp [hj]; exact hσ j
  let B := maxProfile (G.U i) - minProfile (G.U i)
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr
    (le_trans' (minProfile_le (G.U i) (allD n)) (le_maxProfile (G.U i) (allD n)))
  have hbound : ∀ T h',
      perfContVal G δ (update σ i τ) i h' ≤ perfContVal G δ σ i h' + pow δ T * B := by
    intro T
    induction T with
    | zero =>
      intro h'
      rw [pow_zero, one_mul']
      have h1 := (perfContVal_bounds G hδ0 hδ1 hσ' i h').2
      have h2 := (perfContVal_bounds G hδ0 hδ1 hσ i h').1
      have h3 := add_le_add_right h2 B
      rw [add_comm' (minProfile (G.U i)) B, sub_add_cancel] at h3
      exact le_trans' h1 h3
    | succ k ih =>
      intro h'
      rw [perfContVal_bellman G hδ0 hδ1 hσ' i h']
      have hcur : (fun j => update σ i τ j h') = update (fun j => σ j h') i (τ h') := by
        funext j; unfold update
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hcur]
      let m := update (fun j => σ j h') i (τ h')
      have hm : IsMixed m := isMixed_update (isMixed_perfAt hσ h') i (hτ h').1 (hτ h').2
      have hcont : expect m (fun s => perfContVal G δ (update σ i τ) i (s :: h')) ≤
          expect m (fun s => perfContVal G δ σ i (s :: h')) + pow δ k * B := by
        calc
          _ ≤ expect m (fun s => perfContVal G δ σ i (s :: h') + pow δ k * B) :=
            expect_le hm (fun s => ih (s :: h'))
          _ = expect m (fun s => perfContVal G δ σ i (s :: h')) + pow δ k * B := by
            rw [expect_add, expect_const]
      have hmul := mul_le_mul_of_nonneg_left hcont hδ0
      rw [left_distrib', ← mul_assoc', mul_comm' δ (pow δ k), ← pow_succ] at hmul
      have hadd := add_le_add_left' hmul ((1 - δ) * expectedPayoff G i m)
      rw [← add_assoc'] at hadd
      exact le_trans' hadd (add_le_add_right (hosd i h' (τ h') (hτ h').1 (hτ h').2) _)
  apply Classical.byContradiction; intro hnot
  have hlt : perfContVal G δ σ i h < perfContVal G δ (update σ i τ) i h := lt_of_not_le hnot
  have hdiff : 0 < perfContVal G δ (update σ i τ) i h - perfContVal G δ σ i h := sub_pos.mpr hlt
  have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos hB_nonneg zero_lt_one
  obtain ⟨N, hN⟩ := pow_tendsto_zero hδ0 hδ1 (div_pos hdiff hB1)
  have hpow := hN N (Nat.le_refl N)
  have hle1 : pow δ N * B ≤ pow δ N * (B + 1) :=
    mul_le_mul_of_nonneg_left (by
      have := add_le_add_left' zero_le_one B; rw [add_zero] at this; exact this) (pow_nonneg hδ0 N)
  have hlt2 : pow δ N * (B + 1) < perfContVal G δ (update σ i τ) i h - perfContVal G δ σ i h := by
    have := mul_lt_mul_of_pos_right hpow hB1
    rw [mul_div_cancel (ne_of_gt hB1)] at this; exact this
  have hcontra := sub_le_sub (hbound N h) (le_refl' (perfContVal G δ σ i h))
  rw [add_comm' (perfContVal G δ σ i h), add_sub_cancel] at hcontra
  exact lt_irrefl _ (lt_of_le_of_lt hcontra (lt_of_le_of_lt hle1 hlt2))

/-- Grim trigger under perfect monitoring: cooperate iff every past period was `s^C`. -/
noncomputable def allPastC : PerfHist n → Bool
  | [] => true
  | s :: h =>
      letI := Classical.propDecidable
      if s = allC n then allPastC h else false

noncomputable def grimStrat : Fin n → PerfStrat n R :=
  fun _ h => if allPastC h then 1 else 0

theorem isValidPerfProfile_grim : IsValidPerfProfile (n := n) (R := R) grimStrat := by
  intro i h; unfold grimStrat
  cases allPastC h
  · exact ⟨le_refl' 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl' 1⟩

theorem grim_at_coop (h : PerfHist n) (hc : allPastC h = true) :
    (fun j : Fin n => grimStrat (R := R) j h) = pureMixed (allC n) := by
  funext j; unfold grimStrat pureMixed allC; simp [hc]

theorem grim_at_punish (h : PerfHist n) (hc : allPastC h = false) :
    (fun j : Fin n => grimStrat (R := R) j h) = pureMixed (allD n) := by
  funext j; unfold grimStrat pureMixed allD; simp [hc]

theorem allPastC_cons_allC (h : PerfHist n) (hc : allPastC h = true) :
    allPastC (allC n :: h) = true := by
  simp [allPastC, hc]

theorem allPastC_cons_ne (h : PerfHist n) {s : Profile n} (hne : s ≠ allC n) :
    allPastC (s :: h) = false := by
  simp [allPastC, hne]

theorem allPastC_cons_false (h : PerfHist n) (hc : allPastC h = false) (s : Profile n) :
    allPastC (s :: h) = false := by
  by_cases hs : s = allC n <;> simp [allPastC, hs, hc]

theorem grim_payoff_coop (G : StageGame n R) (i : Fin n) :
    ∀ t h, allPastC h = true → perfPeriodPayoff G grimStrat i t h = rewardPayoff G i := by
  intro t
  induction t with
  | zero =>
    intro h hc
    simp only [perfPeriodPayoff, grim_at_coop h hc, expectedPayoff, expect_pureMixed]; rfl
  | succ k ih =>
    intro h hc
    simp only [perfPeriodPayoff, grim_at_coop h hc, expect_pureMixed]
    exact ih (allC n :: h) (allPastC_cons_allC h hc)

theorem grim_payoff_punish (G : StageGame n R) (i : Fin n) :
    ∀ t h, allPastC h = false → perfPeriodPayoff G grimStrat i t h = punishPayoff G i := by
  intro t
  induction t with
  | zero =>
    intro h hc
    simp only [perfPeriodPayoff, grim_at_punish h hc, expectedPayoff, expect_pureMixed]; rfl
  | succ k ih =>
    intro h hc
    simp only [perfPeriodPayoff, grim_at_punish h hc, expect_pureMixed]
    exact ih (allD n :: h) (allPastC_cons_false h hc (allD n))

theorem grim_contVal_coop (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (i : Fin n) (h : PerfHist n) (hc : allPastC h = true) :
    perfContVal G δ grimStrat i h = rewardPayoff G i := by
  unfold perfContVal
  rw [discAvg_congr (fun t => grim_payoff_coop G i t h hc), discAvg_const hδ0 hδ1]

theorem grim_contVal_punish (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (i : Fin n) (h : PerfHist n) (hc : allPastC h = false) :
    perfContVal G δ grimStrat i h = punishPayoff G i := by
  unfold perfContVal
  rw [discAvg_congr (fun t => grim_payoff_punish G i t h hc), discAvg_const hδ0 hδ1]

theorem perf_minmax_ge_P (G : StageGame n R) {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hmin : ∀ i s, punishPayoff G i ≤ G.U i (update s i .D))
    {σ : Fin n → PerfStrat n R} (hspe : IsSPE G δ σ) (i : Fin n) (h : PerfHist n) :
    punishPayoff G i ≤ perfContVal G δ σ i h := by
  let alwaysD : PerfStrat n R := fun _ => 0
  have hvalidD : IsValidPerfStrat alwaysD := fun _ => ⟨le_refl' 0, zero_le_one⟩
  have hσD : IsValidPerfProfile (update σ i alwaysD) := by
    intro j; unfold update
    by_cases hj : j = i
    · subst hj; simp; exact hvalidD
    · simp [hj]; exact hspe.1 j
  have hper : ∀ t h', punishPayoff G i ≤ perfPeriodPayoff G (update σ i alwaysD) i t h' := by
    intro t
    induction t with
    | zero =>
      intro h'
      simp only [perfPeriodPayoff, expectedPayoff]
      have hfn : (fun j => update σ i alwaysD j h') = update (fun j => σ j h') i 0 := by
        funext j; unfold update alwaysD
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hfn, expect_update_zero, ← expect_const (fun j => σ j h') (punishPayoff G i)]
      exact expect_le (isMixed_perfAt hspe.1 h') (hmin i)
    | succ k ih =>
      intro h'
      simp only [perfPeriodPayoff]
      rw [← expect_const (fun j => update σ i alwaysD j h') (punishPayoff G i)]
      exact expect_le (isMixed_perfAt hσD h') (fun s => ih (s :: h'))
  have hvalD : punishPayoff G i ≤ perfContVal G δ (update σ i alwaysD) i h := by
    unfold perfContVal
    rw [← discAvg_const hδ0 hδ1 (punishPayoff G i)]
    exact discAvg_mono hδ0 hδ1 (fun _ => ⟨le_refl' _, le_refl' _⟩)
      (fun t => perfPeriodPayoff_bounds G hσD i t h) (fun t => hper t h)
  exact le_trans' hvalD (hspe.2 i alwaysD hvalidD h)

/-- **Proposition 8(iii) (`prop:trigger`):** Under perfect monitoring, assuming `s^D`
    is a stage-game NE and `U_i(D, s_{-i}) ≥ P_i` for every player and `s_{-i}`, a
    subgame-perfect equilibrium in which `s^C` is played in every period on path
    exists iff `(1 - δ) * G_i ≤ δ * v_i` for every player `i`. -/
theorem prop_trigger_iii (G : StageGame n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hDne : IsMixedNE G (pureMixed (allD n)))
    (hmin : ∀ i s, punishPayoff G i ≤ G.U i (update s i .D)) :
    (∃ σ : Fin n → PerfStrat n R,
      IsSPE G δ σ ∧ ∀ k, (fun i => σ i (List.replicate k (allC n))) = pureMixed (allC n)) ↔
      ∀ i, (1 - δ) * gainAtC G i ≤ δ * surplus G i := by
  constructor
  · intro ⟨σ, hspe, honpath⟩ i
    have honpath_pay : ∀ t k, perfPeriodPayoff G σ i t (List.replicate k (allC n)) = rewardPayoff G i := by
      intro t
      induction t with
      | zero =>
        intro k; simp only [perfPeriodPayoff, honpath k, expectedPayoff, expect_pureMixed]; rfl
      | succ m ih =>
        intro k
        simp only [perfPeriodPayoff, honpath k, expect_pureMixed]
        have hrep : allC n :: List.replicate k (allC n) = List.replicate (k + 1) (allC n) := rfl
        rw [hrep]; exact ih (k + 1)
    have hval0 : perfContVal G δ σ i [] = rewardPayoff G i := by
      change discAvg δ (fun t => perfPeriodPayoff G σ i t (List.replicate 0 (allC n))) = rewardPayoff G i
      rw [discAvg_congr (fun t => honpath_pay t 0), discAvg_const hδ0 hδ1]
    have hvalDev : punishPayoff G i ≤ perfContVal G δ σ i [update (allC n) i .D] :=
      perf_minmax_ge_P G hδ0 hδ1 hmin hspe i [update (allC n) i .D]
    have hdev := hspe.2 i (perfOneShot σ i [] 0)
      (isValidPerfStrat_oneShot hspe.1 i [] (le_refl' 0) zero_le_one) []
    rw [perfContVal_oneShot G hδ0 hδ1 hspe.1 i [] (le_refl' 0) zero_le_one, hval0] at hdev
    unfold perfOneShotVal at hdev
    dsimp only at hdev
    have h0eq : (fun j => σ j []) = pureMixed (allC n) := honpath 0
    rw [h0eq, ← pureMixed_update_D] at hdev
    simp only [expectedPayoff, expect_pureMixed] at hdev
    rw [payoff_dev_C G i] at hdev
    have hlower : (1 - δ) * (rewardPayoff G i + gainAtC G i) + δ * punishPayoff G i ≤
        rewardPayoff G i :=
      le_trans' (add_le_add_left' (mul_le_mul_of_nonneg_left hvalDev hδ0) _) hdev
    have hstep := (trigger_ineq_iff δ 1 (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mp (by
      rw [sub_self, zero_mul, zero_add', one_mul']; exact hlower)
    rw [mul_one] at hstep; exact hstep
  · intro hineq
    refine ⟨grimStrat, ?_, fun k => ?_⟩
    · apply perf_osdp G hδ0 hδ1 isValidPerfProfile_grim
      intro i h q hq0 hq1
      unfold perfOneShotVal
      dsimp only
      cases hc : allPastC h
      · -- Punishment phase
        rw [grim_at_punish h hc, grim_contVal_punish G hδ0 hδ1 i h hc]
        have hcont : expect (update (pureMixed (allD n)) i q) (fun s => perfContVal G δ grimStrat i (s :: h)) =
            punishPayoff G i := by
          rw [← expect_const (update (pureMixed (allD n)) i q) (punishPayoff G i)]
          exact expect_congr _ (fun s => grim_contVal_punish G hδ0 hδ1 i (s :: h)
            (allPastC_cons_false h hc s))
        rw [hcont]
        have hstage : expectedPayoff G i (update (pureMixed (allD n)) i q) ≤ punishPayoff G i := by
          have := hDne.2 i q hq0 hq1
          unfold expectedPayoff at this; rw [expect_pureMixed] at this; exact this
        calc
          (1 - δ) * expectedPayoff G i (update (pureMixed (allD n)) i q) + δ * punishPayoff G i
            ≤ (1 - δ) * punishPayoff G i + δ * punishPayoff G i :=
              add_le_add_right (mul_le_mul_of_nonneg_left hstage (le_of_lt (sub_pos.mpr hδ1))) _
          _ = punishPayoff G i := by rw [← right_distrib, sub_add_cancel, one_mul']
      · -- Cooperative phase
        rw [grim_at_coop h hc, grim_contVal_coop G hδ0 hδ1 i h hc]
        let m := update (pureMixed (R := R) (allC n)) i q
        have hne_dev : update (allC n) i .D ≠ allC n := by
          intro heq
          have := congrFun heq i; rw [update_same] at this; exact Action.noConfusion this
        have hexpU : expectedPayoff G i m =
            q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i) := by
          unfold expectedPayoff
          rw [expect_split m (G.U i) i]
          have hm_i : m i = q := update_same _ _ _
          have hm1 : update m i 1 = pureMixed (allC n) := by
            unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
          have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
            unfold m; rw [update_overwrite, ← pureMixed_update_D]
          rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed, payoff_dev_C G i]; rfl
        have hexpCont : expect m (fun s => perfContVal G δ grimStrat i (s :: h)) =
            q * rewardPayoff G i + (1 - q) * punishPayoff G i := by
          rw [expect_split m _ i]
          have hm_i : m i = q := update_same _ _ _
          have hm1 : update m i 1 = pureMixed (allC n) := by
            unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
          have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
            unfold m; rw [update_overwrite, ← pureMixed_update_D]
          rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed,
              grim_contVal_coop G hδ0 hδ1 i (allC n :: h) (allPastC_cons_allC h hc),
              grim_contVal_punish G hδ0 hδ1 i (update (allC n) i .D :: h)
                (allPastC_cons_ne h hne_dev)]
        change (1 - δ) * expectedPayoff G i m +
          δ * expect m (fun s => perfContVal G δ grimStrat i (s :: h)) ≤ rewardPayoff G i
        rw [hexpU, hexpCont]
        let V_dev := (1 - δ) * (rewardPayoff G i + gainAtC G i) + δ * punishPayoff G i
        have hVdev_le : V_dev ≤ rewardPayoff G i := by
          have := (trigger_ineq_iff δ 1 (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mpr
            (by rw [mul_one]; exact hineq i)
          rw [sub_self, zero_mul, zero_add', one_mul'] at this; exact this
        have hlin : (1 - δ) * (q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i)) +
            δ * (q * rewardPayoff G i + (1 - q) * punishPayoff G i) =
            q * rewardPayoff G i + (1 - q) * V_dev := by
          rw [left_distrib' (1 - δ), left_distrib' δ, add_add_add_comm]
          congr 1
          · rw [← right_distrib, sub_add_cancel, one_mul']
          · rw [left_distrib' (1 - q) ((1 - δ) * (rewardPayoff G i + gainAtC G i)) (δ * punishPayoff G i)]
            congr 1
            · rw [← mul_assoc', mul_comm' (1 - δ) (1 - q), mul_assoc']
            · rw [← mul_assoc', mul_comm' δ (1 - q), mul_assoc']
        rw [hlin]
        calc
          q * rewardPayoff G i + (1 - q) * V_dev
            ≤ q * rewardPayoff G i + (1 - q) * rewardPayoff G i :=
              add_le_add_left' (mul_le_mul_of_nonneg_left hVdev_le (sub_nonneg.mpr hq1)) _
          _ = rewardPayoff G i := by rw [← right_distrib, add_comm' q, sub_add_cancel, one_mul']
    · have hc : allPastC (List.replicate k (allC n)) = true := by
        induction k with
        | zero => rfl
        | succ m ih => simp [List.replicate, allPastC, ih]
      exact grim_at_coop (List.replicate k (allC n)) hc

/-- **Proposition 8(iii) — Grim trigger itself (without needing the defector floor):**
    Under perfect monitoring, assuming only that `s^D` is a stage-game NE, grim trigger
    is an SPE iff `(1 - δ) * G_i ≤ δ * v_i` for every player `i`. -/
theorem grim_isSPE_iff (G : StageGame n R)
    {δ : R} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hDne : IsMixedNE G (pureMixed (allD n))) :
    IsSPE G δ grimStrat ↔ ∀ i, (1 - δ) * gainAtC G i ≤ δ * surplus G i := by
  constructor
  · intro hspe i
    have hdev := hspe.2 i (perfOneShot grimStrat i [] 0)
      (isValidPerfStrat_oneShot hspe.1 i [] (le_refl' 0) zero_le_one) []
    rw [perfContVal_oneShot G hδ0 hδ1 hspe.1 i [] (le_refl' 0) zero_le_one,
        grim_contVal_coop G hδ0 hδ1 i [] rfl] at hdev
    unfold perfOneShotVal at hdev
    dsimp only at hdev
    rw [grim_at_coop [] rfl, ← pureMixed_update_D] at hdev
    simp only [expectedPayoff, expect_pureMixed] at hdev
    have hne_dev : update (allC n) i .D ≠ allC n := by
      intro heq; have := congrFun heq i; rw [update_same] at this; exact Action.noConfusion this
    rw [payoff_dev_C G i,
        grim_contVal_punish G hδ0 hδ1 i [update (allC n) i .D] (allPastC_cons_ne [] hne_dev)] at hdev
    have hstep := (trigger_ineq_iff δ 1 (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mp (by
      rw [sub_self, zero_mul, zero_add', one_mul']; exact hdev)
    rw [mul_one] at hstep; exact hstep
  · intro hineq
    apply perf_osdp G hδ0 hδ1 isValidPerfProfile_grim
    intro i h q hq0 hq1
    unfold perfOneShotVal; dsimp only
    cases hc : allPastC h
    · rw [grim_at_punish h hc, grim_contVal_punish G hδ0 hδ1 i h hc]
      have hcont : expect (update (pureMixed (allD n)) i q) (fun s => perfContVal G δ grimStrat i (s :: h)) =
          punishPayoff G i := by
        rw [← expect_const (update (pureMixed (allD n)) i q) (punishPayoff G i)]
        exact expect_congr _ (fun s => grim_contVal_punish G hδ0 hδ1 i (s :: h)
          (allPastC_cons_false h hc s))
      rw [hcont]
      have hstage : expectedPayoff G i (update (pureMixed (allD n)) i q) ≤ punishPayoff G i := by
        have := hDne.2 i q hq0 hq1
        unfold expectedPayoff at this; rw [expect_pureMixed] at this; exact this
      calc
        (1 - δ) * expectedPayoff G i (update (pureMixed (allD n)) i q) + δ * punishPayoff G i
          ≤ (1 - δ) * punishPayoff G i + δ * punishPayoff G i :=
            add_le_add_right (mul_le_mul_of_nonneg_left hstage (le_of_lt (sub_pos.mpr hδ1))) _
        _ = punishPayoff G i := by rw [← right_distrib, sub_add_cancel, one_mul']
    · rw [grim_at_coop h hc, grim_contVal_coop G hδ0 hδ1 i h hc]
      let m := update (pureMixed (R := R) (allC n)) i q
      have hne_dev : update (allC n) i .D ≠ allC n := by
        intro heq; have := congrFun heq i; rw [update_same] at this; exact Action.noConfusion this
      have hexpU : expectedPayoff G i m =
          q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i) := by
        unfold expectedPayoff
        rw [expect_split m (G.U i) i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC n) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed, payoff_dev_C G i]; rfl
      have hexpCont : expect m (fun s => perfContVal G δ grimStrat i (s :: h)) =
          q * rewardPayoff G i + (1 - q) * punishPayoff G i := by
        rw [expect_split m _ i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC n) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC n) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed,
            grim_contVal_coop G hδ0 hδ1 i (allC n :: h) (allPastC_cons_allC h hc),
            grim_contVal_punish G hδ0 hδ1 i (update (allC n) i .D :: h)
              (allPastC_cons_ne h hne_dev)]
      change (1 - δ) * expectedPayoff G i m +
        δ * expect m (fun s => perfContVal G δ grimStrat i (s :: h)) ≤ rewardPayoff G i
      rw [hexpU, hexpCont]
      let V_dev := (1 - δ) * (rewardPayoff G i + gainAtC G i) + δ * punishPayoff G i
      have hVdev_le : V_dev ≤ rewardPayoff G i := by
        have := (trigger_ineq_iff δ 1 (rewardPayoff G i) (gainAtC G i) (punishPayoff G i)).mpr
          (by rw [mul_one]; exact hineq i)
        rw [sub_self, zero_mul, zero_add', one_mul'] at this; exact this
      have hlin : (1 - δ) * (q * rewardPayoff G i + (1 - q) * (rewardPayoff G i + gainAtC G i)) +
          δ * (q * rewardPayoff G i + (1 - q) * punishPayoff G i) =
          q * rewardPayoff G i + (1 - q) * V_dev := by
        rw [left_distrib' (1 - δ), left_distrib' δ, add_add_add_comm]
        congr 1
        · rw [← right_distrib, sub_add_cancel, one_mul']
        · rw [left_distrib' (1 - q) ((1 - δ) * (rewardPayoff G i + gainAtC G i)) (δ * punishPayoff G i)]
          congr 1
          · rw [← mul_assoc', mul_comm' (1 - δ) (1 - q), mul_assoc']
          · rw [← mul_assoc', mul_comm' δ (1 - q), mul_assoc']
      rw [hlin]
      calc
        q * rewardPayoff G i + (1 - q) * V_dev
          ≤ q * rewardPayoff G i + (1 - q) * rewardPayoff G i :=
            add_le_add_left' (mul_le_mul_of_nonneg_left hVdev_le (sub_nonneg.mpr hq1)) _
        _ = rewardPayoff G i := by rw [← right_distrib, add_comm' q, sub_add_cancel, one_mul']

end PerfectMonitoring

/-! ### Part III: Harsher Punishments Without the Defector Floor (Remark After Proposition 8) -/

section HarsherPunishment
variable {R : Type} [CompleteOrderedField R]

/-- Three-player symmetric stage game where `R = 3, P = 1, G = 1, v = 2`, `s^D` is a NE,
    and the defector floor fails (`U_i(D, C, D) = 0 < 1 = P`).
    Example due to Codex. -/
def harsherGame : StageGame 3 R where
  U := fun i s =>
    let k := countOtherC s i
    match s i with
    | .C => if k = 2 then 3 else if k = 1 then 0 else 1
    | .D => if k = 2 then 4 else if k = 1 then 0 else 1

/-- Binary public signal for `harsherGame`: no false alarm at `s^C`, alarm probability `1/5`
    after any other profile. -/
private theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : (ofNat a : R) < ofNat b := by
  have hk : 0 < b - a := Nat.sub_pos_of_lt h
  have hba : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt h)
  rw [← hba, ofNat_add]
  have := add_lt_add_left (ofNat_pos (R := R) hk) (ofNat a)
  rw [add_zero] at this; exact this

noncomputable def harsherSignal : PublicSignal 3 R where
  alarmProb := fun s =>
    letI := Classical.propDecidable
    if s = allC 3 then 0 else 1 / 5
  ψ := fun _ => 1 / 5
  prob_bounds := fun s => by
    split
    · exact ⟨le_refl' 0, zero_le_one⟩
    · have h5 : (0 : R) < 5 := ofNat_pos (by decide)
      refine ⟨le_of_lt (div_pos zero_lt_one h5), ?_⟩
      rw [div_le_iff h5, one_mul']
      exact le_of_lt (ofNat_lt_ofNat (by decide))
  no_false_alarm := by simp
  ψ_pos := fun _ => div_pos zero_lt_one (ofNat_pos (by decide))
  ψ_le_one := fun _ => by
    have h5 : (0 : R) < 5 := ofNat_pos (by decide)
    rw [div_le_iff h5, one_mul']
    exact le_of_lt (ofNat_lt_ofNat (by decide))
  single_dev := fun i => by
    have hne : update (allC 3) i .D ≠ allC 3 := by
      intro heq; have := congrFun heq i; rw [update_same] at this; exact Action.noConfusion this
    simp [hne]

/-- Number of periods elapsed since the first alarm (`none` while no alarm has occurred).
    Recall `PubHist` is stored most-recent first (`b :: h`). -/
def alarmPhase : PubHist → Option Nat
  | [] => none
  | b :: h =>
      match alarmPhase h with
      | some k => some (k + 1)
      | none => if b then some 0 else none

/-- Cyclic punishment profile: cooperate while `alarmPhase h = none`; after the first alarm,
    at phase `k`, player `(k % 3)` cooperates and the other two defect. -/
def cyclicStrat : Fin 3 → PubStrat R :=
  fun i h =>
    match alarmPhase h with
    | none => 1
    | some k => if i.val = k % 3 then 1 else 0

/-- Helper: pure action profile at punishment phase `k` (`(C,D,D)`, `(D,C,D)`, `(D,D,C)`). -/
def cycProf (k : Nat) : Profile 3 :=
  fun j => if j.val = k % 3 then Action.C else Action.D

private theorem fin3_cases (i : Fin 3) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

/-- **After Proposition 8 (Harsher Punishments Without the Floor):**
    For `harsherGame` and `harsherSignal` with `δ = 7/10`:
    1. `s^D` is a stage-game NE and Condition 4 (`v_i > 0`) holds.
    2. The defector floor `U_i(D, s_{-i}) ≥ P_i` fails.
    3. The trigger arrangement is NOT a PPE (`(1 - δ)*G = 3/10 > 7/25 = δ*ψ*v`).
    4. Yet `cyclicStrat` IS a full textbook PPE (resistant to all private-history deviations)
       in which `s^C` is played in every period on the equilibrium path. -/
theorem harsher_punishment_sustains_cooperation :
    let G := harsherGame (R := R)
    let sig := harsherSignal (R := R)
    let δ : R := 7 / 10
    0 ≤ δ ∧ δ < 1 ∧
    IsMixedNE G (pureMixed (allD 3)) ∧
    CondC4 G ∧
    (¬ ∀ i s, punishPayoff G i ≤ G.U i (update s i .D)) ∧
    (¬ IsPPE G sig δ triggerStrat) ∧
    (IsPPE G sig δ cyclicStrat ∧
     ∀ k, (fun i => cyclicStrat (R := R) i (List.replicate k false)) = pureMixed (allC 3)) := by
  intro G sig δ
  have h5 : (0 : R) < 5 := ofNat_pos (by decide)
  have h10 : (0 : R) < 10 := ofNat_pos (by decide)
  have h219 : (0 : R) < 219 := ofNat_pos (by decide)
  have hδ0 : 0 ≤ δ := le_of_lt (div_pos (ofNat_pos (by decide)) h10)
  have hδ1 : δ < 1 := by
    change (7 : R) / 10 < 1
    rw [div_lt_iff h10, one_mul']
    have : (10 : R) = (7 : R) + 3 := by change ofNat 10 = ofNat 7 + ofNat 3; rw [← ofNat_add]
    rw [this]; have := add_lt_add_left (ofNat_pos (R := R) (n := 3) (by decide)) (7 : R)
    rw [add_zero] at this; exact this
  have h1mδ : 1 - δ = 3 / 10 := by
    change (1 : R) - 7 / 10 = 3 / 10
    apply mul_right_cancel (ne_of_gt h10)
    rw [sub_mul, one_mul', mul_div_cancel (ne_of_gt h10), mul_div_cancel (ne_of_gt h10)]
    apply add_right_cancel (c := (7 : R)); rw [sub_add_cancel]
    change ofNat 10 = ofNat 3 + ofNat 7; rw [← ofNat_add]
  have hR_val : ∀ i, rewardPayoff G i = 3 := by
    intro i; unfold rewardPayoff G harsherGame
    have hc : countOtherC (allC 3) i = 2 := by unfold countOtherC; rw [countC_allC]; simp [allC]
    simp [allC, hc]
  have hP_val : ∀ i, punishPayoff G i = 1 := by
    intro i; unfold punishPayoff G harsherGame
    have hc : countOtherC (allD 3) i = 0 := by unfold countOtherC; rw [countC_allD]; simp [allD]
    simp [allD, hc]
  have hG_val : ∀ i, gainAtC G i = 1 := by
    intro i; unfold gainAtC gain G harsherGame
    have hc : countOtherC (allC 3) i = 2 := by unfold countOtherC; rw [countC_allC]; simp [allC]
    simp only [update_same, countOtherC_update, hc, ↓reduceIte]
    apply add_right_cancel (c := (3 : R)); rw [sub_add_cancel]; rw [add_comm']; rfl
  have hD_gain : ∀ i, gain G i (allD 3) = 0 := by
    intro i; unfold gain G harsherGame
    have hc : countOtherC (allD 3) i = 0 := by unfold countOtherC; rw [countC_allD]; simp [allD]
    simp [update_same, countOtherC_update, hc, sub_self]
  have hDne : IsMixedNE G (pureMixed (allD 3)) :=
    (thm_main_a_allD G).mpr (fun i => by rw [hD_gain i]; exact le_refl' 0)
  have hC4 : CondC4 G := fun i => by
    change punishPayoff G i < rewardPayoff G i
    rw [hP_val i, hR_val i]; exact ofNat_lt_ofNat (by decide)
  have hfloor_fails : ¬ ∀ i s, punishPayoff G i ≤ G.U i (update s i .D) := by
    intro hfloor
    let s : Profile 3 := cycProf 2
    have h0 := hfloor ⟨0, by decide⟩ s
    rw [hP_val] at h0
    have hcnt : countC s = 1 := by
      have hs : s = fun j => if j.val = 2 then Action.C else Action.D := rfl
      simp only [countC, s, cycProf, Fin.last, Fin.castSucc, actInd]
      decide
    have hoth : countOtherC s ⟨0, by decide⟩ = 1 := by
      unfold countOtherC; rw [hcnt]; simp [s, cycProf]
    unfold G harsherGame at h0
    simp only [update_same, countOtherC_update, hoth] at h0
    exact not_le_of_lt zero_lt_one h0
  have htrig_not : ¬ IsPPE G sig δ triggerStrat := by
    intro hppe
    have hineq := (prop_trigger_i G sig hδ0 hδ1 hDne).mp hppe ⟨0, by decide⟩
    have hv : surplus G ⟨0, by decide⟩ = 2 := by
      unfold surplus; rw [hR_val, hP_val]
      apply add_right_cancel (c := (1 : R)); rw [sub_add_cancel]
      change ofNat 3 = ofNat 2 + ofNat 1; rw [← ofNat_add]
    rw [h1mδ, hG_val, mul_one, hv] at hineq
    change (3 : R) / 10 ≤ (7 / 10) * (1 / 5) * 2 at hineq
    -- Multiply both sides by 50: 15 ≤ 14, contradiction!
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hineq (le_of_lt h10)) (le_of_lt h5)
    rw [mul_div_cancel (ne_of_gt h10),
        mul_assoc' ((7 / 10 : R) * (1 / 5)) 2 10, mul_comm' (2 : R) 10,
        ← mul_assoc' ((7 / 10 : R) * (1 / 5)) 10 2,
        mul_assoc' (7 / 10 : R) (1 / 5) 10, mul_comm' (1 / 5 : R) 10,
        ← mul_assoc' (7 / 10 : R) 10 (1 / 5), mul_div_cancel (ne_of_gt h10),
        mul_assoc' ((7 : R) * (1 / 5)) 2 5, mul_comm' (2 : R) 5,
        ← mul_assoc' ((7 : R) * (1 / 5)) 5 2, mul_assoc' (7 : R) (1 / 5) 5,
        mul_div_cancel (ne_of_gt h5), mul_one] at hmul
    have h15 : (3 : R) * 5 = ofNat 15 := by change ofNat 3 * ofNat 5 = ofNat 15; rw [← ofNat_mul]
    have h14 : (7 : R) * 2 = ofNat 14 := by change ofNat 7 * ofNat 2 = ofNat 14; rw [← ofNat_mul]
    rw [h15, h14] at hmul
    exact not_le_of_lt (ofNat_lt_ofNat (by decide)) hmul
  -- Now prove cyclicStrat is a full textbook PPE with s^C on path!
  have hvalid_cyc : IsValidPubProfile (n := 3) (R := R) cyclicStrat := by
    intro i h; unfold cyclicStrat
    cases alarmPhase h with
    | none => exact ⟨zero_le_one, le_refl' 1⟩
    | some k =>
      by_cases hk : i.val = k % 3
      · simp [hk]; exact ⟨zero_le_one, le_refl' 1⟩
      · simp [hk]; exact ⟨le_refl' 0, zero_le_one⟩
  have hcyc_none : ∀ h, alarmPhase h = none →
      (fun j : Fin 3 => cyclicStrat (R := R) j h) = pureMixed (allC 3) := by
    intro h ha; funext j; unfold cyclicStrat pureMixed allC; simp [ha]
  have hcyc_some : ∀ h k, alarmPhase h = some k →
      (fun j : Fin 3 => cyclicStrat (R := R) j h) = pureMixed (cycProf k) := by
    intro h k ha; funext j; unfold cyclicStrat pureMixed cycProf; simp only [ha]
    by_cases hj : j.val = k % 3 <;> simp [hj]
  -- Stage payoffs at cycProf k: 1 if i.val = k % 3, else 0; and cycProf k is a stage-game NE!
  have hcyc_count : ∀ k, countC (cycProf k) = 1 := by
    intro k
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;>
      (simp only [countC, cycProf, hm, Fin.last, Fin.castSucc, actInd]; decide)
  have hcyc_payoff : ∀ i k, G.U i (cycProf k) = if i.val = k % 3 then 1 else 0 := by
    intro i k
    unfold G harsherGame
    have hcnt := hcyc_count k
    by_cases hj : i.val = k % 3
    · have hsi : cycProf k i = Action.C := by simp [cycProf, hj]
      have hoth : countOtherC (cycProf k) i = 0 := by
        unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
      simp [hsi, hoth, hj]
    · have hsi : cycProf k i = Action.D := by simp [cycProf, hj]
      have hoth : countOtherC (cycProf k) i = 1 := by
        unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
      simp [hsi, hoth, hj]
  have hcyc_NE : ∀ k, IsMixedNE G (pureMixed (cycProf k)) := by
    intro k
    rw [isMixedNE_of_pure]
    intro i a
    have hcnt := hcyc_count k
    by_cases hj : i.val = k % 3
    · have hsi : cycProf k i = Action.C := by simp [cycProf, hj]
      have hoth : countOtherC (cycProf k) i = 0 := by
        unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
      cases a
      · rw [← hsi, update_self]; exact le_refl' _
      · unfold G harsherGame
        simp only [update_same, countOtherC_update, hsi, hoth]
        exact le_refl' 1
    · have hsi : cycProf k i = Action.D := by simp [cycProf, hj]
      have hoth : countOtherC (cycProf k) i = 1 := by
        unfold countOtherC; rw [hcnt, hsi]; simp [actInd]
      cases a
      · unfold G harsherGame
        simp only [update_same, countOtherC_update, hsi, hoth]
        exact le_refl' 0
      · rw [← hsi, update_self]; exact le_refl' _
  -- Continuation values under cyclicStrat:
  -- 1) When alarmPhase h = none: pubPeriodPayoff = 3 for all t, so pubContVal = 3.
  have hcyc_pay_none : ∀ t h, alarmPhase h = none →
      ∀ i, pubPeriodPayoff G sig cyclicStrat i t h = 3 := by
    intro t
    induction t with
    | zero =>
      intro h ha i
      simp only [pubPeriodPayoff, hcyc_none h ha, expectedPayoff, expect_pureMixed]
      exact hR_val i
    | succ m ih =>
      intro h ha i
      simp only [pubPeriodPayoff, hcyc_none h ha, expect_pureMixed, sig.no_false_alarm,
          zero_mul, zero_add', sub_zero, one_mul']
      have hF : alarmPhase (false :: h) = none := by simp [alarmPhase, ha]
      exact ih (false :: h) hF i
  have hcyc_val_none : ∀ i h, alarmPhase h = none → pubContVal G sig δ cyclicStrat i h = 3 := by
    intro i h ha; unfold pubContVal
    rw [discAvg_congr (fun t => hcyc_pay_none t h ha i), discAvg_const hδ0 hδ1]
  -- 2) When alarmPhase h = some k: pubPeriodPayoff at relative time t depends only on (k + t) % 3,
  --    so pubContVal equals V_cyc ((i.val + 3 - k % 3) % 3) ∈ {100/219, 70/219, 49/219}!
  let Vcyc : Nat → R := fun r =>
    if r = 0 then 100 / 219 else if r = 1 then 70 / 219 else 49 / 219
  have hVcyc_rec : ∀ r, r < 3 →
      Vcyc r = (1 - δ) * (if r = 0 then 1 else 0) + δ * Vcyc ((r + 2) % 3) := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- 100/219 = (3/10)*1 + (7/10)*(49/219) = (657 + 343)/2190 = 1000/2190 = 100/219
      simp only [Vcyc, ↓reduceIte, h1mδ, mul_one]
      change (100 : R) / 219 = 3 / 10 + (7 / 10) * (49 / 219)
      apply mul_right_cancel (ne_of_gt h10)
      apply mul_right_cancel (ne_of_gt h219)
      rw [mul_assoc' (100 / 219 : R), mul_comm' (10 : R) 219, ← mul_assoc',
          mul_div_cancel (ne_of_gt h219),
          right_distrib, right_distrib,
          mul_div_cancel (ne_of_gt h10),
          mul_assoc' (7 / 10 : R) (49 / 219) 10, mul_comm' (49 / 219 : R) 10,
          ← mul_assoc' (7 / 10 : R) 10 (49 / 219), mul_div_cancel (ne_of_gt h10),
          mul_assoc' (7 : R) (49 / 219) 219, mul_div_cancel (ne_of_gt h219)]
      change ofNat 100 * ofNat 10 = ofNat 3 * ofNat 219 + ofNat 7 * ofNat 49
      repeat rw [← ofNat_mul]
      rw [← ofNat_add]
    · -- 70/219 = (7/10)*(100/219)
      simp only [Vcyc, show (1 = 0) = False by decide, ↓reduceIte, mul_zero, zero_add']
      change (70 : R) / 219 = (7 / 10) * (100 / 219)
      apply mul_right_cancel (ne_of_gt h10)
      apply mul_right_cancel (ne_of_gt h219)
      rw [mul_assoc' (70 / 219 : R), mul_comm' (10 : R) 219, ← mul_assoc',
          mul_div_cancel (ne_of_gt h219),
          mul_assoc' (7 / 10 : R) (100 / 219) 10, mul_comm' (100 / 219 : R) 10,
          ← mul_assoc' (7 / 10 : R) 10 (100 / 219), mul_div_cancel (ne_of_gt h10),
          mul_assoc' (7 : R) (100 / 219) 219, mul_div_cancel (ne_of_gt h219)]
      change ofNat 70 * ofNat 10 = ofNat 7 * ofNat 100
      repeat rw [← ofNat_mul]
    · -- 49/219 = (7/10)*(70/219)
      simp only [Vcyc, show (2 = 0) = False by decide, show (2 = 1) = False by decide,
          show ((2 + 2) % 3 = 0) = False by decide, ↓reduceIte, mul_zero, zero_add']
      change (49 : R) / 219 = (7 / 10) * (70 / 219)
      apply mul_right_cancel (ne_of_gt h10)
      apply mul_right_cancel (ne_of_gt h219)
      rw [mul_assoc' (49 / 219 : R), mul_comm' (10 : R) 219, ← mul_assoc',
          mul_div_cancel (ne_of_gt h219),
          mul_assoc' (7 / 10 : R) (70 / 219) 10, mul_comm' (70 / 219 : R) 10,
          ← mul_assoc' (7 / 10 : R) 10 (70 / 219), mul_div_cancel (ne_of_gt h10),
          mul_assoc' (7 : R) (70 / 219) 219, mul_div_cancel (ne_of_gt h219)]
      change ofNat 49 * ofNat 10 = ofNat 7 * ofNat 70
      repeat rw [← ofNat_mul]
  -- Prove pubContVal at alarmPhase h = some k equals Vcyc ((i.val + 3 - k % 3) % 3) by contraction!
  have hcyc_val_some : ∀ i h k, alarmPhase h = some k →
      pubContVal G sig δ cyclicStrat i h = Vcyc ((i.val + 3 - k % 3) % 3) := by
    intro i
    -- Prove |pubContVal h - Vcyc(turn)| ≤ δ^T * M for all T, h, k
    let B : R := maxProfile (G.U i) - minProfile (G.U i) + 1
    have hB_pos : 0 < B := add_pos_of_nonneg_of_pos
      (sub_nonneg.mpr (le_trans' (minProfile_le (G.U i) (allD 3)) (le_maxProfile (G.U i) (allD 3))))
      zero_lt_one
    have hVcyc_bd : ∀ r, 0 ≤ Vcyc r ∧ Vcyc r ≤ 1 := by
      intro r; unfold Vcyc
      have h100 : (100 : R) / 219 ≤ 1 := by
        rw [div_le_iff h219, one_mul']
        have : (219 : R) = ofNat 100 + ofNat 119 := by change ofNat 219 = ofNat 100 + ofNat 119; rw [← ofNat_add]
        rw [this]; have := add_le_add_left' (ofNat_nonneg (R := R) 119) (ofNat 100); rw [add_zero] at this; exact this
      have h70 : (70 : R) / 219 ≤ 1 := by
        rw [div_le_iff h219, one_mul']
        have : (219 : R) = ofNat 70 + ofNat 149 := by change ofNat 219 = ofNat 70 + ofNat 149; rw [← ofNat_add]
        rw [this]; have := add_le_add_left' (ofNat_nonneg (R := R) 149) (ofNat 70); rw [add_zero] at this; exact this
      have h49 : (49 : R) / 219 ≤ 1 := by
        rw [div_le_iff h219, one_mul']
        have : (219 : R) = ofNat 49 + ofNat 170 := by change ofNat 219 = ofNat 49 + ofNat 170; rw [← ofNat_add]
        rw [this]; have := add_le_add_left' (ofNat_nonneg (R := R) 170) (ofNat 49); rw [add_zero] at this; exact this
      split
      · exact ⟨le_of_lt (div_pos (ofNat_pos (by decide)) h219), h100⟩
      · split
        · exact ⟨le_of_lt (div_pos (ofNat_pos (by decide)) h219), h70⟩
        · exact ⟨le_of_lt (div_pos (ofNat_pos (by decide)) h219), h49⟩
    let M : R := maxVal (absVal (maxProfile (G.U i))) (absVal (minProfile (G.U i))) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
      (le_trans' (absVal_nonneg _) (le_maxVal_left _ _)) zero_lt_one
    have hcontr : ∀ T h k, alarmPhase h = some k →
        absVal (pubContVal G sig δ cyclicStrat i h - Vcyc ((i.val + 3 - k % 3) % 3)) ≤ pow δ T * M := by
      intro T
      induction T with
      | zero =>
        intro h k _
        rw [pow_zero, one_mul']
        have hbd := pubContVal_bounds G sig hδ0 hδ1 hvalid_cyc i h
        have h1 : absVal (pubContVal G sig δ cyclicStrat i h) ≤
            maxVal (absVal (maxProfile (G.U i))) (absVal (minProfile (G.U i))) := by
          rw [absVal_le_iff]
          constructor
          · have hmin : -absVal (minProfile (G.U i)) ≤ minProfile (G.U i) := (absVal_le_iff.mp (le_refl' _)).1
            exact le_trans' (neg_le_neg (le_maxVal_right _ _)) (le_trans' hmin hbd.1)
          · exact le_trans' hbd.2 (le_trans' (le_absVal _) (le_maxVal_left _ _))
        have h2 : absVal (Vcyc ((i.val + 3 - k % 3) % 3)) ≤ 1 := by
          have hv := hVcyc_bd ((i.val + 3 - k % 3) % 3)
          rw [absVal_of_nonneg hv.1]; exact hv.2
        have htri : absVal (pubContVal G sig δ cyclicStrat i h - Vcyc ((i.val + 3 - k % 3) % 3)) ≤
            absVal (pubContVal G sig δ cyclicStrat i h) + absVal (Vcyc ((i.val + 3 - k % 3) % 3)) := by
          rw [sub_eq_add_neg]; exact le_trans' (absVal_add _ _) (by rw [absVal_neg]; exact le_refl' _)
        exact le_trans' htri (add_le_add h1 h2)
      | succ m ih =>
        intro h k ha
        rw [pubContVal_bellman G sig hδ0 hδ1 hvalid_cyc i h]
        rw [hcyc_some h k ha]
        simp only [expectedPayoff, expect_pureMixed]
        rw [hcyc_payoff i k]
        let r := (i.val + 3 - k % 3) % 3
        have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
        have hiff : (i.val = k % 3) ↔ (r = 0) := by
          have hi : i.val < 3 := i.isLt
          have hk : k % 3 < 3 := Nat.mod_lt k (by decide)
          unfold r; omega
        have hnext_r : (i.val + 3 - (k + 1) % 3) % 3 = (r + 2) % 3 := by
          have hi : i.val < 3 := i.isLt
          unfold r; omega
        have hT_ha : alarmPhase (true :: h) = some (k + 1) := by simp [alarmPhase, ha]
        have hF_ha : alarmPhase (false :: h) = some (k + 1) := by simp [alarmPhase, ha]
        have hihT := ih (true :: h) (k + 1) hT_ha
        have hihF := ih (false :: h) (k + 1) hF_ha
        rw [hnext_r] at hihT hihF
        have hrec := hVcyc_rec r hr_lt
        have hind_eq : (if i.val = k % 3 then (1 : R) else 0) = (if r = 0 then 1 else 0) := by
          by_cases hcond : r = 0
          · have h1 := hiff.mpr hcond; simp [h1, hcond]
          · have h1 : ¬ i.val = k % 3 := fun hc => hcond (hiff.mp hc); simp [h1, hcond]
        rw [hind_eq]
        -- Subtract hrec from Bellman expression; stage payoff cancels!
        let pA := sig.alarmProb (cycProf k)
        have hpA := sig.prob_bounds (cycProf k)
        let vT := pubContVal G sig δ cyclicStrat i (true :: h)
        let vF := pubContVal G sig δ cyclicStrat i (false :: h)
        let vNext := Vcyc ((r + 2) % 3)
        have hsub_eq :
            ((1 - δ) * (if r = 0 then (1 : R) else 0) + δ * (pA * vT + (1 - pA) * vF)) - Vcyc r =
            δ * (pA * (vT - vNext) + (1 - pA) * (vF - vNext)) := by
          have h1 : (pA * vT + (1 - pA) * vF) - vNext =
              pA * (vT - vNext) + (1 - pA) * (vF - vNext) := by
            apply add_right_cancel (c := vNext)
            rw [sub_add_cancel, mul_sub, mul_sub]
            have hvN : pA * vNext + (1 - pA) * vNext = vNext := by
              rw [← right_distrib, add_comm' pA, sub_add_cancel, one_mul']
            have h2 : (pA * vT - pA * vNext) + ((1 - pA) * vF - (1 - pA) * vNext) +
                (pA * vNext + (1 - pA) * vNext) = pA * vT + (1 - pA) * vF := by
              rw [add_add_add_comm, sub_add_cancel, sub_add_cancel]
            rw [hvN] at h2
            exact h2.symm
          rw [← h1, mul_sub]
          apply add_right_cancel (c := Vcyc r)
          rw [sub_add_cancel, hrec]
          let S := (1 - δ) * (if r = 0 then (1 : R) else 0)
          change S + δ * (pA * vT + (1 - pA) * vF) =
            (δ * (pA * vT + (1 - pA) * vF) - δ * vNext) + (S + δ * vNext)
          rw [add_comm' S (δ * vNext), ← add_assoc', sub_add_cancel, add_comm']
        change absVal (((1 - δ) * (if r = 0 then (1 : R) else 0) + δ * (pA * vT + (1 - pA) * vF)) - Vcyc r) ≤
          pow δ (m + 1) * M
        rw [hsub_eq, absVal_mul, absVal_of_nonneg hδ0]
        have hcomb : absVal (pA * (vT - vNext) + (1 - pA) * (vF - vNext)) ≤ pow δ m * M := by
          calc
            _ ≤ absVal (pA * (vT - vNext)) + absVal ((1 - pA) * (vF - vNext)) := absVal_add _ _
            _ = pA * absVal (vT - vNext) + (1 - pA) * absVal (vF - vNext) := by
              rw [absVal_mul, absVal_mul, absVal_of_nonneg hpA.1,
                  absVal_of_nonneg (sub_nonneg.mpr hpA.2)]
            _ ≤ pA * (pow δ m * M) + (1 - pA) * (pow δ m * M) :=
              add_le_add (mul_le_mul_of_nonneg_left hihT hpA.1)
                (mul_le_mul_of_nonneg_left hihF (sub_nonneg.mpr hpA.2))
            _ = pow δ m * M := by rw [← right_distrib, add_comm' pA, sub_add_cancel, one_mul']
        have hstep := mul_le_mul_of_nonneg_left hcomb hδ0
        rw [← mul_assoc', mul_comm' δ (pow δ m), ← pow_succ] at hstep
        exact hstep
    intro h k ha
    apply Classical.byContradiction; intro hne
    have hpos : 0 < absVal (pubContVal G sig δ cyclicStrat i h - Vcyc ((i.val + 3 - k % 3) % 3)) :=
      lt_of_not_le (fun hle => hne (sub_eq_zero.mp (absVal_eq_zero.mp
        (le_antisymm' hle (absVal_nonneg _)))))
    obtain ⟨N, hN⟩ := pow_tendsto_zero hδ0 hδ1 (div_pos hpos hM_pos)
    have hlt := mul_lt_mul_of_pos_right (hN N (Nat.le_refl N)) hM_pos
    rw [mul_div_cancel (ne_of_gt hM_pos)] at hlt
    exact not_le_of_lt hlt (hcontr N h k ha)
  -- Verify one-shot deviations for cyclicStrat
  have hcyc_ppe : IsPPE G sig δ cyclicStrat := by
    apply pub_osdp G sig hδ0 hδ1 hvalid_cyc
    intro i hp q hq0 hq1
    unfold pubOneShotVal; dsimp only
    cases ha : alarmPhase hp with
    | some k =>
      rw [hcyc_some hp k ha, hcyc_val_some i hp k ha,
          hcyc_val_some i (true :: hp) (k + 1) (by simp [alarmPhase, ha]),
          hcyc_val_some i (false :: hp) (k + 1) (by simp [alarmPhase, ha])]
      rw [← right_distrib, add_comm' (expect _ _), sub_add_cancel, one_mul']
      have hstage : expectedPayoff G i (update (pureMixed (cycProf k)) i q) ≤ G.U i (cycProf k) := by
        have := (hcyc_NE k).2 i q hq0 hq1
        unfold expectedPayoff at this; rw [expect_pureMixed] at this; exact this
      let r := (i.val + 3 - k % 3) % 3
      have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
      have hiff : (i.val = k % 3) ↔ (r = 0) := by
        have hi : i.val < 3 := i.isLt; have hk : k % 3 < 3 := Nat.mod_lt k (by decide); unfold r; omega
      have hnext_r : (i.val + 3 - (k + 1) % 3) % 3 = (r + 2) % 3 := by
        have hi : i.val < 3 := i.isLt; unfold r; omega
      rw [hcyc_payoff i k] at hstage
      have hind_eq : (if i.val = k % 3 then (1 : R) else 0) = (if r = 0 then 1 else 0) := by
        by_cases hcond : r = 0
        · simp [hiff.mpr hcond, hcond]
        · have h1 : ¬ i.val = k % 3 := fun hc => hcond (hiff.mp hc); simp [h1, hcond]
      rw [hind_eq] at hstage
      rw [hnext_r, hVcyc_rec r hr_lt]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hstage (le_of_lt (sub_pos.mpr hδ1))) _
    | none =>
      rw [hcyc_none hp ha, hcyc_val_none i hp ha,
          hcyc_val_some i (true :: hp) 0 (by simp [alarmPhase, ha]),
          hcyc_val_none i (false :: hp) (by simp [alarmPhase, ha])]
      let m := update (pureMixed (R := R) (allC 3)) i q
      have hexpU : expectedPayoff G i m = q * 3 + (1 - q) * 4 := by
        unfold expectedPayoff
        rw [expect_split m (G.U i) i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC 3) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC 3) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed]
        have h4 : G.U i (update (allC 3) i .D) = 4 := by
          rw [payoff_dev_C G i, hR_val i, hG_val i]; rfl
        rw [h4, show G.U i (allC 3) = 3 from hR_val i]
      have hexpA : expect m sig.alarmProb = (1 - q) * (1 / 5) := by
        rw [expect_split m sig.alarmProb i]
        have hm_i : m i = q := update_same _ _ _
        have hm1 : update m i 1 = pureMixed (allC 3) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_C, update_allC_C]
        have hm0 : update m i 0 = pureMixed (update (allC 3) i .D) := by
          unfold m; rw [update_overwrite, ← pureMixed_update_D]
        rw [hm_i, hm1, hm0, expect_pureMixed, expect_pureMixed, sig.no_false_alarm,
            sig.single_dev, mul_zero, zero_add']; rfl
      -- Vcyc((i.val + 3 - 0) % 3) ≤ 100/219
      have hV_le : Vcyc ((i.val + 3 - 0 % 3) % 3) ≤ 100 / 219 := by
        unfold Vcyc
        split
        · exact le_refl' _
        · split
          · rw [div_le_iff h219, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt h219)]
            have : (100 : R) = ofNat 70 + ofNat 30 := by change ofNat 100 = ofNat 70 + ofNat 30; rw [← ofNat_add]
            rw [this]; have := add_le_add_left' (ofNat_nonneg (R := R) 30) (ofNat 70); rw [add_zero] at this; exact this
          · rw [div_le_iff h219, div_mul_eq_mul_div, mul_div_cancel_right (ne_of_gt h219)]
            have : (100 : R) = ofNat 49 + ofNat 51 := by change ofNat 100 = ofNat 49 + ofNat 51; rw [← ofNat_add]
            rw [this]; have := add_le_add_left' (ofNat_nonneg (R := R) 51) (ofNat 49); rw [add_zero] at this; exact this
      -- Check one-shot deviation bound: (1-δ)*4 + δ*((4/5)*3 + (1/5)*(100/219)) ≤ 3
      -- Equivalently (1-δ)*1 ≤ δ*(1/5)*(3 - 100/219) = (7/50)*(557/219) = 3899/10950 > 3285/10950 = 3/10!
      have hdev_ok : (1 - δ) * 4 + δ * ((1 - 1 / 5) * 3 + (1 / 5) * (100 / 219)) ≤ 3 := by
        have h4eq : (4 : R) = 3 + 1 := rfl
        rw [h4eq]
        apply (trigger_ineq_iff δ (1 / 5) 3 1 (100 / 219)).mpr
        rw [h1mδ, mul_one]
        change (3 : R) / 10 ≤ (7 / 10) * (1 / 5) * (3 - 100 / 219)
        have h3m : (3 : R) - 100 / 219 = 557 / 219 := by
          apply mul_right_cancel (ne_of_gt h219)
          rw [sub_mul, mul_div_cancel (ne_of_gt h219), mul_div_cancel (ne_of_gt h219)]
          apply add_right_cancel (c := (100 : R)); rw [sub_add_cancel]
          change ofNat 3 * ofNat 219 = ofNat 557 + ofNat 100
          rw [← ofNat_mul, ← ofNat_add]
        rw [h3m]
        apply Classical.byContradiction; intro hnot
        have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_of_not_le hnot) h10) h5) h219
        rw [mul_div_cancel (ne_of_gt h10),
            mul_assoc' ((7 / 10 : R) * (1 / 5)) (557 / 219) 10, mul_comm' (557 / 219 : R) 10,
            ← mul_assoc' ((7 / 10 : R) * (1 / 5)) 10 (557 / 219),
            mul_assoc' (7 / 10 : R) (1 / 5) 10, mul_comm' (1 / 5 : R) 10,
            ← mul_assoc' (7 / 10 : R) 10 (1 / 5), mul_div_cancel (ne_of_gt h10),
            mul_assoc' ((7 : R) * (1 / 5)) (557 / 219) 5, mul_comm' (557 / 219 : R) 5,
            ← mul_assoc' ((7 : R) * (1 / 5)) 5 (557 / 219),
            mul_assoc' (7 : R) (1 / 5) 5, mul_div_cancel (ne_of_gt h5), mul_one,
            mul_assoc' (7 : R) (557 / 219) 219, mul_div_cancel (ne_of_gt h219)] at hlt
        change ofNat 7 * ofNat 557 < ofNat 3 * ofNat 5 * ofNat 219 at hlt
        repeat rw [← ofNat_mul] at hlt
        exact not_le_of_lt hlt (le_of_lt (ofNat_lt_ofNat (by decide)))
      -- Linear combination in q ∈ [0, 1]
      change (1 - δ) * expectedPayoff G i m +
        δ * (expect m sig.alarmProb * Vcyc ((i.val + 3 - 0 % 3) % 3) +
             (1 - expect m sig.alarmProb) * 3) ≤ 3
      rw [hexpU, hexpA]
      have hstep1 :
          (1 - δ) * (q * 3 + (1 - q) * 4) +
          δ * (((1 - q) * (1 / 5)) * Vcyc ((i.val + 3 - 0 % 3) % 3) +
               (1 - (1 - q) * (1 / 5)) * 3) ≤
          (1 - δ) * (q * 3 + (1 - q) * 4) +
          δ * (((1 - q) * (1 / 5)) * (100 / 219) + (1 - (1 - q) * (1 / 5)) * 3) :=
        add_le_add_left' (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hV_le
            (mul_nonneg' (sub_nonneg.mpr hq1) (le_of_lt (div_pos zero_lt_one h5)))) _) hδ0) _
      let V_dev := (1 - δ) * 4 + δ * ((1 - 1 / 5) * 3 + (1 / 5) * (100 / 219))
      have hlin : (1 - δ) * (q * 3 + (1 - q) * 4) +
          δ * (((1 - q) * (1 / 5)) * (100 / 219) + (1 - (1 - q) * (1 / 5)) * 3) =
          q * 3 + (1 - q) * V_dev := by
        have h1m : 1 - (1 - q) * (1 / 5 : R) = q + (1 - q) * (1 - 1 / 5) := by
          rw [mul_sub (1 - q) 1 (1 / 5 : R), mul_one, sub_eq_add_neg (1 - q),
              ← add_assoc' q (1 - q), add_comm' q (1 - q), sub_add_cancel, ← sub_eq_add_neg]
        rw [h1m, right_distrib q, left_distrib' (1 - δ), left_distrib' δ, left_distrib' δ]
        have hqR : (1 - δ) * (q * 3) + δ * (q * 3) = q * 3 := by
          rw [← right_distrib, sub_add_cancel, one_mul']
        have h1q : (1 - δ) * ((1 - q) * 4) = (1 - q) * ((1 - δ) * 4) := by
          rw [← mul_assoc', mul_comm' (1 - δ) (1 - q), mul_assoc']
        have h1q2 : δ * (((1 - q) * (1 / 5)) * (100 / 219)) +
            δ * (((1 - q) * (1 - 1 / 5)) * 3) =
            (1 - q) * (δ * ((1 - 1 / 5) * 3 + (1 / 5) * (100 / 219))) := by
          rw [left_distrib' δ, left_distrib' (1 - q), add_comm' ((1 - q) * (δ * ((1 - 1 / 5) * 3)))]
          congr 1
          · rw [mul_assoc' (1 - q) (1 / 5), ← mul_assoc' δ (1 - q), mul_comm' δ (1 - q),
                mul_assoc' (1 - q) δ]
          · rw [mul_assoc' (1 - q) (1 - 1 / 5), ← mul_assoc' δ (1 - q), mul_comm' δ (1 - q),
                mul_assoc' (1 - q) δ]
        calc
          ((1 - δ) * (q * 3) + (1 - δ) * ((1 - q) * 4)) +
            (δ * (((1 - q) * (1 / 5)) * (100 / 219)) +
             (δ * (q * 3) + δ * (((1 - q) * (1 - 1 / 5)) * 3)))
            = ((1 - δ) * (q * 3) + (1 - δ) * ((1 - q) * 4)) +
              (δ * (q * 3) + (δ * (((1 - q) * (1 / 5)) * (100 / 219)) +
                δ * (((1 - q) * (1 - 1 / 5)) * 3))) := by
              congr 1
              rw [← add_assoc', add_comm' (δ * (((1 - q) * (1 / 5)) * (100 / 219))) (δ * (q * 3)),
                  add_assoc']
          _ = ((1 - δ) * (q * 3) + δ * (q * 3)) +
              ((1 - δ) * ((1 - q) * 4) +
               (δ * (((1 - q) * (1 / 5)) * (100 / 219)) +
                δ * (((1 - q) * (1 - 1 / 5)) * 3))) := add_add_add_comm _ _ _ _
          _ = q * 3 + (1 - q) * V_dev := by rw [hqR, h1q, h1q2, ← left_distrib']
      have hstep2 : q * 3 + (1 - q) * V_dev ≤ 3 := by
        calc
          q * 3 + (1 - q) * V_dev ≤ q * 3 + (1 - q) * 3 :=
            add_le_add_left' (mul_le_mul_of_nonneg_left hdev_ok (sub_nonneg.mpr hq1)) _
          _ = 3 := by rw [← right_distrib, add_comm' q, sub_add_cancel, one_mul']
      exact le_trans' hstep1 (hlin ▸ hstep2)
  have hcyc_onpath : ∀ k, (fun i => cyclicStrat (R := R) i (List.replicate k false)) = pureMixed (allC 3) := by
    intro k
    have hnone : alarmPhase (List.replicate k false) = none := by
      induction k with
      | zero => rfl
      | succ m ih => simp [List.replicate, alarmPhase, ih]
    exact hcyc_none (List.replicate k false) hnone
  exact ⟨hδ0, hδ1, hDne, hC4, hfloor_fails, htrig_not, hcyc_ppe, hcyc_onpath⟩

end HarsherPunishment
end Tragedy
