module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Core Box-Ball Configurations, Polarities, and Carrier Dynamics

Defines half-line box-ball configurations (`BBSConfig`), finite-ball predicates
(`BBSConfig.HasFiniteBalls`), seat polarities (`SeatPolarity`), unified capacity-`ℓ` carrier
loads (`carrierLoad`), and box-ball evolution (`bbsStep`) together with local conservation.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Canonical Configuration and Polarity Types -/

/-- Half-line box-ball configuration $\eta \in \Omega = \{0, 1\}^{\mathbb{N}}$, modeled as
`ℕ → Bool` where `η x` for `x ≥ 1` records whether site `x` contains a ball (`true`) or an empty
box (`false`), and site `0` is unused by all carrier and evolution recurrences. -/
abbrev BBSConfig : Type := ℕ → Bool

/-- Non-vacuity instance: the space of half-line box-ball configurations has at least two distinct
elements. -/
instance instNontrivialBBSConfig : Nontrivial BBSConfig :=
  ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 1)⟩

/-- The set of positive lattice sites occupied by balls in a configuration `η`. -/
def BBSConfig.ballSupport (η : BBSConfig) : Set ℕ :=
  {x : ℕ | 1 ≤ x ∧ η x = true}

theorem BBSConfig.ballSupport_def (η : BBSConfig) :
    η.ballSupport = {x : ℕ | 1 ≤ x ∧ η x = true} := rfl

@[simp, grind =]
theorem BBSConfig.mem_ballSupport {η : BBSConfig} {x : ℕ} :
    x ∈ η.ballSupport ↔ 1 ≤ x ∧ η x = true := Iff.rfl

/-- Site `0` never belongs to the positive ball support `η.ballSupport`. -/
theorem BBSConfig.zero_notMem_ballSupport (η : BBSConfig) : 0 ∉ η.ballSupport := by simp

/-- Predicate characterizing $\Omega_{<\infty}$: the configuration `η` contains only finitely many
balls on positive lattice sites. -/
def BBSConfig.HasFiniteBalls (η : BBSConfig) : Prop :=
  η.ballSupport.Finite

theorem BBSConfig.hasFiniteBalls_def (η : BBSConfig) :
    η.HasFiniteBalls = η.ballSupport.Finite := rfl

@[simp, grind =]
theorem BBSConfig.hasFiniteBalls_iff {η : BBSConfig} :
    η.HasFiniteBalls ↔ η.ballSupport.Finite := Iff.rfl

/-- A configuration has finitely many balls on `{1, 2, ...}` if and only if all sites strictly to
the right of some finite cutoff `X` are vacant. -/
theorem BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false {η : BBSConfig} :
    η.HasFiniteBalls ↔ ∃ X : ℕ, ∀ x, X < x → η x = false := by
  rw [BBSConfig.hasFiniteBalls_iff]
  constructor
  · intro hfin
    refine ⟨hfin.toFinset.sup id, fun x hx ↦ ?_⟩
    cases hη : η x with
    | false => rfl
    | true =>
      have hx1 : 1 ≤ x := by omega
      have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hx1, hη⟩
      have hle : x ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
  · rintro ⟨X, hX⟩
    refine (Finset.Icc 1 X).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hx.1, ?_⟩
    by_contra hgt
    exact Bool.false_ne_true ((hX x (by omega)).symm.trans hx.2)

/-- Total number of balls $\sum_{x \ge 1} \eta(x)$ in a finite-ball configuration
$\eta \in \Omega_{<\infty}$. -/
noncomputable def BBSConfig.totalBalls (η : BBSConfig) (h : η.HasFiniteBalls) : ℕ :=
  h.toFinset.card

theorem BBSConfig.totalBalls_def (η : BBSConfig) (h : η.HasFiniteBalls) :
    η.totalBalls h = h.toFinset.card := rfl

/-- When all sites strictly beyond `X` are vacant, `totalBalls` equals the finite sum
$\sum_{x=1}^X \eta(x)$. -/
theorem BBSConfig.totalBalls_eq_sum_Icc {η : BBSConfig} (h : η.HasFiniteBalls) {X : ℕ}
    (hX : ∀ x, X < x → η x = false) :
    η.totalBalls h = ∑ x ∈ Finset.Icc 1 X, (η x).toNat := by
  rw [BBSConfig.totalBalls_def]
  have hfin : η.ballSupport.Finite := h
  have hsub : hfin.toFinset = (Finset.Icc 1 X).filter (fun x ↦ η x = true) := by
    ext x
    rw [Set.Finite.mem_toFinset, BBSConfig.mem_ballSupport, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hx1, hη⟩ ↦ ⟨⟨hx1, ?_⟩, hη⟩, fun ⟨⟨hx1, _⟩, hη⟩ ↦ ⟨hx1, hη⟩⟩
    by_contra hgt
    exact Bool.false_ne_true ((hX x (by omega)).symm.trans hη)
  change hfin.toFinset.card = _
  rw [hsub, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases η x <;> simp

/-- Right-shift operator $R : \Omega \to \Omega$ shifting positive lattice occupations one step to
the right with `(R η)(1) = false` (and normalized `(R η)(0) = false`). -/
def BBSConfig.rightShift (η : BBSConfig) : BBSConfig
  | 0 => false
  | 1 => false
  | x + 2 => η (x + 1)

theorem BBSConfig.rightShift_def (η : BBSConfig) :
    η.rightShift = fun x ↦ match x with | 0 => false | 1 => false | y + 2 => η (y + 1) := rfl

@[simp, grind =] theorem BBSConfig.rightShift_zero (η : BBSConfig) : η.rightShift 0 = false := rfl
@[simp, grind =] theorem BBSConfig.rightShift_one (η : BBSConfig) : η.rightShift 1 = false := rfl
@[simp, grind =]
theorem BBSConfig.rightShift_add_two (η : BBSConfig) (x : ℕ) :
    η.rightShift (x + 2) = η (x + 1) := rfl

/-- For every positive site `x ≥ 1`, `(R η)(x + 1) = η(x)`. -/
theorem BBSConfig.rightShift_succ_of_pos (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) :
    η.rightShift (x + 1) = η x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx; rfl

/-- Polarity $\sigma \in \{\uparrow, \downarrow\}$ distinguishing ball pickups (`up`, $\uparrow$)
from ball drop-offs (`down`, $\downarrow$) at numbered carrier seats. -/
inductive SeatPolarity : Type
  /-- Pickup polarity $\uparrow$: a ball enters a carrier seat. -/
  | up
  /-- Drop-off polarity $\downarrow$: a ball leaves a carrier seat. -/
  | down
  deriving DecidableEq, Repr

/-- Finite enumeration of the two seat polarities. -/
instance instFintypeSeatPolarity : Fintype SeatPolarity where
  elems := {.up, .down}
  complete σ := by cases σ <;> simp

/-- Involution $\check{\sigma}$ exchanging pickup (`up`) and drop-off (`down`) polarities. -/
def SeatPolarity.flip : SeatPolarity → SeatPolarity
  | .up => .down
  | .down => .up

theorem SeatPolarity.flip_def (σ : SeatPolarity) :
    σ.flip = match σ with | .up => .down | .down => .up := rfl

@[simp, grind =] theorem SeatPolarity.flip_up : SeatPolarity.up.flip = .down := rfl
@[simp, grind =] theorem SeatPolarity.flip_down : SeatPolarity.down.flip = .up := rfl
@[simp, grind =]
theorem SeatPolarity.flip_flip (σ : SeatPolarity) : σ.flip.flip = σ := by cases σ <;> rfl

/-- Summation over `SeatPolarity` expands into `.up` plus `.down`. -/
theorem sum_seatPolarity {M : Type*} [AddCommMonoid M] (f : SeatPolarity → M) :
    ∑ σ : SeatPolarity, f σ = f .up + f .down := by
  change ∑ σ ∈ ({SeatPolarity.up, SeatPolarity.down} : Finset SeatPolarity), f σ = f .up + f .down
  simp

/-! ### 2. Unified Capacity-`ℓ` Carrier `carrierLoad` and BBS Evolution `bbsStep` -/

/-- Unified capacity-$\ell$ carrier load $W_\ell(x)$ ($\ell \in \mathbb{N} \cup \{\infty\}$ via
`ℕ∞`), recording the number of balls held by the carrier after visiting site `x`. -/
def carrierLoad (ℓ : ℕ∞) (η : BBSConfig) : ℕ → ℕ
  | 0 => 0
  | x + 1 =>
    if η (x + 1) then
      if (carrierLoad ℓ η x : ℕ∞) < ℓ then carrierLoad ℓ η x + 1 else carrierLoad ℓ η x
    else
      carrierLoad ℓ η x - min 1 (carrierLoad ℓ η x)

theorem carrierLoad_def (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    carrierLoad ℓ η x =
      match x with
      | 0 => 0
      | y + 1 =>
        if η (y + 1) then
          if (carrierLoad ℓ η y : ℕ∞) < ℓ then carrierLoad ℓ η y + 1 else carrierLoad ℓ η y
        else
          carrierLoad ℓ η y - min 1 (carrierLoad ℓ η y) := by cases x <;> rfl

@[simp, grind =] theorem carrierLoad_zero (ℓ : ℕ∞) (η : BBSConfig) : carrierLoad ℓ η 0 = 0 := rfl

@[simp, grind =]
theorem carrierLoad_succ (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    carrierLoad ℓ η (x + 1) =
      if η (x + 1) then
        if (carrierLoad ℓ η x : ℕ∞) < ℓ then carrierLoad ℓ η x + 1 else carrierLoad ℓ η x
      else
        carrierLoad ℓ η x - min 1 (carrierLoad ℓ η x) := rfl

/-- A capacity-$0$ carrier never transports any balls. -/
@[simp, grind =]
theorem carrierLoad_zero_cap (η : BBSConfig) (x : ℕ) : carrierLoad 0 η x = 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hnotlt : ¬ (((0 : ℕ) : ℕ∞) < 0) := by
      rw [← ENat.natCast_zero, ENat.natCast_lt_natCast]; omega
    rw [carrierLoad_succ, ih]; cases η (x + 1) <;> simp [hnotlt]

/-- A finite-capacity carrier with capacity `l` holds at most `l` balls at every site. -/
theorem carrierLoad_coe_le (l : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad (l : ℕ∞) η x ≤ l := by
  induction x with
  | zero => exact Nat.zero_le l
  | succ x ih =>
    rw [carrierLoad_succ]
    split_ifs with hη hlt
    · rw [ENat.natCast_lt_natCast] at hlt; omega
    · exact ih
    · omega

/-- At site `x`, the carrier load never exceeds `x`. -/
theorem carrierLoad_le_pos (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    carrierLoad ℓ η x ≤ x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [carrierLoad_succ]; split_ifs <;> omega

/-- Exact finite-capacity carrier recurrence $W_\ell(x) = W_\ell(x-1) +
\min\{\eta(x), \ell - W_\ell(x-1)\} - \min\{1 - \eta(x), W_\ell(x-1)\}$. -/
theorem carrierLoad_coe_succ_eq_min (l : ℕ) (η : BBSConfig) (x : ℕ) :
    carrierLoad (l : ℕ∞) η (x + 1) =
      carrierLoad (l : ℕ∞) η x + min (η (x + 1)).toNat (l - carrierLoad (l : ℕ∞) η x) -
        min (1 - (η (x + 1)).toNat) (carrierLoad (l : ℕ∞) η x) := by
  have hle := carrierLoad_coe_le l η x
  rw [carrierLoad_succ]
  cases hη : η (x + 1)
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, ENat.natCast_lt_natCast]; split_ifs <;> omega

/-- Infinite-capacity (`ℓ = ⊤`) carrier recurrence: picks up every ball encountered and drops one
ball at every non-empty carrier visit to an empty box. -/
@[grind =]
theorem carrierLoad_top_succ (η : BBSConfig) (x : ℕ) :
    carrierLoad ⊤ η (x + 1) =
      if η (x + 1) then carrierLoad ⊤ η x + 1
      else carrierLoad ⊤ η x - min 1 (carrierLoad ⊤ η x) := by simp

/-- Infinite-capacity carrier recurrence in `min`/subtraction form at $\ell = \infty$. -/
theorem carrierLoad_top_succ_eq_min (η : BBSConfig) (x : ℕ) :
    carrierLoad ⊤ η (x + 1) =
      carrierLoad ⊤ η x + (η (x + 1)).toNat -
        min (1 - (η (x + 1)).toNat) (carrierLoad ⊤ η x) := by
  rw [carrierLoad_top_succ]; cases η (x + 1) <;> simp

/-- Stabilization in capacity: for `x ≤ l`, capacity `l` coincides with infinite capacity `⊤`. -/
theorem carrierLoad_coe_eq_top_of_le {l x : ℕ} (η : BBSConfig) (hx : x ≤ l) :
    carrierLoad (l : ℕ∞) η x = carrierLoad ⊤ η x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have ih' := ih (by omega)
    have hbd : carrierLoad ⊤ η x ≤ x := carrierLoad_le_pos ⊤ η x
    have hlt : (carrierLoad ⊤ η x : ℕ∞) < (l : ℕ∞) := by
      rw [ENat.natCast_lt_natCast]; omega
    rw [carrierLoad_succ, carrierLoad_top_succ, ih']
    cases η (x + 1) <;> simp [hlt]

/-- Monotonicity of the carrier load with respect to capacity $\ell_1 \le \ell_2$. -/
theorem carrierLoad_mono_cap {ℓ₁ ℓ₂ : ℕ∞} (hℓ : ℓ₁ ≤ ℓ₂) (η : BBSConfig) (x : ℕ) :
    carrierLoad ℓ₁ η x ≤ carrierLoad ℓ₂ η x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [carrierLoad_succ, carrierLoad_succ]
    cases η (x + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      split_ifs with h1 h2
      · omega
      · have hlt2 : (carrierLoad ℓ₁ η x : ℕ∞) < ℓ₂ := lt_of_lt_of_le h1 hℓ
        have hge : ℓ₂ ≤ (carrierLoad ℓ₂ η x : ℕ∞) := le_of_not_gt h2
        have hstrict := lt_of_lt_of_le hlt2 hge
        rw [ENat.natCast_lt_natCast] at hstrict; omega
      · omega
      · exact ih

/-- Bounded unit step in capacity: increasing finite capacity from `k - 1` to `k` increases the
carrier load by at most `1`. -/
theorem carrierLoad_coe_le_pred_add_one {k : ℕ} (hk : 1 ≤ k) (η : BBSConfig) (x : ℕ) :
    carrierLoad (k : ℕ∞) η x ≤ carrierLoad ((k - 1 : ℕ) : ℕ∞) η x + 1 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [carrierLoad_succ, carrierLoad_succ]
    cases η (x + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, ENat.natCast_lt_natCast]; split_ifs <;> omega

/-- Capacity-$1$ carrier load at site `x + 1` equals `(η (x + 1)).toNat`. -/
@[grind =]
theorem carrierLoad_one_succ (η : BBSConfig) (x : ℕ) :
    carrierLoad 1 η (x + 1) = (η (x + 1)).toNat := by
  rw [← ENat.natCast_one]
  have hle : carrierLoad ((1 : ℕ) : ℕ∞) η x ≤ 1 := carrierLoad_coe_le 1 η x
  rw [carrierLoad_succ]
  cases η (x + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]; omega
  · simp only [↓reduceIte, Bool.toNat_true, ENat.natCast_lt_natCast]; split_ifs <;> omega

/-- One-step time evolution $T_\ell : \Omega \to \Omega$ of the capacity-$\ell$ box-ball system
$\mathrm{BBS}(\ell)$ (with normalized $(T_\ell \eta)(0) = \mathrm{false}$). -/
def bbsStep (ℓ : ℕ∞) (η : BBSConfig) : BBSConfig
  | 0 => false
  | x + 1 =>
    if η (x + 1) then decide (ℓ ≤ (carrierLoad ℓ η x : ℕ∞))
    else decide (0 < carrierLoad ℓ η x)

theorem bbsStep_def (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    bbsStep ℓ η x =
      match x with
      | 0 => false
      | y + 1 =>
        if η (y + 1) then decide (ℓ ≤ (carrierLoad ℓ η y : ℕ∞))
        else decide (0 < carrierLoad ℓ η y) := by cases x <;> rfl

@[simp, grind =] theorem bbsStep_zero (ℓ : ℕ∞) (η : BBSConfig) : bbsStep ℓ η 0 = false := rfl

@[simp, grind =]
theorem bbsStep_succ (ℓ : ℕ∞) (η : BBSConfig) (x : ℕ) :
    bbsStep ℓ η (x + 1) =
      if η (x + 1) then decide (ℓ ≤ (carrierLoad ℓ η x : ℕ∞))
      else decide (0 < carrierLoad ℓ η x) := rfl

/-- Exact integer local conservation law $(T_\ell \eta)(x) + W_\ell(x) = \eta(x) + W_\ell(x - 1)$
for all $\ell \in \mathbb{N} \cup \{\infty\}$ and $x \ge 1$. -/
theorem bbsStep_add_carrierLoad_eq (ℓ : ℕ∞) (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) :
    ((bbsStep ℓ η x).toNat : ℤ) + (carrierLoad ℓ η x : ℤ) =
      ((η x).toNat : ℤ) + (carrierLoad ℓ η (x - 1) : ℤ) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simp only [Nat.add_sub_cancel, bbsStep_succ, carrierLoad_succ]
  cases η (y + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, zero_add]
    by_cases hpos : 0 < carrierLoad ℓ η y
    · simp only [decide_eq_true hpos, Bool.toNat_true, Nat.cast_one]; omega
    · simp only [decide_eq_false hpos, Bool.toNat_false, Nat.cast_zero, zero_add]; omega
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
    by_cases hlt : (carrierLoad ℓ η y : ℕ∞) < ℓ
    · have hnotle : ¬ ℓ ≤ (carrierLoad ℓ η y : ℕ∞) := not_le_of_gt hlt
      simp only [hlt, ↓reduceIte, decide_eq_false hnotle, Bool.toNat_false, Nat.cast_zero, zero_add,
        Nat.cast_add, Nat.cast_one]
      omega
    · have hle : ℓ ≤ (carrierLoad ℓ η y : ℕ∞) := le_of_not_gt hlt
      simp [hlt, decide_eq_true hle]

/-- Infinite-capacity (`ℓ = ⊤`) BBS evolution: balls at site `x + 1` always become empty (`false`),
while empty boxes become occupied iff the carrier arriving from `x` is non-empty. -/
@[grind =]
theorem bbsStep_top_succ (η : BBSConfig) (x : ℕ) :
    bbsStep ⊤ η (x + 1) = (!η (x + 1) && decide (0 < carrierLoad ⊤ η x)) := by
  rw [bbsStep_succ]
  have hnotle : ¬ (⊤ : ℕ∞) ≤ (carrierLoad ⊤ η x : ℕ∞) :=
    not_le_of_gt (ENat.natCast_lt_top _)
  cases η (x + 1) <;> simp [hnotle]

/-- At capacity `0`, positive sites are unchanged under `bbsStep 0`. -/
theorem bbsStep_zero_cap (η : BBSConfig) {x : ℕ} (hx : 1 ≤ x) :
    bbsStep 0 η x = η x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hle : (0 : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by simp [ENat.natCast_zero]
  rw [bbsStep_succ, carrierLoad_zero_cap]
  cases η (y + 1) <;> simp [hle]

/-- Capacity-$1$ BBS evolution equals the right-shift operator $R$. -/
@[simp, grind =]
theorem bbsStep_one_eq_rightShift (η : BBSConfig) :
    bbsStep 1 η = η.rightShift := by
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero =>
      have hnotle : ¬ ((1 : ℕ∞) ≤ ((0 : ℕ) : ℕ∞)) := by
        rw [← ENat.natCast_one, ENat.natCast_le_natCast]; omega
      rw [bbsStep_succ, carrierLoad_zero]
      cases η 1 <;> simp [hnotle]
    | succ x =>
      rw [BBSConfig.rightShift_add_two, bbsStep_succ, carrierLoad_one_succ, ← ENat.natCast_one]
      cases hprev : η (x + 1) <;> cases hcur : η (x + 2) <;>
        simp [ENat.natCast_le_natCast]


end Papers.arxiv_2301_00132
