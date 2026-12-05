module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Generalizing the
   Concept of Bounded Variation", arXiv:2306.03113 (v1), https://arxiv.org/abs/2306.03113.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.03113/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.OrderClosed

/-!
# Section 4: $d$-Periodically Increasing Functions and $d$-Bounded Variation

Formalization of Section 4 of Angshuman R. Goswami, *Generalizing the Concept of Bounded Variation*
(`arXiv:2306.03113v1`), covering:

- `IsDPeriodicallyIncreasingOn` and its structural closures (monotone functions, convex cone,
  nonnegative powers, and pointwise limits).
- `DPartition`, `dVarSum`, `eDVariationOn`, `HasFiniteDVariationOn`, `dTotalVar`, and `dVarFun`.
- Boundedness vs. $d$-bounded variation, the repaired localized pointwise bound on
  `insert a (insert b (Set.Icc (a + d) (b - d)))`, and the unbounded counterexample on `[0, 2]`.
- `prp_223` ($d$-periodic monotonicity of `dVarFun`), `prp_113` (superadditivity of `dTotalVar`
  on `[a + d, b - d]`), and `prp_11` ($d$-variation of $d$-periodically increasing functions).
- `thm_2222_converse` (proven directly without the false boundedness claim),
  `thm_2222_forward_repaired` (decomposition of bounded functions as `g - h` with `g` monotone
  and `h` $d$-periodically increasing), and counterexamples showing both that unbounded
  $d$-bounded-variation functions fail to decompose and that `dWFun` need not be monotone even
  for bounded functions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_03113

open Filter Set
open scoped ENNReal Topology

/-! ### $d$-periodically increasing functions and structural closures -/

/-- A function `f : ℝ → ℝ` is $d$-periodically increasing on `s : Set ℝ` if `f x ≤ f y` whenever
`x, y ∈ s` satisfy `d ≤ y - x`. -/
def IsDPeriodicallyIncreasingOn (d : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → d ≤ y - x → f x ≤ f y

/-- Definitional equality for `IsDPeriodicallyIncreasingOn`. -/
theorem isDPeriodicallyIncreasingOn_def (d : ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    IsDPeriodicallyIncreasingOn d s f =
      (∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → d ≤ y - x → f x ≤ f y) := by rfl

/-- Characterization of `IsDPeriodicallyIncreasingOn`. -/
@[simp, grind =]
theorem isDPeriodicallyIncreasingOn_iff {d : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsDPeriodicallyIncreasingOn d s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → d ≤ y - x → f x ≤ f y := by rfl

/-- Subset monotonicity of `IsDPeriodicallyIncreasingOn`. -/
theorem IsDPeriodicallyIncreasingOn.mono {d : ℝ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsDPeriodicallyIncreasingOn d t f) (hst : s ⊆ t) :
    IsDPeriodicallyIncreasingOn d s f :=
  fun _ hx _ hy hxy ↦ hf (hst hx) (hst hy) hxy

/-- Every monotone function on `s` is $d$-periodically increasing on `s` for `0 ≤ d`. -/
theorem MonotoneOn.isDPeriodicallyIncreasingOn {d : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f s) (hd : 0 ≤ d) : IsDPeriodicallyIncreasingOn d s f :=
  fun _ hx _ hy hxy ↦ hf hx hy (by linarith)

/-- The zero function is $d$-periodically increasing on any set. -/
theorem isDPeriodicallyIncreasingOn_zero (d : ℝ) (s : Set ℝ) :
    IsDPeriodicallyIncreasingOn d s (0 : ℝ → ℝ) :=
  fun _ _ _ _ _ ↦ le_rfl

/-- Any constant function is $d$-periodically increasing on any set. -/
theorem isDPeriodicallyIncreasingOn_const (d : ℝ) (s : Set ℝ) (c : ℝ) :
    IsDPeriodicallyIncreasingOn d s (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ le_rfl

/-- Sums of $d$-periodically increasing functions are $d$-periodically increasing. -/
theorem IsDPeriodicallyIncreasingOn.add {d : ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsDPeriodicallyIncreasingOn d s f) (hg : IsDPeriodicallyIncreasingOn d s g) :
    IsDPeriodicallyIncreasingOn d s (f + g) :=
  fun _ hx _ hy hxy ↦ add_le_add (hf hx hy hxy) (hg hx hy hxy)

/-- Nonnegative scalar multiples of $d$-periodically increasing functions are $d$-periodically
increasing. -/
theorem IsDPeriodicallyIncreasingOn.smul_of_nonneg {d : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsDPeriodicallyIncreasingOn d s f) {c : ℝ} (hc : 0 ≤ c) :
    IsDPeriodicallyIncreasingOn d s (c • f) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hf hx hy hxy) hc

/-- Nonnegative powers of nonnegative $d$-periodically increasing functions are $d$-periodically
increasing. -/
theorem IsDPeriodicallyIncreasingOn.rpow {d : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsDPeriodicallyIncreasingOn d s f) (hnn : ∀ x ∈ s, 0 ≤ f x)
    {r : ℝ} (hr : 0 ≤ r) : IsDPeriodicallyIncreasingOn d s (fun x ↦ f x ^ r) :=
  fun x hx _ hy hxy ↦ Real.rpow_le_rpow (hnn x hx) (hf hx hy hxy) hr

/-- Pointwise limits of $d$-periodically increasing functions are $d$-periodically increasing. -/
theorem isDPeriodicallyIncreasingOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ℝ} {s : Set ℝ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ n in l, IsDPeriodicallyIncreasingOn d s (F n))
    (htend : ∀ x ∈ s, Tendsto (fun n ↦ F n x) l (𝓝 (f x))) :
    IsDPeriodicallyIncreasingOn d s f := fun _ hx _ hy hxy ↦
  le_of_tendsto_of_tendsto (htend _ hx) (htend _ hy) (hF.mono fun _ hn ↦ hn hx hy hxy)

/-! ### $d$-admissible partitions and $d$-variation -/

/-- A $d$-admissible partition of `[a, b]` with consecutive steps at least `d`. -/
structure DPartition (d a b : ℝ) where
  /-- Number of interior partition points (`n + 2` total points, `n + 1` steps). -/
  n : ℕ
  /-- Partition points from `a` to `b`. -/
  pts : Fin (n + 2) → ℝ
  /-- Each consecutive step has length at least `d`. -/
  step_ge : ∀ i : Fin (n + 1), d ≤ pts i.succ - pts i.castSucc
  /-- Left endpoint equals `a`. -/
  fst_eq : pts 0 = a
  /-- Right endpoint equals `b`. -/
  last_eq : pts (Fin.last (n + 1)) = b

namespace DPartition

@[simp, grind =]
theorem pts_zero {d a b : ℝ} (P : DPartition d a b) : P.pts 0 = a := P.fst_eq

@[simp, grind =]
theorem pts_last {d a b : ℝ} (P : DPartition d a b) :
    P.pts (Fin.last (P.n + 1)) = b := P.last_eq

/-- The two-point $d$-admissible partition `{a, b}` when `d ≤ b - a`. -/
def pair {d a b : ℝ} (hab : d ≤ b - a) : DPartition d a b where
  n := 0
  pts := fun i ↦ if i = 0 then a else b
  step_ge := fun i ↦ by fin_cases i; simpa using hab
  fst_eq := by simp
  last_eq := by simp

@[simp, grind =]
theorem pair_n {d a b : ℝ} (hab : d ≤ b - a) : (pair hab).n = 0 := by rfl

@[grind =]
theorem pair_pts_zero {d a b : ℝ} (hab : d ≤ b - a) : (pair hab).pts 0 = a := by rfl

@[simp, grind =]
theorem pair_pts_one {d a b : ℝ} (hab : d ≤ b - a) : (pair hab).pts 1 = b := by rfl

/-- The three-point $d$-admissible partition `{a, c, b}` when `d ≤ c - a` and `d ≤ b - c`. -/
def triple {d a c b : ℝ} (hac : d ≤ c - a) (hcb : d ≤ b - c) : DPartition d a b where
  n := 1
  pts := fun i ↦ if i = 0 then a else if i = 1 then c else b
  step_ge := fun i ↦ by
    fin_cases i
    · simpa using hac
    · simpa using hcb
  fst_eq := by simp
  last_eq := by simp

@[simp, grind =]
theorem triple_n {d a c b : ℝ} (hac : d ≤ c - a) (hcb : d ≤ b - c) :
    (triple hac hcb).n = 1 := by rfl

/-- Concatenation of a $d$-admissible partition of `[a, c]` and one of `[c, b]`. -/
def append {d a c b : ℝ} (P₁ : DPartition d a c) (P₂ : DPartition d c b) :
    DPartition d a b where
  n := P₁.n + P₂.n + 1
  pts := fun i ↦
    if _ : i.val ≤ P₁.n + 1 then P₁.pts ⟨i.val, by omega⟩
    else P₂.pts ⟨i.val - (P₁.n + 1), by omega⟩
  step_ge := fun i ↦ by
    by_cases hi : i.val ≤ P₁.n
    · have h1 : (i.castSucc : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by
        simpa using Nat.le_succ_of_le hi
      have h2 : (i.succ : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by
        simpa using Nat.succ_le_succ hi
      simp only [h1, h2, ↓reduceDIte]
      exact P₁.step_ge ⟨i.val, Nat.lt_succ_of_le hi⟩
    · by_cases hi1 : i.val = P₁.n + 1
      · have h1 : (i.castSucc : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by simp [hi1]
        have h2 : ¬ (i.succ : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by simp [hi1]
        simp only [h1, h2, ↓reduceDIte]
        have hleft : P₁.pts ⟨(i.castSucc : Fin (P₁.n + P₂.n + 3)).val, by omega⟩ = c := by
          have hidx1 : (⟨(i.castSucc : Fin (P₁.n + P₂.n + 3)).val, by omega⟩ :
              Fin (P₁.n + 2)) = Fin.last (P₁.n + 1) := Fin.ext (by simp [hi1])
          rw [hidx1, P₁.last_eq]
        have hright : P₂.pts ⟨(i.succ : Fin (P₁.n + P₂.n + 3)).val - (P₁.n + 1), by omega⟩ =
            P₂.pts (0 : Fin (P₂.n + 1)).succ := by
          congr 1; exact Fin.ext (by simp [hi1])
        calc
          d ≤ P₂.pts (0 : Fin (P₂.n + 1)).succ - P₂.pts 0 := P₂.step_ge 0
          _ = P₂.pts ⟨(i.succ : Fin (P₁.n + P₂.n + 3)).val - (P₁.n + 1), by omega⟩ -
                P₁.pts ⟨(i.castSucc : Fin (P₁.n + P₂.n + 3)).val, by omega⟩ := by
              rw [P₂.fst_eq, hleft, hright]
      · have h1 : ¬ (i.castSucc : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by simp; omega
        have h2 : ¬ (i.succ : Fin (P₁.n + P₂.n + 3)).val ≤ P₁.n + 1 := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hidx1 : (⟨(i.castSucc : Fin (P₁.n + P₂.n + 3)).val - (P₁.n + 1), by omega⟩ :
            Fin (P₂.n + 2)) = (⟨i.val - (P₁.n + 1), by omega⟩ : Fin (P₂.n + 1)).castSucc :=
          Fin.ext (by simp)
        have hidx2 : (⟨(i.succ : Fin (P₁.n + P₂.n + 3)).val - (P₁.n + 1), by omega⟩ :
            Fin (P₂.n + 2)) = (⟨i.val - (P₁.n + 1), by omega⟩ : Fin (P₂.n + 1)).succ :=
          Fin.ext (by simp; omega)
        rw [hidx1, hidx2]
        exact P₂.step_ge ⟨i.val - (P₁.n + 1), by omega⟩
  fst_eq := by simp [P₁.fst_eq]
  last_eq := by
    have hnot : ¬ P₁.n + P₂.n + 2 ≤ P₁.n + 1 := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨P₁.n + P₂.n + 2 - (P₁.n + 1), by omega⟩ : Fin (P₂.n + 2)) =
        Fin.last (P₂.n + 1) := Fin.ext (by simp; omega)
    rw [hidx, P₂.last_eq]

private lemma append_pts_of_le {d a c b : ℝ} (P₁ : DPartition d a c) (P₂ : DPartition d c b)
    (i : Fin ((P₁.append P₂).n + 2)) (hi : i.val ≤ P₁.n + 1) :
    (P₁.append P₂).pts i = P₁.pts ⟨i.val, by omega⟩ := by
  simp [append, hi]

private lemma append_pts_of_gt {d a c b : ℝ} (P₁ : DPartition d a c) (P₂ : DPartition d c b)
    (i : Fin ((P₁.append P₂).n + 2)) (hi : ¬ i.val ≤ P₁.n + 1) :
    (P₁.append P₂).pts i = P₂.pts ⟨i.val - (P₁.n + 1), by
      have : i.val < (P₁.append P₂).n + 2 := i.isLt
      have : (P₁.append P₂).n = P₁.n + P₂.n + 1 := rfl
      omega⟩ := by
  simp [append, hi]

private theorem mul_step_le_sub_aux {d a b : ℝ} (P : DPartition d a b) :
    ∀ k i : ℕ, ∀ hik : i + k < P.n + 2,
      (k : ℝ) * d ≤ P.pts ⟨i + k, hik⟩ - P.pts ⟨i, by omega⟩ := by
  intro k
  induction k with
  | zero => intro i hik; simp
  | succ k ih =>
      intro i hik
      have hik' : i + k < P.n + 2 := by omega
      have h1 := ih i hik'
      have h2 := P.step_ge ⟨i + k, by omega⟩
      have heq1 : (⟨i + k, by omega⟩ : Fin (P.n + 1)).castSucc = ⟨i + k, hik'⟩ := rfl
      have heq2 : (⟨i + k, by omega⟩ : Fin (P.n + 1)).succ = ⟨i + k + 1, hik⟩ := rfl
      have heq3 : (⟨i + (k + 1), hik⟩ : Fin (P.n + 2)) = ⟨i + k + 1, hik⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h2
      rw [heq3]
      push_cast
      linarith

/-- Telescoping lower bound on `P.pts j - P.pts i` for `i ≤ j`. -/
theorem mul_step_le_sub {d a b : ℝ} (P : DPartition d a b) {i j : Fin (P.n + 2)}
    (hij : i ≤ j) : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * d ≤ P.pts j - P.pts i := by
  have hlt : i.val + (j.val - i.val) < P.n + 2 := by
    have := j.isLt
    omega
  have h := mul_step_le_sub_aux P (j.val - i.val) i.val hlt
  have hi : (⟨i.val, by omega⟩ : Fin (P.n + 2)) = i := Fin.ext rfl
  have hj : (⟨i.val + (j.val - i.val), hlt⟩ : Fin (P.n + 2)) = j := Fin.ext (by dsimp; omega)
  rwa [hi, hj] at h

/-- Total step lower bound `(P.n + 1) * d ≤ b - a`. -/
theorem nat_add_one_mul_le {d a b : ℝ} (P : DPartition d a b) :
    ((P.n + 1 : ℕ) : ℝ) * d ≤ b - a := by
  have h := P.mul_step_le_sub (i := 0) (j := Fin.last (P.n + 1)) (Fin.zero_le _)
  simpa [P.fst_eq, P.last_eq] using h

/-- For `0 ≤ d`, `Nonempty (DPartition d a b)` is equivalent to `d ≤ b - a`. -/
theorem nonempty_iff {d a b : ℝ} (hd : 0 ≤ d) :
    Nonempty (DPartition d a b) ↔ d ≤ b - a := by
  constructor
  · rintro ⟨P⟩
    have h1 : (1 : ℝ) ≤ ((P.n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos P.n
    calc
      d = 1 * d := (one_mul d).symm
      _ ≤ ((P.n + 1 : ℕ) : ℝ) * d := mul_le_mul_of_nonneg_right h1 hd
      _ ≤ b - a := P.nat_add_one_mul_le
  · exact fun hab ↦ ⟨pair hab⟩

/-- For `0 < d`, partition points are strictly increasing. -/
theorem strictMono {d a b : ℝ} (hd : 0 < d) (P : DPartition d a b) : StrictMono P.pts := by
  intro i j hij
  have h := P.mul_step_le_sub hij.le
  have hpos : (1 : ℝ) ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hij
  have : d ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * d := by nlinarith
  linarith

/-- For `0 < d`, every partition point lies in `Set.Icc a b`. -/
theorem mem_Icc {d a b : ℝ} (hd : 0 < d) (P : DPartition d a b) (i : Fin (P.n + 2)) :
    P.pts i ∈ Set.Icc a b := by
  have hm := (P.strictMono hd).monotone
  exact ⟨by simpa [P.fst_eq] using hm (Fin.zero_le i),
    by simpa [P.last_eq] using hm (Fin.le_last i)⟩

end DPartition

/-- The $d$-variation sum of `f` over a $d$-admissible partition `P`. -/
def dVarSum (f : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) : ℝ :=
  ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)|

/-- Definitional equality for `dVarSum`. -/
theorem dVarSum_def (f : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) :
    dVarSum f P = ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| := by rfl

/-- `dVarSum` is always nonnegative. -/
theorem dVarSum_nonneg (f : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) : 0 ≤ dVarSum f P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Value of `dVarSum` on the two-point partition `DPartition.pair`. -/
@[simp, grind =]
theorem dVarSum_pair (f : ℝ → ℝ) {d a b : ℝ} (hab : d ≤ b - a) :
    dVarSum f (DPartition.pair hab) = |f b - f a| := by
  simp [dVarSum_def, DPartition.pair]

/-- Value of `dVarSum` on the three-point partition `DPartition.triple`. -/
@[simp, grind =]
theorem dVarSum_triple (f : ℝ → ℝ) {d a c b : ℝ} (hac : d ≤ c - a) (hcb : d ≤ b - c) :
    dVarSum f (DPartition.triple hac hcb) = |f c - f a| + |f b - f c| := by
  simp [dVarSum_def, DPartition.triple, Fin.sum_univ_two]

/-- Additivity of `dVarSum` under partition concatenation. -/
@[simp, grind =]
theorem dVarSum_append (f : ℝ → ℝ) {d a c b : ℝ}
    (P₁ : DPartition d a c) (P₂ : DPartition d c b) :
    dVarSum f (P₁.append P₂) = dVarSum f P₁ + dVarSum f P₂ := by
  rw [dVarSum_def, dVarSum_def, dVarSum_def]
  have hcast : (P₁.append P₂).n + 1 = (P₁.n + 1) + (P₂.n + 1) := by
    dsimp [DPartition.append]; omega
  rw [← (finCongr hcast.symm).sum_comp, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ((finCongr hcast.symm (Fin.castAdd (P₂.n + 1) i)).castSucc :
        Fin ((P₁.append P₂).n + 2)).val ≤ P₁.n + 1 := by simp
    have h2 : ((finCongr hcast.symm (Fin.castAdd (P₂.n + 1) i)).succ :
        Fin ((P₁.append P₂).n + 2)).val ≤ P₁.n + 1 := by simp; omega
    rw [DPartition.append_pts_of_le P₁ P₂ _ h1, DPartition.append_pts_of_le P₁ P₂ _ h2]
    congr 2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ¬ ((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).succ :
        Fin ((P₁.append P₂).n + 2)).val ≤ P₁.n + 1 := by
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    rw [DPartition.append_pts_of_gt P₁ P₂ _ h2]
    have hidx2 : P₂.pts ⟨((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).succ :
        Fin ((P₁.append P₂).n + 2)).val - (P₁.n + 1), by
        simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega⟩ =
        P₂.pts j.succ := by
      congr 1
      refine Fin.ext ?_
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hidx2]
    by_cases hj : j.val = 0
    · have h1 : ((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).castSucc :
          Fin ((P₁.append P₂).n + 2)).val ≤ P₁.n + 1 := by
        simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
      rw [DPartition.append_pts_of_le P₁ P₂ _ h1]
      have hidx1 : P₁.pts ⟨((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).castSucc :
          Fin ((P₁.append P₂).n + 2)).val, by
          simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega⟩ =
          c := by
        have : (⟨((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).castSucc :
            Fin ((P₁.append P₂).n + 2)).val, by
            simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            omega⟩ : Fin (P₁.n + 2)) = Fin.last (P₁.n + 1) :=
          Fin.ext (by
            simp only [Fin.val_last, Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            omega)
        rw [this, P₁.last_eq]
      have hj0 : P₂.pts j.castSucc = c := by
        have : j.castSucc = 0 := Fin.ext (by simp [hj])
        rw [this, P₂.fst_eq]
      rw [hidx1, hj0]
    · have h1 : ¬ ((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).castSucc :
          Fin ((P₁.append P₂).n + 2)).val ≤ P₁.n + 1 := by
        simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
      rw [DPartition.append_pts_of_gt P₁ P₂ _ h1]
      have hidx1 : P₂.pts ⟨((finCongr hcast.symm (Fin.natAdd (P₁.n + 1) j)).castSucc :
          Fin ((P₁.append P₂).n + 2)).val - (P₁.n + 1), by
          simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega⟩ =
          P₂.pts j.castSucc := by
        congr 1
        exact Fin.ext (by
          simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)
      rw [hidx1]

/-- Characterization of when `dVarSum f P = 0`. -/
@[simp, grind =]
theorem dVarSum_eq_zero_iff (f : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) :
    dVarSum f P = 0 ↔ ∀ i : Fin (P.n + 1), f (P.pts i.succ) = f (P.pts i.castSucc) := by
  rw [dVarSum_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Subadditivity of `dVarSum` under differences. -/
theorem dVarSum_sub_le (g h : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) :
    dVarSum (g - h) P ≤ dVarSum g P + dVarSum h P := by
  simp only [dVarSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heq : (g - h) (P.pts i.succ) - (g - h) (P.pts i.castSucc) =
      (g (P.pts i.succ) - g (P.pts i.castSucc)) -
        (h (P.pts i.succ) - h (P.pts i.castSucc)) := by
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact abs_sub _ _

/-- Extended $d$-variation of `f` on `[a, b]` in `ℝ≥0∞`. -/
noncomputable def eDVariationOn (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ P : DPartition d a b, ENNReal.ofReal (dVarSum f P)

/-- Definitional equality for `eDVariationOn`. -/
theorem eDVariationOn_def (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eDVariationOn d f a b = ⨆ P : DPartition d a b, ENNReal.ofReal (dVarSum f P) := by rfl

/-- Upper-bound characterization for `eDVariationOn`. -/
@[simp, grind =]
theorem eDVariationOn_le_iff {d : ℝ} {f : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0∞} :
    eDVariationOn d f a b ≤ C ↔ ∀ P : DPartition d a b, ENNReal.ofReal (dVarSum f P) ≤ C :=
  iSup_le_iff

/-- Every partition bounds `eDVariationOn` from below. -/
theorem le_eDVariationOn (f : ℝ → ℝ) {d a b : ℝ} (P : DPartition d a b) :
    ENNReal.ofReal (dVarSum f P) ≤ eDVariationOn d f a b :=
  le_iSup (fun P : DPartition d a b ↦ ENNReal.ofReal (dVarSum f P)) P

/-- When no $d$-admissible partition exists, `eDVariationOn` vanishes. -/
theorem eDVariationOn_eq_zero_of_isEmpty {d : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (_h : IsEmpty (DPartition d a b)) : eDVariationOn d f a b = 0 := by
  simp [eDVariationOn_def]

/-- Predicate asserting that `f` has finite $d$-bounded variation on `[a, b]`. -/
def HasFiniteDVariationOn (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eDVariationOn d f a b ≠ ⊤

/-- Definitional equality for `HasFiniteDVariationOn`. -/
theorem hasFiniteDVariationOn_def (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    HasFiniteDVariationOn d f a b = (eDVariationOn d f a b ≠ ⊤) := by rfl

/-- Characterization of `HasFiniteDVariationOn` as `eDVariationOn d f a b ≠ ⊤`. -/
@[simp, grind =]
theorem hasFiniteDVariationOn_iff {d : ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    HasFiniteDVariationOn d f a b ↔ eDVariationOn d f a b ≠ ⊤ := by rfl

/-- Characterization of `HasFiniteDVariationOn` as `eDVariationOn d f a b < ⊤`. -/
theorem hasFiniteDVariationOn_iff_lt_top {d : ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    HasFiniteDVariationOn d f a b ↔ eDVariationOn d f a b < ⊤ :=
  lt_top_iff_ne_top.symm

/-- If `f` has finite $d$-bounded variation on `[a, b]`, then `eDVariationOn d f a b < ⊤`. -/
theorem HasFiniteDVariationOn.lt_top {d : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFiniteDVariationOn d f a b) : eDVariationOn d f a b < ⊤ :=
  lt_top_iff_ne_top.mpr hf

/-- Uniform real upper bound implies `HasFiniteDVariationOn`. -/
theorem hasFiniteDVariationOn_of_le {d a b C : ℝ} {f : ℝ → ℝ}
    (hC : ∀ P : DPartition d a b, dVarSum f P ≤ C) : HasFiniteDVariationOn d f a b := by
  rw [hasFiniteDVariationOn_iff, ← lt_top_iff_ne_top]
  calc
    eDVariationOn d f a b ≤ ENNReal.ofReal C :=
      eDVariationOn_le_iff.mpr fun P ↦ ENNReal.ofReal_le_ofReal (hC P)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Equivalence between `HasFiniteDVariationOn` and boundedness of `dVarSum` sums. -/
theorem hasFiniteDVariationOn_iff_bddAbove {d a b : ℝ} {f : ℝ → ℝ} :
    HasFiniteDVariationOn d f a b ↔
      BddAbove (Set.range fun P : DPartition d a b ↦ dVarSum f P) := by
  constructor
  · intro hf
    refine ⟨(eDVariationOn d f a b).toReal, ?_⟩
    rintro _ ⟨P, rfl⟩
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
    exact le_eDVariationOn f P
  · rintro ⟨C, hC⟩
    exact hasFiniteDVariationOn_of_le fun P ↦ hC ⟨P, rfl⟩

/-- The real-valued total $d$-variation of `f` on `[a, b]`. -/
noncomputable def dTotalVar (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (eDVariationOn d f a b).toReal

/-- Definitional equality for `dTotalVar`. -/
theorem dTotalVar_def (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    dTotalVar d f a b = (eDVariationOn d f a b).toReal := by rfl

/-- `dTotalVar` is always nonnegative. -/
theorem dTotalVar_nonneg (d : ℝ) (f : ℝ → ℝ) (a b : ℝ) : 0 ≤ dTotalVar d f a b :=
  ENNReal.toReal_nonneg

/-- Every partition sum bounds `dTotalVar` from below under finite $d$-variation. -/
theorem dVarSum_le_dTotalVar {d a b : ℝ} {f : ℝ → ℝ}
    (hf : HasFiniteDVariationOn d f a b) (P : DPartition d a b) :
    dVarSum f P ≤ dTotalVar d f a b := by
  rw [dTotalVar_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  exact le_eDVariationOn f P

/-- Uniform real upper bound on `dVarSum` bounds `dTotalVar`. -/
theorem dTotalVar_le_of_forall {d a b C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (h : ∀ P : DPartition d a b, dVarSum f P ≤ C) : dTotalVar d f a b ≤ C := by
  rw [dTotalVar_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eDVariationOn_le_iff.mpr fun P ↦ ENNReal.ofReal_le_ofReal (h P))

/-- Upper-bound characterization for `dTotalVar`. -/
@[grind =]
theorem dTotalVar_le_iff {d a b C : ℝ} {f : ℝ → ℝ}
    (hf : HasFiniteDVariationOn d f a b) (hC : 0 ≤ C) :
    dTotalVar d f a b ≤ C ↔ ∀ P : DPartition d a b, dVarSum f P ≤ C :=
  ⟨fun h P ↦ (dVarSum_le_dTotalVar hf P).trans h, dTotalVar_le_of_forall hC⟩

/-- Supremum formula for `dTotalVar` under finite $d$-variation. -/
theorem dTotalVar_eq_sSup {d a b : ℝ} {f : ℝ → ℝ}
    (hf : HasFiniteDVariationOn d f a b) :
    dTotalVar d f a b = sSup (Set.range fun P : DPartition d a b ↦ dVarSum f P) := by
  by_cases hne : Nonempty (DPartition d a b)
  · apply le_antisymm
    · refine dTotalVar_le_of_forall ?_ ?_
      · exact Real.sSup_nonneg (by rintro _ ⟨P, rfl⟩; exact dVarSum_nonneg f P)
      · exact fun P ↦ le_csSup (hasFiniteDVariationOn_iff_bddAbove.mp hf) ⟨P, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨P, rfl⟩
      exact dVarSum_le_dTotalVar hf P
  · have hemp : IsEmpty (DPartition d a b) := not_nonempty_iff.mp hne
    have hr : (Set.range fun P : DPartition d a b ↦ dVarSum f P) = ∅ :=
      @Set.range_eq_empty _ _ hemp (fun P : DPartition d a b ↦ dVarSum f P)
    rw [dTotalVar_def, @eDVariationOn_eq_zero_of_isEmpty _ _ _ _ hemp, hr]
    simp

/-- Approximation of `dTotalVar` from below by a $d$-admissible partition sum. -/
theorem exists_dTotalVar_lt_dVarSum_add (f : ℝ → ℝ) {d a b : ℝ}
    (hab : d ≤ b - a) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : DPartition d a b, dTotalVar d f a b < dVarSum f P + ε := by
  by_cases hlt : dTotalVar d f a b < ε
  · exact ⟨DPartition.pair hab, by linarith [dVarSum_nonneg f (DPartition.pair hab)]⟩
  · push Not at hlt
    by_contra hcon
    push Not at hcon
    have hle : dTotalVar d f a b ≤ dTotalVar d f a b - ε :=
      dTotalVar_le_of_forall (sub_nonneg.mpr hlt) fun P ↦ by linarith [hcon P]
    linarith

/-- The $d$-variation function `dVarFun d f a x`, vanishing on `(-∞, a + d)`. -/
noncomputable def dVarFun (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x < a + d then 0 else dTotalVar d f a x

/-- Definitional equality for `dVarFun`. -/
theorem dVarFun_def (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    dVarFun d f a x = if x < a + d then 0 else dTotalVar d f a x := by rfl

/-- Evaluation of `dVarFun` for `x < a + d`. -/
@[simp, grind =]
theorem dVarFun_of_lt {d : ℝ} {f : ℝ → ℝ} {a x : ℝ} (hx : x < a + d) :
    dVarFun d f a x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `dVarFun` for `a + d ≤ x`. -/
@[simp, grind =]
theorem dVarFun_of_le {d : ℝ} {f : ℝ → ℝ} {a x : ℝ} (hx : a + d ≤ x) :
    dVarFun d f a x = dTotalVar d f a x :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- `dVarFun` is always nonnegative. -/
theorem dVarFun_nonneg (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) : 0 ≤ dVarFun d f a x := by
  unfold dVarFun
  split_ifs
  · exact le_rfl
  · exact dTotalVar_nonneg d f a x

/-! ### Boundedness, $d$-bounded variation, and the pointwise bound -/

/-- Upper bound on a $d$-variation sum via `⌈(b - a) / d⌉` and the oscillation on `[a, b]`. -/
theorem dVarSum_le_ceil_mul_osc {d a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M) (P : DPartition d a b) :
    dVarSum f P ≤ (Nat.ceil ((b - a) / d) : ℝ) *
      sSup { t : ℝ | ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc a b, t = |f u - f v| } := by
  let S : Set ℝ := { t : ℝ | ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc a b, t = |f u - f v| }
  obtain ⟨M, hM⟩ := hbdd
  have hBdd : BddAbove S := by
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨u, hu, v, hv, rfl⟩
    calc
      |f u - f v| ≤ |f u| + |f v| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM u hu) (hM v hv)
      _ = 2 * M := by ring
  have hsum : dVarSum f P ≤ ((P.n + 1 : ℕ) : ℝ) * sSup S := by
    calc
      dVarSum f P = ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| := rfl
      _ ≤ ∑ _i : Fin (P.n + 1), sSup S := by
          refine Finset.sum_le_sum fun i _ ↦ le_csSup hBdd ?_
          exact ⟨P.pts i.succ, P.mem_Icc hd _, P.pts i.castSucc, P.mem_Icc hd _, rfl⟩
      _ = ((P.n + 1 : ℕ) : ℝ) * sSup S := by simp
  have hstep : ((P.n + 1 : ℕ) : ℝ) ≤ (b - a) / d :=
    (le_div_iff₀ hd).mpr P.nat_add_one_mul_le
  have hceil : ((P.n + 1 : ℕ) : ℝ) ≤ (Nat.ceil ((b - a) / d) : ℝ) :=
    hstep.trans (Nat.le_ceil _)
  have hS_nn : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact abs_nonneg _)
  exact hsum.trans (mul_le_mul_of_nonneg_right hceil hS_nn)

/-- Every bounded function on `[a, b]` has finite $d$-bounded variation for `0 < d`. -/
theorem hasFiniteDVariationOn_of_bounded {d a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M) : HasFiniteDVariationOn d f a b :=
  hasFiniteDVariationOn_of_le (dVarSum_le_ceil_mul_osc hd hbdd)

/-- Bound on `dTotalVar` in terms of `⌈(b - a) / d⌉` and oscillation. -/
theorem dTotalVar_le_ceil_mul_osc {d a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    dTotalVar d f a b ≤ (Nat.ceil ((b - a) / d) : ℝ) *
      sSup { t : ℝ | ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc a b, t = |f u - f v| } :=
  dTotalVar_le_of_forall
    (mul_nonneg (Nat.cast_nonneg _)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact abs_nonneg _)))
    (dVarSum_le_ceil_mul_osc hd hbdd)

/-- Bound on `dTotalVar` in terms of `⌈(b - a) / d⌉` and `2 * M`. -/
theorem dTotalVar_le_ceil_mul_two_mul {d a b M : ℝ} (hd : 0 < d) (hab : d ≤ b - a)
    {f : ℝ → ℝ} (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    dTotalVar d f a b ≤ (Nat.ceil ((b - a) / d) : ℝ) * (2 * M) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, by linarith⟩
  refine (dTotalVar_le_ceil_mul_osc hd ⟨M, hM⟩).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine csSup_le ⟨0, a, ha, a, ha, by simp⟩ ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  calc
    |f u - f v| ≤ |f u| + |f v| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM u hu) (hM v hv)
    _ = 2 * M := by ring

/-- Repaired pointwise bound on `{a, b} ∪ [a + d, b - d]` for functions of finite
$d$-bounded variation. -/
theorem abs_le_max_add_dTotalVar_repaired {d a b : ℝ} {f : ℝ → ℝ}
    (hf : HasFiniteDVariationOn d f a b)
    {x : ℝ} (hx : x ∈ insert a (insert b (Set.Icc (a + d) (b - d)))) :
    |f x| ≤ max |f a| |f b| + dTotalVar d f a b := by
  rcases hx with rfl | rfl | hx
  · linarith [le_max_left |f x| |f b|, dTotalVar_nonneg d f x b]
  · linarith [le_max_right |f a| |f x|, dTotalVar_nonneg d f a x]
  · have hac : d ≤ x - a := by linarith [hx.1]
    have hcb : d ≤ b - x := by linarith [hx.2]
    have hsum : dVarSum f (DPartition.triple hac hcb) ≤ dTotalVar d f a b :=
      dVarSum_le_dTotalVar hf _
    rw [dVarSum_triple] at hsum
    linarith [abs_sub_abs_le_abs_sub (f x) (f a), abs_nonneg (f b - f x), le_max_left |f a| |f b|]

private lemma dPartition_one_zero_two_pts_mem (P : DPartition 1 0 2) (i : Fin (P.n + 2)) :
    P.pts i = 0 ∨ P.pts i = 1 ∨ P.pts i = 2 := by
  have hn : P.n ≤ 1 := by
    have h := P.nat_add_one_mul_le
    norm_num at h
    have hnat : P.n + 1 ≤ 2 := by exact_mod_cast h
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h0 | h1
  · have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi
    · have hi0 : i = 0 := Fin.ext hi
      exact Or.inl (by rw [hi0, P.fst_eq])
    · have : i = Fin.last (P.n + 1) := Fin.ext (by simp [hi, h0])
      rw [this, P.last_eq]
      exact Or.inr (Or.inr rfl)
  · have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with hi | hi | hi
    · have hi0 : i = 0 := Fin.ext hi
      exact Or.inl (by rw [hi0, P.fst_eq])
    · have hs0 := P.step_ge ⟨0, by omega⟩
      have hs1 := P.step_ge ⟨1, by omega⟩
      have h0eq : P.pts (⟨0, by omega⟩ : Fin (P.n + 1)).castSucc = 0 := by
        have : (⟨0, by omega⟩ : Fin (P.n + 1)).castSucc = 0 := Fin.ext rfl
        rw [this, P.fst_eq]
      have h2eq : P.pts (⟨1, by omega⟩ : Fin (P.n + 1)).succ = 2 := by
        have : (⟨1, by omega⟩ : Fin (P.n + 1)).succ = Fin.last (P.n + 1) :=
          Fin.ext (by simp [h1])
        rw [this, P.last_eq]
      have h1eq1 : (⟨0, by omega⟩ : Fin (P.n + 1)).succ = i := Fin.ext (by simp [hi])
      have h1eq2 : (⟨1, by omega⟩ : Fin (P.n + 1)).castSucc = i := Fin.ext (by simp [hi])
      rw [h0eq, h1eq1] at hs0
      rw [h2eq, h1eq2] at hs1
      exact Or.inr (Or.inl (by linarith))
    · have : i = Fin.last (P.n + 1) := Fin.ext (by simp [hi, h1])
      rw [this, P.last_eq]
      exact Or.inr (Or.inr rfl)

private lemma dVarSum_one_zero_two_eq_zero {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf2 : f 2 = 0) (P : DPartition 1 0 2) :
    dVarSum f P = 0 := by
  rw [dVarSum_eq_zero_iff]
  intro i
  have hzero : ∀ k : Fin (P.n + 2), f (P.pts k) = 0 := fun k ↦ by
    rcases dPartition_one_zero_two_pts_mem P k with h | h | h <;> simp [h, hf0, hf1, hf2]
  rw [hzero i.succ, hzero i.castSucc]

/-- An unbounded function on `[0, 2]` can have `HasFiniteDVariationOn 1 f 0 2` with zero total
$1$-variation, refuting the unrestricted global claim of `(258)` on `(a, a + d) ∪ (b - d, b)`. -/
theorem hasFiniteDVariationOn_unbounded_counterexample :
    ∃ f : ℝ → ℝ,
      HasFiniteDVariationOn 1 f 0 2 ∧
      dTotalVar 1 f 0 2 = 0 ∧
      ¬ BddAbove (f '' Set.Icc 0 2) ∧
      ¬ (|f (1 / 2)| ≤ max |f 0| |f 2| + dTotalVar 1 f 0 2) := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo 0 1 then 1 / (x * (1 - x)) else 0
  refine ⟨f, ?_⟩
  have h0_eq : f 0 = 0 := by simp [f]
  have h1_eq : f 1 = 0 := by simp [f]
  have h2_eq : f 2 = 0 := by simp [f]
  have hsum0 : ∀ P : DPartition 1 0 2, dVarSum f P = 0 :=
    dVarSum_one_zero_two_eq_zero h0_eq h1_eq h2_eq
  have hf : HasFiniteDVariationOn 1 f 0 2 :=
    hasFiniteDVariationOn_of_le fun P ↦ (hsum0 P).le
  have hvar0 : dTotalVar 1 f 0 2 = 0 :=
    le_antisymm (dTotalVar_le_of_forall le_rfl fun P ↦ (hsum0 P).le) (dTotalVar_nonneg _ _ _ _)
  have hnot_bdd : ¬ BddAbove (f '' Set.Icc 0 2) := by
    rintro ⟨M, hM⟩
    set C : ℝ := max M 0 + 2
    have hC_ge : 2 ≤ C := by linarith [le_max_right M 0]
    set x : ℝ := 1 / C
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC_ge
    have hx_lt1 : x < 1 := by linarith
    have hx_Ioo : x ∈ Set.Ioo 0 1 := ⟨hx_pos, hx_lt1⟩
    have hfx : f x = 1 / (x * (1 - x)) := by simp only [f, hx_Ioo, ↓reduceIte]
    have hinv : C ≤ f x := by
      rw [hfx, show C = 1 / x by simp [x]]
      exact one_div_le_one_div_of_le (mul_pos hx_pos (sub_pos.mpr hx_lt1))
        (mul_le_of_le_one_right hx_pos.le (by linarith))
    have hleM : f x ≤ M := hM ⟨x, ⟨hx_pos.le, by linarith⟩, rfl⟩
    linarith [le_max_left M 0]
  have hhalf : ¬ (|f (1 / 2)| ≤ max |f 0| |f 2| + dTotalVar 1 f 0 2) := by
    have hfh : f (1 / 2) = 4 := by
      have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
      have : f (1 / 2) = 1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) := by simp only [f, hmem, ↓reduceIte]
      rw [this]
      norm_num
    rw [h0_eq, h2_eq, hfh, hvar0]
    norm_num
  exact ⟨hf, hvar0, hnot_bdd, hhalf⟩

/-! ### Structural propositions (`Prp 223`, `Prp 113`, `Prp 11`) -/

/-- For any bounded function `f` on `[a, b]` (`0 < d`), the $d$-variation function `dVarFun d f a`
is $d$-periodically increasing on `[a, b]`. -/
theorem prp_223 {d a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    IsDPeriodicallyIncreasingOn d (Set.Icc a b) (dVarFun d f a) := by
  intro x _ y hy hxy
  by_cases hxlt : x < a + d
  · rw [dVarFun_of_lt hxlt]
    exact dVarFun_nonneg d f a y
  · have hax : a + d ≤ x := not_lt.mp hxlt
    rw [dVarFun_of_le hax, dVarFun_of_le (by linarith)]
    have hby : HasFiniteDVariationOn d f a y := by
      obtain ⟨M, hM⟩ := hbdd
      exact hasFiniteDVariationOn_of_bounded hd ⟨M, fun z hz ↦ hM z ⟨hz.1, hz.2.trans hy.2⟩⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨P, hP⟩ := exists_dTotalVar_lt_dVarSum_add f (show d ≤ x - a by linarith) hε
    have hQ := dVarSum_le_dTotalVar hby (P.append (DPartition.pair hxy))
    rw [dVarSum_append, dVarSum_pair] at hQ
    linarith [abs_nonneg (f y - f x)]

/-- Superadditivity of `dTotalVar` at interior points `c ∈ [a + d, b - d]`. -/
theorem prp_113 {d a b : ℝ} {f : ℝ → ℝ} (hf : HasFiniteDVariationOn d f a b)
    {c : ℝ} (hc : c ∈ Set.Icc (a + d) (b - d)) :
    HasFiniteDVariationOn d f a c ∧
      HasFiniteDVariationOn d f c b ∧
      dTotalVar d f a c + dTotalVar d f c b ≤ dTotalVar d f a b := by
  have hac : d ≤ c - a := by linarith [hc.1]
  have hcb : d ≤ b - c := by linarith [hc.2]
  have hfc : HasFiniteDVariationOn d f a c := by
    refine hasFiniteDVariationOn_of_le (C := dTotalVar d f a b) fun P₁ ↦ ?_
    have hle := dVarSum_le_dTotalVar hf (P₁.append (DPartition.pair hcb))
    rw [dVarSum_append] at hle
    linarith [dVarSum_nonneg f (DPartition.pair hcb)]
  have hfb : HasFiniteDVariationOn d f c b := by
    refine hasFiniteDVariationOn_of_le (C := dTotalVar d f a b) fun P₂ ↦ ?_
    have hle := dVarSum_le_dTotalVar hf ((DPartition.pair hac).append P₂)
    rw [dVarSum_append] at hle
    linarith [dVarSum_nonneg f (DPartition.pair hac)]
  refine ⟨hfc, hfb, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨P₁, hP₁⟩ := exists_dTotalVar_lt_dVarSum_add f hac (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := exists_dTotalVar_lt_dVarSum_add f hcb (half_pos hε)
  have hle := dVarSum_le_dTotalVar hf (P₁.append P₂)
  rw [dVarSum_append] at hle
  linarith

private theorem sum_sub_telescope {n : ℕ} (g : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 1), (g i.succ - g i.castSucc) = g (Fin.last (n + 1)) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hsum : (∑ i : Fin (n + 1),
          (g (Fin.castSucc i).succ - g (Fin.castSucc i).castSucc)) =
          g (Fin.last (n + 1)).castSucc - g 0 := by
        simpa using ih (fun k : Fin (n + 2) ↦ g k.castSucc)
      rw [hsum]
      have hlast2 : (Fin.last (n + 1) : Fin (n + 2)).succ = Fin.last (n + 2) := rfl
      rw [hlast2]
      ring

/-- Every $d$-periodically increasing function on `[a, b]` (`0 < d`, `d ≤ b - a`) has finite
$d$-bounded variation with total $d$-variation `f b - f a`. -/
theorem prp_11 {d a b : ℝ} (hd : 0 < d) (hab : d ≤ b - a) {f : ℝ → ℝ}
    (hf : IsDPeriodicallyIncreasingOn d (Set.Icc a b) f) :
    HasFiniteDVariationOn d f a b ∧ dTotalVar d f a b = f b - f a := by
  have hsum : ∀ P : DPartition d a b, dVarSum f P = f b - f a := by
    intro P
    rw [dVarSum_def]
    calc
      ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| =
          ∑ i : Fin (P.n + 1), (f (P.pts i.succ) - f (P.pts i.castSucc)) := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr ?_)
          exact hf (P.mem_Icc hd _) (P.mem_Icc hd _) (P.step_ge i)
      _ = f (P.pts (Fin.last (P.n + 1))) - f (P.pts 0) :=
          sum_sub_telescope (fun k ↦ f (P.pts k))
      _ = f b - f a := by rw [P.last_eq, P.fst_eq]
  have hf_fin : HasFiniteDVariationOn d f a b :=
    hasFiniteDVariationOn_of_le fun P ↦ (hsum P).le
  have hle_fab : 0 ≤ f b - f a := by
    rw [← hsum (DPartition.pair hab)]
    exact dVarSum_nonneg f _
  have htot : dTotalVar d f a b = f b - f a := by
    refine le_antisymm (dTotalVar_le_of_forall hle_fab fun P ↦ (hsum P).le) ?_
    simpa [hsum (DPartition.pair hab)] using dVarSum_le_dTotalVar hf_fin (DPartition.pair hab)
  exact ⟨hf_fin, htot⟩

/-! ### Decomposition theorem (`Thm 2222`), repaired forward direction, and Erratum 4 -/

/-- The difference of two $d$-periodically increasing functions on `[a, b]` has finite
$d$-bounded variation, with `dTotalVar d (g - h) a b ≤ (g b - g a) + (h b - h a)`. -/
theorem thm_2222_converse {d a b : ℝ} (hd : 0 < d) (hab : d ≤ b - a) {g h : ℝ → ℝ}
    (hg : IsDPeriodicallyIncreasingOn d (Set.Icc a b) g)
    (hh : IsDPeriodicallyIncreasingOn d (Set.Icc a b) h) :
    HasFiniteDVariationOn d (g - h) a b ∧
      dTotalVar d (g - h) a b ≤ (g b - g a) + (h b - h a) := by
  have hgab : 0 ≤ g b - g a := sub_nonneg.mpr (hg ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hab)
  have hhab : 0 ≤ h b - h a := sub_nonneg.mpr (hh ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hab)
  have hg11 := prp_11 hd hab hg
  have hh11 := prp_11 hd hab hh
  have hP : ∀ P : DPartition d a b, dVarSum (g - h) P ≤ (g b - g a) + (h b - h a) := by
    intro P
    calc
      dVarSum (g - h) P ≤ dVarSum g P + dVarSum h P := dVarSum_sub_le g h P
      _ ≤ dTotalVar d g a b + dTotalVar d h a b :=
          add_le_add (dVarSum_le_dTotalVar hg11.1 P) (dVarSum_le_dTotalVar hh11.1 P)
      _ = (g b - g a) + (h b - h a) := by rw [hg11.2, hh11.2]
  exact ⟨hasFiniteDVariationOn_of_le hP, dTotalVar_le_of_forall (add_nonneg hgab hhab) hP⟩

/-- Repaired forward decomposition: every bounded function on `[a, b]` (`0 < d`) is the
difference of a monotone function and a $d$-periodically increasing function. -/
theorem thm_2222_forward_repaired {d a b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    ∃ g h : ℝ → ℝ, MonotoneOn g (Set.Icc a b) ∧
      IsDPeriodicallyIncreasingOn d (Set.Icc a b) h ∧
      Set.EqOn f (g - h) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := hbdd
  set M₀ : ℝ := max M 0
  set K : ℝ := 2 * M₀ / d
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨fun x ↦ K * x, fun x ↦ K * x - f x, ?_, ?_, fun x _ ↦ by simp⟩
  · exact fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hK_nn
  · intro x hx y hy hxy
    have hfx : |f x| ≤ M₀ := (hM x hx).trans (le_max_left M 0)
    have hfy : |f y| ≤ M₀ := (hM y hy).trans (le_max_left M 0)
    have hdiff : f y - f x ≤ 2 * M₀ := by
      linarith [le_trans (le_abs_self (f y)) hfy, neg_le_of_abs_le hfx]
    have hKd : 2 * M₀ = K * d := by simp only [K]; field_simp [hd.ne']
    linarith [mul_le_mul_of_nonneg_left hxy hK_nn]

/-- Unbounded functions of finite $d$-variation on `[0, 2]` need not admit any decomposition as
`g - h` or `h - g` with `g` monotone/antitone and `h` $d$-periodically increasing. -/
theorem thm_2222_forward_counterexample :
    ∃ f : ℝ → ℝ,
      HasFiniteDVariationOn 1 f 0 2 ∧
      dTotalVar 1 f 0 2 = 0 ∧
      ¬ ∃ g h : ℝ → ℝ,
        (MonotoneOn g (Set.Icc 0 2) ∨ AntitoneOn g (Set.Icc 0 2)) ∧
        IsDPeriodicallyIncreasingOn 1 (Set.Icc 0 2) h ∧
        (Set.EqOn f (g - h) (Set.Icc 0 2) ∨ Set.EqOn f (h - g) (Set.Icc 0 2)) := by
  classical
  let f : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo 0 1 then 1 / x else if x ∈ Set.Ioo 1 2 then 1 / (2 - x) else 0
  refine ⟨f, ?_⟩
  have h0_eq : f 0 = 0 := by simp [f]
  have h1_eq : f 1 = 0 := by simp [f]
  have h2_eq : f 2 = 0 := by simp [f]
  have hsum0 : ∀ P : DPartition 1 0 2, dVarSum f P = 0 :=
    dVarSum_one_zero_two_eq_zero h0_eq h1_eq h2_eq
  refine ⟨hasFiniteDVariationOn_of_le fun P ↦ (hsum0 P).le,
    le_antisymm (dTotalVar_le_of_forall le_rfl fun P ↦ (hsum0 P).le) (dTotalVar_nonneg _ _ _ _),
    ?_⟩
  rintro ⟨g, h, hg, hh, heq⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 2 := by constructor <;> norm_num
  have h2 : (2 : ℝ) ∈ Set.Icc 0 2 := by constructor <;> norm_num
  have hg_bdd : ∀ z ∈ Set.Icc 0 2, min (g 0) (g 2) ≤ g z ∧ g z ≤ max (g 0) (g 2) := by
    intro z hz
    rcases hg with hg_mono | hg_anti
    · exact ⟨(min_le_left _ _).trans (hg_mono h0 hz hz.1),
        (hg_mono hz h2 hz.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hg_anti hz h2 hz.2),
        (hg_anti h0 hz hz.1).trans (le_max_left _ _)⟩
  rcases heq with hsub | hsub
  · set C : ℝ := max (max (g 0) (g 2) - h 0) 0 + 2
    have hC_ge : 2 ≤ C := by linarith [le_max_right (max (g 0) (g 2) - h 0) 0]
    set y : ℝ := 2 - 1 / C
    have hy_pos : 0 < 1 / C := by positivity
    have hy_le : 1 / C ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC_ge
    have hy_Ioo : y ∈ Set.Ioo 1 2 := ⟨by linarith, by linarith⟩
    have hy_not : y ∉ Set.Ioo 0 1 := fun hmem ↦ by linarith [hy_Ioo.1, hmem.2]
    have hy_Icc : y ∈ Set.Icc 0 2 := ⟨by linarith [hy_Ioo.1], hy_Ioo.2.le⟩
    have hfy_val : f y = C := by
      simp only [f, hy_not, hy_Ioo, ↓reduceIte]
      rw [show 2 - y = 1 / C by ring, one_div_one_div]
    have hfy_eq : f y = g y - h y := hsub hy_Icc
    have hh0y : h 0 ≤ h y := hh h0 hy_Icc (by linarith [hy_Ioo.1])
    have hgy := (hg_bdd y hy_Icc).2
    linarith [le_max_left (max (g 0) (g 2) - h 0) 0]
  · set C : ℝ := max (h 2 - min (g 0) (g 2)) 0 + 2
    have hC_ge : 2 ≤ C := by linarith [le_max_right (h 2 - min (g 0) (g 2)) 0]
    set x : ℝ := 1 / C
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC_ge
    have hx_Ioo : x ∈ Set.Ioo 0 1 := ⟨hx_pos, by linarith⟩
    have hx_Icc : x ∈ Set.Icc 0 2 := ⟨hx_pos.le, by linarith⟩
    have hfx_val : f x = C := by
      simp only [f, hx_Ioo, ↓reduceIte]
      rw [show x = 1 / C by rfl, one_div_one_div]
    have hfx_eq : f x = h x - g x := hsub hx_Icc
    have hhx2 : h x ≤ h 2 := hh hx_Icc h2 (by linarith [hx_Ioo.2])
    have hgx := (hg_bdd x hx_Icc).1
    linarith [le_max_left (h 2 - min (g 0) (g 2)) 0]

/-- Auxiliary function `dWFun d f a x` used in the proof of the forward decomposition. -/
noncomputable def dWFun (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x < a + d then 0 else sSup { v : ℝ | ∃ z ∈ Set.Icc a (x - d), v = dTotalVar d f z x }

/-- Definitional equality for `dWFun`. -/
theorem dWFun_def (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    dWFun d f a x =
      if x < a + d then 0 else sSup { v : ℝ | ∃ z ∈ Set.Icc a (x - d), v = dTotalVar d f z x } := by
  rfl

/-- Evaluation of `dWFun` for `x < a + d`. -/
@[simp, grind =]
theorem dWFun_of_lt {d : ℝ} {f : ℝ → ℝ} {a x : ℝ} (hx : x < a + d) :
    dWFun d f a x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `dWFun` for `a + d ≤ x`. -/
@[simp, grind =]
theorem dWFun_of_le {d : ℝ} {f : ℝ → ℝ} {a x : ℝ} (hx : a + d ≤ x) :
    dWFun d f a x = sSup { v : ℝ | ∃ z ∈ Set.Icc a (x - d), v = dTotalVar d f z x } :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- `dWFun` is always nonnegative. -/
theorem dWFun_nonneg (d : ℝ) (f : ℝ → ℝ) (a x : ℝ) : 0 ≤ dWFun d f a x := by
  unfold dWFun
  split_ifs
  · exact le_rfl
  · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact dTotalVar_nonneg _ _ _ _)

/-- Even for the bounded indicator `1_{{1}}` on `[0, 3]` with `d = 1`, `dWFun 1 f 0` drops from `1`
at `x = 1` to `0` at `x = 3 / 2`, refuting the monotonicity claim in the paper's proof. -/
theorem dWFun_not_monotone_counterexample :
    let f : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
    (∀ x : ℝ, |f x| ≤ 1) ∧
      dWFun 1 f 0 1 = 1 ∧
      dWFun 1 f 0 (3 / 2) = 0 ∧
      ¬ MonotoneOn (dWFun 1 f 0) (Set.Icc 0 3) := by
  intro f
  have hbdd : ∀ x : ℝ, |f x| ≤ 1 := fun x ↦ by by_cases hx : x = 1 <;> simp [f, hx]
  have hw1 : dWFun 1 f 0 1 = 1 := by
    rw [dWFun_of_le (by norm_num)]
    have hvar : dTotalVar 1 f 0 1 = 1 := by
      have hsum : ∀ P : DPartition 1 0 1, dVarSum f P = 1 := by
        intro P
        have hn : P.n = 0 := by
          have h := P.nat_add_one_mul_le
          have h0 : (P.n : ℝ) ≤ 0 := by push_cast at h; linarith
          exact Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
        rw [dVarSum_def, Finset.sum_eq_single (0 : Fin (P.n + 1))]
        · have h0 : P.pts (0 : Fin (P.n + 1)).castSucc = 0 := P.fst_eq
          have h1 : P.pts (0 : Fin (P.n + 1)).succ = 1 := by
            have : (0 : Fin (P.n + 1)).succ = Fin.last (P.n + 1) := Fin.ext (by simp [hn])
            rw [this, P.last_eq]
          rw [h0, h1]
          norm_num [f]
        · exact fun b _ hb ↦ (hb (Fin.ext (by omega))).elim
        · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
      have hfin := hasFiniteDVariationOn_of_le fun P ↦ (hsum P).le
      refine le_antisymm (dTotalVar_le_of_forall (by norm_num) fun P ↦ (hsum P).le) ?_
      simpa [hsum] using dVarSum_le_dTotalVar hfin (DPartition.pair (by norm_num : (1 : ℝ) ≤ 1 - 0))
    have hset : { v : ℝ | ∃ z ∈ Set.Icc (0 : ℝ) (1 - 1), v = dTotalVar 1 f z 1 } = {1} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩; rw [show z = 0 by linarith, hvar],
        by rintro rfl; exact ⟨0, ⟨le_rfl, by norm_num⟩, hvar.symm⟩⟩
    rw [hset, csSup_singleton]
  have hw32 : dWFun 1 f 0 (3 / 2) = 0 := by
    rw [dWFun_of_le (by norm_num)]
    have hzero : ∀ z ∈ Set.Icc (0 : ℝ) (3 / 2 - 1), dTotalVar 1 f z (3 / 2) = 0 := by
      intro z hz
      refine le_antisymm (dTotalVar_le_of_forall le_rfl fun P ↦ ?_) (dTotalVar_nonneg _ _ _ _)
      have hn : P.n = 0 := by
        have h := P.nat_add_one_mul_le
        have hlt : ((P.n + 1 : ℕ) : ℝ) < 2 := by linarith [hz.1]
        have hnat : P.n + 1 < 2 := by exact_mod_cast hlt
        omega
      rw [dVarSum_def, Finset.sum_eq_single (0 : Fin (P.n + 1))]
      · have h0 : P.pts (0 : Fin (P.n + 1)).castSucc = z := P.fst_eq
        have h1 : P.pts (0 : Fin (P.n + 1)).succ = 3 / 2 := by
          have : (0 : Fin (P.n + 1)).succ = Fin.last (P.n + 1) := Fin.ext (by simp [hn])
          rw [this, P.last_eq]
        rw [h0, h1]
        have hfz : f z = 0 := by simp [f, show z ≠ 1 by linarith [hz.2]]
        have hf32 : f (3 / 2) = 0 := by simp [f]; norm_num
        rw [hfz, hf32]
        simp
      · exact fun b _ hb ↦ (hb (Fin.ext (by omega))).elim
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    have hset : { v : ℝ | ∃ z ∈ Set.Icc (0 : ℝ) (3 / 2 - 1), v = dTotalVar 1 f z (3 / 2) } =
        {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hzero z hz,
        by rintro rfl; exact ⟨0, ⟨le_rfl, by norm_num⟩, (hzero 0 ⟨le_rfl, by norm_num⟩).symm⟩⟩
    rw [hset, csSup_singleton]
  have hnot : ¬ MonotoneOn (dWFun 1 f 0) (Set.Icc 0 3) := by
    intro hm
    have h1 : (1 : ℝ) ∈ Set.Icc 0 3 := by constructor <;> norm_num
    have h32 : (3 / 2 : ℝ) ∈ Set.Icc 0 3 := by constructor <;> norm_num
    linarith [hm h1 h32 (by norm_num), hw1, hw32]
  exact ⟨hbdd, hw1, hw32, hnot⟩

end Papers.arxiv_2306_03113
