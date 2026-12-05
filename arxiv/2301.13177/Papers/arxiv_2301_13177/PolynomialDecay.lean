module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Decay Rates of Positive Null Sequences

Formalization of the asymptotic notation, lower and upper polynomial decay rates, their
characterizations, and illustrative sequence families from Section 1 and the Appendix of Harsha,
Gnewuch, and Wnuk (`arXiv:2301.13177v3`).

## Main declarations

- `Papers.«arxiv-2301.13177».AsympLe`, `AsympGe`, `AsympEq`, `EventuallyAsympLe`: asymptotic
  inequality and equivalence relations up to positive multiplicative constants.
- `Papers.«arxiv-2301.13177».IsPosNullSeq`, `IsMonotonePosNullSeq`: predicates for 1-indexed
  positive null sequences and non-increasing positive null sequences on `ℕ+`.
- `Papers.«arxiv-2301.13177».lowerDecayRate`, `lowerDecayRateTwo`, `lowerDecayRateThree`,
  `upperDecayRate`: extended-real (`ℝ≥0∞`) lower and upper polynomial decay rates.
- `Papers.«arxiv-2301.13177».lowerDecayRate_eq_two`, `lowerDecayRate_eq_three`: equivalence of the
  three formulations of the lower polynomial decay rate for non-increasing positive null sequences.
- `Papers.«arxiv-2301.13177».lowerDecayRate_le_upperDecayRate`, `decay_bounds`: ordering between
  lower and upper decay rates and two-sided polynomial bounds.
- `Papers.«arxiv-2301.13177».polylog_decay_rates`, `korobov_decay_rates`, `sobolev_decay_rates`,
  `hermitePG_decay_rates`, `hermiteEG_decay_rates`, `blockSeq_lowerDecayRate`,
  `blockSeq_upperDecayRate`: exact decay rate computations for polylogarithmic sequences, the
  Korobov/Sobolev/Hermite (PG)/(EG) eigenvalue families, and a piecewise-constant block sequence.

## Source correspondence

- Section 1 (`L284`): asymptotic notation `≲`, `≳`, `≍`.
- Section 2 (`def:decay`, `def:decay_up`) and Appendix (`def:dec_low2`, `def:dec_low3`):
  `lowerDecayRate`, `upperDecayRate`, `lowerDecayRateTwo`, `lowerDecayRateThree`.
- Section 2.2.3 (`L478`, unlabelled Remark): `korobov_decay_rates`, `sobolev_decay_rates`,
  `hermitePG_isMonotonePosNullSeq`, `hermitePG_decay_rates`, `hermitePG_exact_decay_rates`,
  `stretchedExp_decay_rates`, `hermiteEG_isMonotonePosNullSeq`, `hermiteEG_decay_rates`,
  `hermiteEG_exact_decay_rates`.
- Appendix (`le:dec_low_equiv`): `lowerDecayRate_eq_two`, `lowerDecayRate_eq_three`.
- Appendix (`le:dec_up_low`): `lowerDecayRate_le_upperDecayRate`.
- Appendix (`re:decay_ex`): `polylog_decay_rates`, `blockSeq_lowerDecayRate`,
  `blockSeq_upperDecayRate` (using `1`-indexed start `n_1 = 1` on `ℕ+`).
- Appendix (`le:decay_bounds`): `decay_bounds`.

-/

public section

namespace Papers.arxiv_2301_13177

open Filter Topology
open scoped ENNReal

section Asymptotics

/-- `AsympLe f g` (`f ≲ g`) holds when there exists `C > 0` with `f x ≤ C * g x` for all `x`. -/
def AsympLe {α : Type*} (f g : α → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : α, f x ≤ C * g x

/-- `AsympGe f g` (`f ≳ g`) holds when there exists `c > 0` with `c * g x ≤ f x` for all `x`. -/
def AsympGe {α : Type*} (f g : α → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ x : α, c * g x ≤ f x

/-- `AsympEq f g` (`f ≍ g`) holds when `f ≲ g` and `f ≳ g`. -/
def AsympEq {α : Type*} (f g : α → ℝ) : Prop := AsympLe f g ∧ AsympGe f g

/-- `EventuallyAsympLe f g` holds when `f n ≤ C * g n` eventually for some `C > 0`. -/
def EventuallyAsympLe (f g : ℕ+ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop, f n ≤ C * g n

/-- Notation `f ≲ g` for `AsympLe f g`. -/
scoped infix:50 " ≲ " => AsympLe
/-- Notation `f ≳ g` for `AsympGe f g`. -/
scoped infix:50 " ≳ " => AsympGe
/-- Notation `f ≍ g` for `AsympEq f g`. -/
scoped infix:50 " ≍ " => AsympEq

theorem asympLe_def {α : Type*} (f g : α → ℝ) :
    AsympLe f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : α, f x ≤ C * g x := Iff.rfl
theorem asympGe_def {α : Type*} (f g : α → ℝ) :
    AsympGe f g ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : α, c * g x ≤ f x := Iff.rfl
theorem asympEq_def {α : Type*} (f g : α → ℝ) :
    AsympEq f g ↔ AsympLe f g ∧ AsympGe f g := Iff.rfl
theorem eventuallyAsympLe_def (f g : ℕ+ → ℝ) :
    EventuallyAsympLe f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop, f n ≤ C * g n := Iff.rfl

theorem asympGe_iff_asympLe {α : Type*} (f g : α → ℝ) : AsympGe f g ↔ AsympLe g f := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, fun x ↦ ?_⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C⁻¹, inv_pos.mpr hC, fun x ↦ ?_⟩⟩
  · simpa [hc.ne'] using mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hc.le)
  · simpa [hC.ne'] using mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hC.le)

theorem asympLe_refl {α : Type*} (f : α → ℝ) : AsympLe f f := ⟨1, zero_lt_one, fun _ ↦ by simp⟩
theorem asympGe_refl {α : Type*} (f : α → ℝ) : AsympGe f f :=
  (asympGe_iff_asympLe f f).mpr (asympLe_refl f)
theorem asympEq_refl {α : Type*} (f : α → ℝ) : AsympEq f f := ⟨asympLe_refl f, asympGe_refl f⟩
theorem asympEq_symm {α : Type*} {f g : α → ℝ} (h : AsympEq f g) : AsympEq g f :=
  ⟨(asympGe_iff_asympLe f g).mp h.2, (asympGe_iff_asympLe g f).mpr h.1⟩

theorem asympLe_trans {α : Type*} {f g h : α → ℝ} (hfg : AsympLe f g) (hgh : AsympLe g h) :
    AsympLe f h := by
  rcases hfg with ⟨C₁, hC₁, h₁⟩; rcases hgh with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun x ↦ ?_⟩
  calc f x ≤ C₁ * g x := h₁ x
    _ ≤ C₁ * (C₂ * h x) := mul_le_mul_of_nonneg_left (h₂ x) hC₁.le
    _ = C₁ * C₂ * h x := by ring

theorem asympGe_trans {α : Type*} {f g h : α → ℝ} (hfg : AsympGe f g) (hgh : AsympGe g h) :
    AsympGe f h := by rw [asympGe_iff_asympLe] at hfg hgh ⊢; exact asympLe_trans hgh hfg
theorem asympEq_trans {α : Type*} {f g h : α → ℝ} (hfg : AsympEq f g) (hgh : AsympEq g h) :
    AsympEq f h := ⟨asympLe_trans hfg.1 hgh.1, asympGe_trans hfg.2 hgh.2⟩

theorem AsympLe.eventuallyAsympLe {f g : ℕ+ → ℝ} (h : AsympLe f g) : EventuallyAsympLe f g := by
  rcases h with ⟨C, hC, hle⟩; exact ⟨C, hC, Eventually.of_forall hle⟩

theorem eventuallyAsympLe_trans {f g h : ℕ+ → ℝ}
    (hfg : EventuallyAsympLe f g) (hgh : EventuallyAsympLe g h) : EventuallyAsympLe f h := by
  rcases hfg with ⟨C₁, hC₁, h₁⟩; rcases hgh with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  calc f n ≤ C₁ * g n := hn₁
    _ ≤ C₁ * (C₂ * h n) := mul_le_mul_of_nonneg_left hn₂ hC₁.le
    _ = C₁ * C₂ * h n := by ring

end Asymptotics

section DecayRates

/-- A 1-indexed sequence `x : ℕ+ → ℝ` is a positive null sequence if `0 < x n` for every
`n : ℕ+` and `x n → 0` as `n → ∞`. -/
def IsPosNullSeq (x : ℕ+ → ℝ) : Prop := (∀ n : ℕ+, 0 < x n) ∧ Tendsto x atTop (nhds 0)

/-- A 1-indexed sequence `x : ℕ+ → ℝ` is a non-increasing positive null sequence if it is a
positive null sequence and `Antitone x`. -/
def IsMonotonePosNullSeq (x : ℕ+ → ℝ) : Prop := IsPosNullSeq x ∧ Antitone x

theorem isPosNullSeq_def (x : ℕ+ → ℝ) :
    IsPosNullSeq x ↔ (∀ n : ℕ+, 0 < x n) ∧ Tendsto x atTop (nhds 0) := Iff.rfl
theorem isMonotonePosNullSeq_def (x : ℕ+ → ℝ) :
    IsMonotonePosNullSeq x ↔ IsPosNullSeq x ∧ Antitone x := Iff.rfl
theorem IsPosNullSeq.pos {x : ℕ+ → ℝ} (hx : IsPosNullSeq x) (n : ℕ+) : 0 < x n := hx.1 n
theorem IsPosNullSeq.nonneg {x : ℕ+ → ℝ} (hx : IsPosNullSeq x) (n : ℕ+) : 0 ≤ x n := (hx.1 n).le
theorem IsPosNullSeq.tendsto {x : ℕ+ → ℝ} (hx : IsPosNullSeq x) : Tendsto x atTop (nhds 0) := hx.2
theorem IsMonotonePosNullSeq.antitone {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    Antitone x := hx.2
theorem IsMonotonePosNullSeq.pos {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) (n : ℕ+) :
    0 < x n := hx.1.1 n
theorem IsMonotonePosNullSeq.nonneg {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) (n : ℕ+) :
    0 ≤ x n := (hx.1.1 n).le
theorem IsMonotonePosNullSeq.tendsto {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    Tendsto x atTop (nhds 0) := hx.1.2

/-- The lower polynomial decay rate `sup { r > 0 | ∑_{n ∈ ℕ+} x_n^{1/r} < ∞ }` in `ℝ≥0∞`. -/
noncomputable def lowerDecayRate (x : ℕ+ → ℝ) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ a = ENNReal.ofReal r ∧
    Summable (fun n : ℕ+ ↦ x n ^ (1 / r))}

/-- The limit formulation `sup { r ≥ 0 | lim_{n → ∞} x_n n^r = 0 }` in `ℝ≥0∞`. -/
noncomputable def lowerDecayRateTwo (x : ℕ+ → ℝ) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
    Tendsto (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r) atTop (nhds 0)}

/-- The boundedness formulation `sup { r ≥ 0 | sup_{n ∈ ℕ+} x_n n^r < ∞ }` in `ℝ≥0∞`. -/
noncomputable def lowerDecayRateThree (x : ℕ+ → ℝ) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
    BddAbove (Set.range (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r))}

/-- The upper polynomial decay rate `inf { r ≥ 0 | inf_{n ∈ ℕ+} x_n n^r > 0 }` in `ℝ≥0∞`. -/
noncomputable def upperDecayRate (x : ℕ+ → ℝ) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, c ≤ x n * (n : ℝ) ^ r}

theorem lowerDecayRate_def (x : ℕ+ → ℝ) :
    lowerDecayRate x = sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ a = ENNReal.ofReal r ∧
      Summable (fun n : ℕ+ ↦ x n ^ (1 / r))} := by unfold lowerDecayRate; rfl
theorem lowerDecayRateTwo_def (x : ℕ+ → ℝ) :
    lowerDecayRateTwo x = sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
      Tendsto (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r) atTop (nhds 0)} := by unfold lowerDecayRateTwo; rfl
theorem lowerDecayRateThree_def (x : ℕ+ → ℝ) :
    lowerDecayRateThree x = sSup {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
      BddAbove (Set.range (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r))} := by
  unfold lowerDecayRateThree; rfl
theorem upperDecayRate_def (x : ℕ+ → ℝ) :
    upperDecayRate x = sInf {a : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, c ≤ x n * (n : ℝ) ^ r} := by unfold upperDecayRate; rfl

private lemma pos_of_pos_ofReal {r : ℝ} (h : 0 < ENNReal.ofReal r) : 0 < r := by
  by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at h; exact lt_irrefl (0 : ℝ≥0∞) h

private lemma ofReal_le_of_forall_lt {r : ℝ} {d : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → s < r → ENNReal.ofReal s ≤ d) : ENNReal.ofReal r ≤ d := by
  by_cases hr : r ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hr]; exact zero_le
  · push Not at hr; by_contra! hd
    have hd_eq : ENNReal.ofReal d.toReal = d := ENNReal.ofReal_toReal (ne_top_of_lt hd)
    have h_lt : d.toReal < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hd_eq.symm ▸ hd)
    set s : ℝ := (d.toReal + r) / 2; have hs_def : s = (d.toReal + r) / 2 := rfl
    have hs_nonneg : 0 ≤ s := by linarith [ENNReal.toReal_nonneg (a := d)]
    have hle := h s hs_nonneg (by linarith)
    rw [← hd_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle; linarith

private lemma ofReal_le_of_forall_pos_lt {r : ℝ} {d : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → s < r → ENNReal.ofReal s ≤ d) : ENNReal.ofReal r ≤ d := by
  refine ofReal_le_of_forall_lt fun s hs hsr ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · exact h s hs_pos hsr

private lemma pnat_cast_ge_one (n : ℕ+) : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
private lemma pnat_cast_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos

private lemma le_mul_rpow_neg_of_mul_rpow_le {a c r : ℝ} {n : ℕ+}
    (h : a * (n : ℝ) ^ r ≤ c) : a ≤ c * (n : ℝ) ^ (-r) := by
  have hn := pnat_cast_pos n
  have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le (-r))
  rwa [mul_assoc, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, mul_one] at hmul

private lemma mul_rpow_neg_le_of_le_mul_rpow {a c r : ℝ} {n : ℕ+}
    (h : c ≤ a * (n : ℝ) ^ r) : c * (n : ℝ) ^ (-r) ≤ a := by
  have hn := pnat_cast_pos n
  have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le (-r))
  rwa [mul_assoc, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, mul_one] at hmul

private lemma tendsto_pnat_cast_atTop : Tendsto (fun n : ℕ+ ↦ (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right b 1)⟩,
      fun _ hn ↦ le_trans (le_max_left b 1) hn⟩)

private lemma tendsto_pnat_rpow_neg_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ ↦ (n : ℝ) ^ (-ε)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hε).comp tendsto_pnat_cast_atTop

private lemma eventually_le_one_of_tendsto_zero {f : ℕ+ → ℝ}
    (htend : Tendsto f atTop (nhds 0)) : ∀ᶠ n : ℕ+ in atTop, f n ≤ 1 := by
  filter_upwards [Metric.tendsto_nhds.mp htend 1 zero_lt_one] with n hn
  rw [Real.dist_eq, sub_zero] at hn; exact (abs_lt.mp hn).2.le

private lemma summable_pnat_of_eventually_le {f g : ℕ+ → ℝ} (hf : ∀ n : ℕ+, 0 ≤ f n)
    (hg : Summable g) (hev : ∀ᶠ n : ℕ+ in atTop, f n ≤ g n) : Summable f := by
  let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hle : ∀ k : ℕ, f (φ (k + (N : ℕ))) ≤ g (φ (k + (N : ℕ))) := fun k ↦
    hN _ (by change (N : ℕ) ≤ k + (N : ℕ) + 1; omega)
  exact φ.summable_iff.mp ((summable_nat_add_iff (N : ℕ)).mp
    (Summable.of_nonneg_of_le (fun _ ↦ hf _) hle ((summable_nat_add_iff (N : ℕ)).mpr
      (φ.summable_iff.mpr hg))))

private lemma summable_pnat_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-p)) := by
  have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_
  convert h2 using 1; ext k; simp [Real.rpow_neg (Nat.cast_nonneg _)]

theorem le_lowerDecayRate_of_summable {x : ℕ+ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ+ ↦ x n ^ (1 / r))) : ENNReal.ofReal r ≤ lowerDecayRate x :=
  le_sSup ⟨r, hr, rfl, hsum⟩
theorem le_lowerDecayRateTwo_of_tendsto {x : ℕ+ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (htend : Tendsto (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r) atTop (nhds 0)) :
    ENNReal.ofReal r ≤ lowerDecayRateTwo x := le_sSup ⟨r, hr, rfl, htend⟩
theorem le_lowerDecayRateThree_of_bddAbove {x : ℕ+ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hbdd : BddAbove (Set.range (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r))) :
    ENNReal.ofReal r ≤ lowerDecayRateThree x := le_sSup ⟨r, hr, rfl, hbdd⟩
theorem upperDecayRate_le_of_exists_pos_le {x : ℕ+ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, c ≤ x n * (n : ℝ) ^ r) :
    upperDecayRate x ≤ ENNReal.ofReal r := sInf_le ⟨r, hr, rfl, hc⟩

theorem summable_rpow_inv_of_lt_lowerDecayRate {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n)
    {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < lowerDecayRate x) :
    Summable (fun n : ℕ+ ↦ x n ^ (1 / r)) := by
  rcases lt_sSup_iff.mp hlt with ⟨a, ⟨s, hs, rfl, hsum⟩, hrs⟩
  have hrs' : r < s := (ENNReal.ofReal_lt_ofReal_iff hs).mp hrs
  let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have htend_idx : Tendsto (fun n : ℕ+ ↦ (n : ℕ) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by have hn' : b + 1 ≤ (n : ℕ) := hn; omega⟩
  have htend : Tendsto (fun n : ℕ+ ↦ x n ^ (1 / s)) atTop (nhds 0) := by
    convert (φ.summable_iff.mpr hsum).tendsto_atTop_zero.comp htend_idx using 1
    ext n; dsimp only [Function.comp_apply, φ]; congr 2; apply Subtype.ext
    have := n.pos; change (n : ℕ) = ((n : ℕ) - 1) + 1; omega
  have hev : ∀ᶠ n : ℕ+ in atTop, x n ^ (1 / r) ≤ x n ^ (1 / s) := by
    filter_upwards [eventually_le_one_of_tendsto_zero htend] with n hn
    rcases eq_or_lt_of_le (hx n) with h0 | hx_pos
    · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · have hxn_le : x n ≤ 1 := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hx n) _) hn hs.le
        rwa [← Real.rpow_mul (hx n), one_div_mul_cancel hs.ne',
          Real.rpow_one, Real.one_rpow] at hpow
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos hxn_le (one_div_le_one_div_of_le hr hrs'.le)
  exact summable_pnat_of_eventually_le (fun n ↦ Real.rpow_nonneg (hx n) _) hsum hev

theorem tendsto_mul_rpow_of_lt_lowerDecayRateTwo {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n)
    {r : ℝ} (hlt : ENNReal.ofReal r < lowerDecayRateTwo x) :
    Tendsto (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r) atTop (nhds 0) := by
  rcases lt_sSup_iff.mp hlt with ⟨a, ⟨s, _, rfl, htend⟩, hrs⟩
  have hs_pos : 0 < s := pos_of_pos_ofReal (lt_of_le_of_lt zero_le hrs)
  have hrs' : r < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hrs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun n ↦ mul_nonneg (hx n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun n ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (pnat_cast_ge_one n) hrs'.le) (hx n)

theorem bddAbove_mul_rpow_of_lt_lowerDecayRateThree {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n)
    {r : ℝ} (hlt : ENNReal.ofReal r < lowerDecayRateThree x) :
    BddAbove (Set.range (fun n : ℕ+ ↦ x n * (n : ℝ) ^ r)) := by
  rcases lt_sSup_iff.mp hlt with ⟨a, ⟨s, _, rfl, ⟨M, hM⟩⟩, hrs⟩
  have hs_pos : 0 < s := pos_of_pos_ofReal (lt_of_le_of_lt zero_le hrs)
  have hrs' : r < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hrs
  refine ⟨M, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (pnat_cast_ge_one n) hrs'.le) (hx n)).trans (hM ⟨n, rfl⟩)

theorem exists_pos_le_of_upperDecayRate_lt {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n)
    {r : ℝ} (hlt : upperDecayRate x < ENNReal.ofReal r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, c ≤ x n * (n : ℝ) ^ r := by
  rcases sInf_lt_iff.mp hlt with ⟨a, ⟨s, _, rfl, c, hc, hle⟩, hsr⟩
  have hr_pos : 0 < r := pos_of_pos_ofReal (lt_of_le_of_lt zero_le hsr)
  have hsr' : s < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hsr
  exact ⟨c, hc, fun n ↦ (hle n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (pnat_cast_ge_one n) hsr'.le) (hx n))⟩

end DecayRates

section EquivalenceAndBounds

private lemma lowerDecayRate_le_three {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    lowerDecayRate x ≤ lowerDecayRateThree x := by
  refine sSup_le ?_; rintro _ ⟨r, hr, rfl, hsum⟩
  refine le_lowerDecayRateThree_of_bddAbove hr.le ?_
  set S : ℝ := ∑' n : ℕ+, x n ^ (1 / r)
  refine ⟨S ^ r, ?_⟩; rintro _ ⟨N, rfl⟩
  let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have hsum_I : (N : ℝ) * x N ^ (1 / r) ≤ S := by
    have hle_sum : ∑ _k ∈ Finset.range (N : ℕ), x N ^ (1 / r) ≤
        ∑ k ∈ Finset.range (N : ℕ), x (φ k) ^ (1 / r) :=
      Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (hx.nonneg N)
        (hx.antitone (by
          have hk' : k < (N : ℕ) := Finset.mem_range.mp hk
          change k + 1 ≤ (N : ℕ); omega)) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_sum
    exact hle_sum.trans (((φ.summable_iff.mpr hsum).sum_le_tsum (Finset.range (N : ℕ))
      fun _ _ ↦ Real.rpow_nonneg (hx.nonneg _) _).trans_eq (φ.tsum_eq fun n ↦ x n ^ (1 / r)))
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hx.nonneg N) _)) hsum_I hr.le
  rwa [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (hx.nonneg N) _),
    ← Real.rpow_mul (hx.nonneg N), one_div_mul_cancel hr.ne', Real.rpow_one, mul_comm] at hpow

private lemma lowerDecayRateThree_le_two {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) :
    lowerDecayRateThree x ≤ lowerDecayRateTwo x := by
  refine sSup_le ?_; rintro _ ⟨r, _, rfl, ⟨M, hM⟩⟩
  refine ofReal_le_of_forall_lt fun s hs hsr ↦ le_lowerDecayRateTwo_of_tendsto hs ?_
  have hε : 0 < r - s := sub_pos.mpr hsr
  have hM_nonneg : 0 ≤ M := le_trans
    (mul_nonneg (hx 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hM ⟨1, rfl⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by rw [← mul_zero M]; exact (tendsto_pnat_rpow_neg_atTop hε).const_mul M)
    (fun n ↦ mul_nonneg (hx n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun n ↦ ?_
  have hn := pnat_cast_pos n
  calc x n * (n : ℝ) ^ s = (x n * (n : ℝ) ^ r) * (n : ℝ) ^ (-(r - s)) := by
        rw [mul_assoc, ← Real.rpow_add hn]; congr 2; linarith
    _ ≤ M * (n : ℝ) ^ (-(r - s)) :=
        mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (Real.rpow_nonneg hn.le _)

private lemma lowerDecayRateTwo_le_one {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) :
    lowerDecayRateTwo x ≤ lowerDecayRate x := by
  refine sSup_le ?_; rintro _ ⟨r, _, rfl, htend⟩
  refine ofReal_le_of_forall_pos_lt fun s hs hsr ↦ le_lowerDecayRate_of_summable hs ?_
  have hev : ∀ᶠ n : ℕ+ in atTop, x n ^ (1 / s) ≤ (n : ℝ) ^ (-(r / s)) := by
    filter_upwards [eventually_le_one_of_tendsto_zero htend] with n hn
    have hn_pos := pnat_cast_pos n
    calc x n ^ (1 / s) ≤ ((n : ℝ) ^ (-r)) ^ (1 / s) :=
          Real.rpow_le_rpow (hx n)
            (by simpa using le_mul_rpow_neg_of_mul_rpow_le hn) (by positivity)
      _ = (n : ℝ) ^ (-(r / s)) := by rw [← Real.rpow_mul hn_pos.le]; ring_nf
  exact summable_pnat_of_eventually_le (fun n ↦ Real.rpow_nonneg (hx n) _)
    (summable_pnat_rpow_neg ((one_lt_div hs).mpr hsr)) hev

/-- Equivalence of the series and limit definitions of the lower polynomial decay rate for
non-increasing positive null sequences. -/
theorem lowerDecayRate_eq_two {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    lowerDecayRate x = lowerDecayRateTwo x :=
  le_antisymm ((lowerDecayRate_le_three hx).trans (lowerDecayRateThree_le_two hx.nonneg))
    (lowerDecayRateTwo_le_one hx.nonneg)

/-- Equivalence of the series and boundedness definitions of the lower polynomial decay rate for
non-increasing positive null sequences. -/
theorem lowerDecayRate_eq_three {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    lowerDecayRate x = lowerDecayRateThree x :=
  le_antisymm (lowerDecayRate_le_three hx)
    ((lowerDecayRateThree_le_two hx.nonneg).trans (lowerDecayRateTwo_le_one hx.nonneg))

private lemma lowerDecayRate_le_upperDecayRate_of_nonneg {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) :
    lowerDecayRate x ≤ upperDecayRate x := by
  refine sSup_le ?_; rintro _ ⟨s, hs, rfl, hsum⟩
  refine le_sInf ?_; rintro _ ⟨t, ht, rfl, c, hc, hle⟩
  rw [ENNReal.ofReal_le_ofReal_iff ht]
  have hsum_p : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-(t / s))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n ↦ ?_) (hsum.mul_left (c ^ (1 / s))⁻¹)
    have hn_pos := pnat_cast_pos n
    have hpow := Real.rpow_le_rpow hc.le (hle n) (by positivity : (0 : ℝ) ≤ 1 / s)
    rw [Real.mul_rpow (hx n) (Real.rpow_nonneg hn_pos.le t), ← Real.rpow_mul hn_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le (-(t * (1 / s))))
    rw [mul_assoc (x n ^ (1 / s)), ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero,
      mul_one] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.rpow_nonneg hc.le (1 / s)))
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul] at hmul2
    convert hmul2 using 2; ring
  have hp_gt_one : 1 < t / s := by
    have hsum_nat : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(t / s))) := by
      convert (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum_p) using 1
      ext k; dsimp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply]; rfl
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (t / s))⁻¹) := by
      convert hsum_nat using 1; ext k; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv.mp ((summable_nat_add_iff 1).mp hshift)
  exact ((one_lt_div hs).mp hp_gt_one).le

/-- For every non-increasing positive null sequence, the lower polynomial decay rate is at most
the upper polynomial decay rate. -/
theorem lowerDecayRate_le_upperDecayRate {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) :
    lowerDecayRate x ≤ upperDecayRate x :=
  lowerDecayRate_le_upperDecayRate_of_nonneg hx.nonneg

/-- Polynomial lower bound `n^{-p₁} ≲ x_n` for any `p₁ > upperDecayRate x`. -/
theorem asympGe_of_upperDecayRate_lt {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) {p₁ : ℝ}
    (hp₁ : upperDecayRate x < ENNReal.ofReal p₁) : AsympGe x (fun n : ℕ+ ↦ (n : ℝ) ^ (-p₁)) := by
  rcases exists_pos_le_of_upperDecayRate_lt hx hp₁ with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun n ↦ mul_rpow_neg_le_of_le_mul_rpow (hle n)⟩

/-- Polynomial upper bound `x_n ≲ n^{-p₂}` for any `p₂ < lowerDecayRate x`. -/
theorem asympLe_of_lt_lowerDecayRate {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) {p₂ : ℝ}
    (hp₂ : ENNReal.ofReal p₂ < lowerDecayRate x) : AsympLe x (fun n : ℕ+ ↦ (n : ℝ) ^ (-p₂)) := by
  rw [lowerDecayRate_eq_three hx] at hp₂
  rcases bddAbove_mul_rpow_of_lt_lowerDecayRateThree hx.nonneg hp₂ with ⟨M, hM⟩
  have hM_pos : 0 < M := lt_of_lt_of_le
    (mul_pos (hx.pos 1) (Real.rpow_pos_of_pos (pnat_cast_pos 1) _)) (hM ⟨1, rfl⟩)
  exact ⟨M, hM_pos, fun n ↦ le_mul_rpow_neg_of_mul_rpow_le (hM ⟨n, rfl⟩)⟩

/-- Two-sided polynomial bounds `n^{-p₁} ≲ x_n ≲ n^{-p₂}` for all `p₁ > upperDecayRate x` and
all `p₂ < lowerDecayRate x`. -/
theorem decay_bounds {x : ℕ+ → ℝ} (hx : IsMonotonePosNullSeq x) {p₁ p₂ : ℝ}
    (hp₁ : upperDecayRate x < ENNReal.ofReal p₁) (hp₂ : ENNReal.ofReal p₂ < lowerDecayRate x) :
    AsympGe x (fun n : ℕ+ ↦ (n : ℝ) ^ (-p₁)) ∧ AsympLe x (fun n : ℕ+ ↦ (n : ℝ) ^ (-p₂)) :=
  ⟨asympGe_of_upperDecayRate_lt hx.nonneg hp₁, asympLe_of_lt_lowerDecayRate hx hp₂⟩

end EquivalenceAndBounds

section Examples

private lemma tendsto_log_rpow_mul_rpow_neg {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Tendsto (fun y : ℝ ↦ (Real.log y) ^ β * y ^ (-ε)) atTop (nhds 0) := by
  have htend_pow : Tendsto (fun y : ℝ ↦ (Real.log y / y ^ (ε / β)) ^ β) atTop (nhds 0) := by
    simpa [Real.zero_rpow hβ.ne'] using
      ((isLittleO_log_rpow_atTop (div_pos hε hβ)).tendsto_div_nhds_zero).rpow_const (Or.inr hβ.le)
  refine htend_pow.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with y hy1
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  rw [Real.div_rpow (Real.log_nonneg hy1) (Real.rpow_nonneg hy_pos.le _),
    ← Real.rpow_mul hy_pos.le, div_mul_cancel₀ _ hβ.ne', div_eq_mul_inv, ← Real.rpow_neg hy_pos.le]

private lemma tendsto_log_add_one_rpow_mul_rpow_neg (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ ↦ (Real.log ((n : ℝ) + 1)) ^ β * (n : ℝ) ^ (-ε)) atTop (nhds 0) := by
  have hev_log : ∀ᶠ n : ℕ+ in atTop, 1 ≤ Real.log ((n : ℝ) + 1) := by
    filter_upwards [tendsto_pnat_cast_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (n : ℝ) + 1)
  by_cases hβ : β ≤ 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pnat_rpow_neg_atTop hε) ?_ ?_
    · filter_upwards [hev_log] with n hn
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hev_log] with n hn
      simpa using mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hn hβ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · push Not at hβ
    have htend_shift : Tendsto (fun n : ℕ+ ↦
        (2 : ℝ) ^ ε * ((Real.log ((n : ℝ) + 1)) ^ β * ((n : ℝ) + 1) ^ (-ε))) atTop (nhds 0) := by
      simpa using ((tendsto_log_rpow_mul_rpow_neg hβ hε).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_pnat_cast_atTop)).const_mul ((2 : ℝ) ^ ε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_shift ?_ ?_
    · filter_upwards [hev_log] with n hn
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hev_log] with n hn
      have hn_pos := pnat_cast_pos n; have hn_ge := pnat_cast_ge_one n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos hn_pos zero_lt_one
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ε), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
      have hpow_le : ((n : ℝ) + 1) ^ ε ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
        rw [← Real.mul_rpow zero_le_two hn_pos.le]
        exact Real.rpow_le_rpow hn1_pos.le (by linarith) hε.le
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
      have hmul := mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.rpow_pos_of_pos hn1_pos ε) hpow_le) (Real.rpow_nonneg zero_le_two ε)
      have h_cancel : (2 : ℝ) ^ ε * ((2 : ℝ) ^ ε * (n : ℝ) ^ ε)⁻¹ = ((n : ℝ) ^ ε)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two ε).ne', one_mul]
      exact h_cancel ▸ hmul

/-- Exact lower and upper polynomial decay rates for sequences bounded above and below by
polylogarithmic factors `c₁ n^{-α} (log(n + 1))^{β₁} ≤ x_n ≤ c₂ n^{-α} (log(n + 1))^{β₂}`. -/
theorem polylog_decay_rates {x : ℕ+ → ℝ} {α c₁ c₂ β₁ β₂ : ℝ}
    (hc₁ : 0 < c₁) (hx : ∀ n : ℕ+, 0 < x n)
    (h_ev : ∀ᶠ n : ℕ+ in atTop,
      c₁ * (n : ℝ) ^ (-α) * (Real.log ((n : ℝ) + 1)) ^ β₁ ≤ x n ∧
      x n ≤ c₂ * (n : ℝ) ^ (-α) * (Real.log ((n : ℝ) + 1)) ^ β₂) :
    lowerDecayRate x = ENNReal.ofReal α ∧ upperDecayRate x = ENNReal.ofReal α := by
  have h_low_ge : ENNReal.ofReal α ≤ lowerDecayRate x := by
    refine (ofReal_le_of_forall_pos_lt fun s hs hsα ↦
      le_lowerDecayRateTwo_of_tendsto hs.le ?_).trans
      (lowerDecayRateTwo_le_one fun n ↦ (hx n).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        rw [← mul_zero c₂]
        exact (tendsto_log_add_one_rpow_mul_rpow_neg β₂ (sub_pos.mpr hsα)).const_mul c₂)
      (Eventually.of_forall fun n ↦
        mul_nonneg (hx n).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    filter_upwards [h_ev] with n ⟨_, hupper⟩
    have hn_pos := pnat_cast_pos n
    calc x n * (n : ℝ) ^ s ≤
          c₂ * (n : ℝ) ^ (-α) * (Real.log ((n : ℝ) + 1)) ^ β₂ * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hupper (Real.rpow_nonneg hn_pos.le _)
      _ = c₂ * ((Real.log ((n : ℝ) + 1)) ^ β₂ * ((n : ℝ) ^ (-α) * (n : ℝ) ^ s)) := by ring
      _ = c₂ * ((Real.log ((n : ℝ) + 1)) ^ β₂ * (n : ℝ) ^ (-(α - s))) := by
        rw [← Real.rpow_add hn_pos]; congr 3; linarith
  have h_up_le : upperDecayRate x ≤ ENNReal.ofReal α := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases exists_between hb with ⟨a, ha_gt, ha_lt⟩
    set r : ℝ := a.toReal
    have ha_eq : ENNReal.ofReal r = a := ENNReal.ofReal_toReal (ne_top_of_lt ha_lt)
    have ha_gt' : ENNReal.ofReal α < ENNReal.ofReal r := ha_eq.symm ▸ ha_gt
    have hr_pos : 0 < r := pos_of_pos_ofReal (lt_of_le_of_lt zero_le ha_gt')
    have hε : 0 < r - α := sub_pos.mpr ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp ha_gt')
    have hev_ge : ∀ᶠ n : ℕ+ in atTop, c₁ ≤ x n * (n : ℝ) ^ r := by
      filter_upwards [h_ev, eventually_le_one_of_tendsto_zero
        (tendsto_log_add_one_rpow_mul_rpow_neg (-β₁) hε)] with n ⟨hlower, _⟩ hle1
      have hn_pos := pnat_cast_pos n
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by linarith [pnat_cast_ge_one n])
      have hprod_ge : 1 ≤ (Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ (r - α) := by
        have hpos_prod : 0 < (Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ (r - α) :=
          mul_pos (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_pos_of_pos hn_pos _)
        have hinv_eq : ((Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ (r - α))⁻¹ =
            (Real.log ((n : ℝ) + 1)) ^ (-β₁) * (n : ℝ) ^ (-(r - α)) := by
          rw [mul_inv, ← Real.rpow_neg hlog_pos.le, ← Real.rpow_neg hn_pos.le]
        simpa using inv_anti₀ (inv_pos.mpr hpos_prod) (hinv_eq.trans_le hle1)
      have h_one : (n : ℝ) ^ (-α) * (n : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      calc c₁ = c₁ * 1 := (mul_one c₁).symm
        _ ≤ c₁ * ((Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ (r - α)) :=
          mul_le_mul_of_nonneg_left hprod_ge hc₁.le
        _ = c₁ * ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) *
              (Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ (r - α) := by rw [h_one]; ring
        _ = c₁ * (n : ℝ) ^ (-α) * (Real.log ((n : ℝ) + 1)) ^ β₁ *
              ((n : ℝ) ^ α * (n : ℝ) ^ (r - α)) := by ring
        _ = c₁ * (n : ℝ) ^ (-α) * (Real.log ((n : ℝ) + 1)) ^ β₁ * (n : ℝ) ^ r := by
          rw [← Real.rpow_add hn_pos, add_sub_cancel]
        _ ≤ x n * (n : ℝ) ^ r := mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hn_pos.le _)
    rcases Filter.eventually_atTop.mp hev_ge with ⟨N, hN⟩
    let prefixSet : Finset ℕ := Finset.range ((N : ℕ) - 1)
    let f : ℕ+ → ℝ := fun n ↦ x n * (n : ℝ) ^ r
    have hex_c : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, c ≤ f n := by
      by_cases hpre : prefixSet.Nonempty
      · let g : ℕ → ℝ := fun k ↦ f ⟨k + 1, Nat.succ_pos k⟩
        refine ⟨min c₁ (prefixSet.inf' hpre g), lt_min hc₁ ?_, fun n ↦ ?_⟩
        · rw [Finset.lt_inf'_iff]
          exact fun k _ ↦ mul_pos (hx _) (Real.rpow_pos_of_pos (pnat_cast_pos _) _)
        · by_cases hnN : N ≤ n
          · exact (min_le_left _ _).trans (hN n hnN)
          · have hn_lt : (n : ℕ) < (N : ℕ) := Subtype.coe_lt_coe.mpr (lt_of_not_ge hnN)
            have hn_pos' : 1 ≤ (n : ℕ) := n.pos
            have hmem : (n : ℕ) - 1 ∈ prefixSet := by
              dsimp only [prefixSet]; rw [Finset.mem_range]; omega
            have hgeq : g ((n : ℕ) - 1) = f n := by
              dsimp [g]; congr 1; apply Subtype.ext; change (n : ℕ) - 1 + 1 = (n : ℕ); omega
            exact (min_le_right _ _).trans ((Finset.inf'_le g hmem).trans_eq hgeq)
      · rw [Finset.not_nonempty_iff_eq_empty] at hpre
        refine ⟨c₁, hc₁, fun n ↦ hN n ?_⟩
        by_contra! hnN
        have hn_lt : (n : ℕ) < (N : ℕ) := Subtype.coe_lt_coe.mpr hnN
        have hn_pos' : 1 ≤ (n : ℕ) := n.pos
        have hmem : (n : ℕ) - 1 ∈ prefixSet := by
          dsimp only [prefixSet]; rw [Finset.mem_range]; omega
        rw [hpre] at hmem; exact Finset.notMem_empty _ hmem
    exact (upperDecayRate_le_of_exists_pos_le hr_pos.le hex_c).trans (ha_eq.trans_le ha_lt.le)
  have h_le : lowerDecayRate x ≤ upperDecayRate x :=
    lowerDecayRate_le_upperDecayRate_of_nonneg fun n ↦ (hx n).le
  exact ⟨le_antisymm (h_le.trans h_up_le) h_low_ge, le_antisymm h_up_le (h_low_ge.trans h_le)⟩

private def blockStartNat : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ blockStartNat k + 1

private lemma one_le_blockStartNat (k : ℕ) : 1 ≤ blockStartNat k := by
  cases k <;> simp [blockStartNat]

private lemma k_add_one_le_blockStartNat : ∀ k : ℕ, k + 1 ≤ blockStartNat k
  | 0 => le_rfl
  | k + 1 => by
    have := lt_of_le_of_lt (k_add_one_le_blockStartNat k) Nat.lt_two_pow_self
    simp only [blockStartNat]; omega

private lemma blockStartNat_lt_succ (k : ℕ) : blockStartNat k < blockStartNat (k + 1) := by
  have := Nat.lt_two_pow_self (n := blockStartNat k); simp only [blockStartNat]; omega

private lemma blockStartNat_strictMono : StrictMono blockStartNat :=
  strictMono_nat_of_lt_succ blockStartNat_lt_succ

private lemma blockStartNat_le_of_le {j k : ℕ} (h : j ≤ k) : blockStartNat j ≤ blockStartNat k :=
  blockStartNat_strictMono.monotone h

private lemma exists_blockIndex (n : ℕ+) :
    ∃ k : ℕ, blockStartNat k ≤ (n : ℕ) ∧ (n : ℕ) < blockStartNat (k + 1) := by
  have hex : ∃ k : ℕ, (n : ℕ) < blockStartNat (k + 1) :=
    ⟨(n : ℕ), by have := k_add_one_le_blockStartNat ((n : ℕ) + 1); omega⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => exact n.pos
  | succ m => exact Nat.not_lt.mp (Nat.find_min hex (by omega))

private noncomputable def blockIndex (n : ℕ+) : ℕ := Classical.choose (exists_blockIndex n)

private lemma blockIndex_spec (n : ℕ+) :
    blockStartNat (blockIndex n) ≤ (n : ℕ) ∧ (n : ℕ) < blockStartNat (blockIndex n + 1) :=
  Classical.choose_spec (exists_blockIndex n)

private lemma blockIndex_eq_of_mem {n : ℕ+} {k : ℕ}
    (hlo : blockStartNat k ≤ (n : ℕ)) (hhi : (n : ℕ) < blockStartNat (k + 1)) :
    blockIndex n = k := by
  have ⟨hlo', hhi'⟩ := blockIndex_spec n
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hlt); omega
  · have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hgt); omega

/-- The 1-indexed block sequence `y_n = 2^{-n_k}` for `n ∈ [n_k, n_{k+1})`, where `n_1 = 1` and
`n_{k+1} = 2^{n_k} + 1`. -/
noncomputable def blockSeq (n : ℕ+) : ℝ := ((2 : ℝ) ^ blockStartNat (blockIndex n))⁻¹

private lemma blockSeq_at_mem {n : ℕ+} {k : ℕ}
    (hlo : blockStartNat k ≤ (n : ℕ)) (hhi : (n : ℕ) < blockStartNat (k + 1)) :
    blockSeq n = ((2 : ℝ) ^ blockStartNat k)⁻¹ := by
  unfold blockSeq; rw [blockIndex_eq_of_mem hlo hhi]

/-- The block sequence `blockSeq` is a non-increasing positive null sequence. -/
theorem blockSeq_isMonotonePosNullSeq : IsMonotonePosNullSeq blockSeq := by
  refine ⟨⟨fun n ↦ inv_pos.mpr (pow_pos zero_lt_two _), ?_⟩, ?_⟩
  · have htend_idx : Tendsto blockIndex atTop atTop := by
      rw [tendsto_atTop_atTop]
      refine fun K ↦ ⟨⟨blockStartNat K, one_le_blockStartNat K⟩, fun n hn ↦ ?_⟩
      by_contra! hlt
      have hhi := (blockIndex_spec n).2
      have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hlt)
      have hn' : blockStartNat K ≤ (n : ℕ) := hn; omega
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (blockStartNat_strictMono.tendsto_atTop.comp htend_idx))
  · intro m n hmn
    have hidx : blockIndex m ≤ blockIndex n := by
      by_contra! hlt
      have h1 := (blockIndex_spec m).1; have h2 := (blockIndex_spec n).2
      have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hlt)
      have hmn' : (m : ℕ) ≤ (n : ℕ) := hmn; omega
    unfold blockSeq
    exact inv_anti₀ (pow_pos zero_lt_two _)
      (pow_le_pow_right₀ one_le_two (blockStartNat_le_of_le hidx))

/-- The lower polynomial decay rate of `blockSeq` equals `1`. -/
theorem blockSeq_lowerDecayRate : lowerDecayRate blockSeq = 1 := by
  apply le_antisymm
  · rw [lowerDecayRate_eq_three blockSeq_isMonotonePosNullSeq]
    refine sSup_le ?_; rintro _ ⟨r, _, rfl, ⟨M, hM⟩⟩
    rw [ENNReal.ofReal_le_one]; by_contra! hr1
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (r - 1)) ^ blockStartNat k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr1))).comp blockStartNat_strictMono.tendsto_atTop
    rcases Filter.eventually_atTop.mp (htend.eventually_gt_atTop M) with ⟨K, hK⟩
    let m : ℕ+ := ⟨2 ^ blockStartNat K, pow_pos zero_lt_two _⟩
    have hm_hi : (m : ℕ) < blockStartNat (K + 1) := by
      simp only [m, PNat.mk_coe, blockStartNat]; omega
    have heval : blockSeq m * (m : ℝ) ^ r = ((2 : ℝ) ^ (r - 1)) ^ blockStartNat K := by
      rw [blockSeq_at_mem (le_of_lt Nat.lt_two_pow_self) hm_hi]
      simp only [m, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) (blockStartNat K), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (r - 1)), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hM_m : blockSeq m * (m : ℝ) ^ r ≤ M := hM ⟨m, rfl⟩
    rw [heval] at hM_m; exact not_lt_of_ge hM_m (hK K le_rfl)
  · rw [← ENNReal.ofReal_one]
    refine ofReal_le_of_forall_pos_lt fun α hα hα1 ↦ le_lowerDecayRate_of_summable hα ?_
    set q : ℝ := (2 : ℝ) ^ (1 - 1 / α)
    have hq_nonneg : 0 ≤ q := Real.rpow_nonneg zero_le_two _
    have hq_lt_one : q < 1 := by
      have h1 : 1 < 1 / α := (one_lt_div hα).mpr hα1
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hsum_geom : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq_nonneg hq_lt_one)
    let φ : ℕ → ℕ+ := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
    let f : ℕ → ℝ := fun m ↦ blockSeq (φ m) ^ (1 / α)
    have hf_nonneg : ∀ m : ℕ, 0 ≤ f m :=
      fun _ ↦ Real.rpow_nonneg (blockSeq_isMonotonePosNullSeq.nonneg _) _
    have hsum_nat : Summable f :=
      @summable_of_sum_range_le _ (∑' k : ℕ, q ^ (k + 1)) hf_nonneg fun N ↦ by
        let blockFinset : ℕ → Finset ℕ :=
          fun k ↦ Finset.Ico (blockStartNat k - 1) (blockStartNat (k + 1) - 1)
        have hsub : Finset.range N ⊆ (Finset.range (N + 1)).biUnion blockFinset := by
          intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_biUnion]
          set k := blockIndex (φ m); have hspec := blockIndex_spec (φ m)
          have hlo' : blockStartNat k ≤ m + 1 := hspec.1
          have hhi' : m + 1 < blockStartNat (k + 1) := hspec.2
          have hk_lt : k < N + 1 := by
            by_contra! hge
            have := blockStartNat_le_of_le hge; have := k_add_one_le_blockStartNat (N + 1); omega
          refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩ <;> omega
        have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint blockFinset := by
          intro j _ k _ hjk; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro m hmj hmk; rw [Finset.mem_Ico] at hmj hmk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hlt)
            have := one_le_blockStartNat (j + 1); have := one_le_blockStartNat k; omega
          · have := blockStartNat_le_of_le (Nat.add_one_le_iff.mpr hgt)
            have := one_le_blockStartNat (k + 1); have := one_le_blockStartNat j; omega
        calc ∑ m ∈ Finset.range N, f m ≤
              ∑ m ∈ (Finset.range (N + 1)).biUnion blockFinset, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nonneg _
          _ = ∑ k ∈ Finset.range (N + 1), ∑ m ∈ blockFinset k, f m := Finset.sum_biUnion hdisj
          _ ≤ ∑ k ∈ Finset.range (N + 1), q ^ (k + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hterm : ∀ m ∈ blockFinset k,
                f m = q ^ blockStartNat k / (2 : ℝ) ^ blockStartNat k := by
              intro m hm; rw [Finset.mem_Ico] at hm
              have h1 := one_le_blockStartNat k; have h2 := one_le_blockStartNat (k + 1)
              have hlo : blockStartNat k ≤ ((φ m : ℕ+) : ℕ) := by
                change blockStartNat k ≤ m + 1; omega
              have hhi : ((φ m : ℕ+) : ℕ) < blockStartNat (k + 1) := by
                change m + 1 < blockStartNat (k + 1); omega
              dsimp [f, q]
              rw [blockSeq_at_mem hlo hhi, ← Real.rpow_natCast (2 : ℝ) (blockStartNat k),
                ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast ((2 : ℝ) ^ (1 - 1 / α)), ← Real.rpow_mul zero_le_two,
                ← Real.rpow_sub zero_lt_two]
              congr 1; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((blockFinset k).card : ℝ) ≤ (2 : ℝ) ^ blockStartNat k := by
              have h1 := one_le_blockStartNat k; have h2 := Nat.zero_le (2 ^ blockStartNat k)
              have hcard_nat : (blockFinset k).card ≤ 2 ^ blockStartNat k := by
                change (Finset.Ico (blockStartNat k - 1) (2 ^ blockStartNat k + 1 - 1)).card ≤
                  2 ^ blockStartNat k
                rw [Nat.card_Ico]; omega
              exact_mod_cast hcard_nat
            calc ((blockFinset k).card : ℝ) * (q ^ blockStartNat k / (2 : ℝ) ^ blockStartNat k) ≤
                  (2 : ℝ) ^ blockStartNat k * (q ^ blockStartNat k / (2 : ℝ) ^ blockStartNat k) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = q ^ blockStartNat k := by
                field_simp [pow_ne_zero (blockStartNat k) (two_ne_zero : (2 : ℝ) ≠ 0)]
              _ ≤ q ^ (k + 1) :=
                pow_le_pow_of_le_one hq_nonneg hq_lt_one.le (k_add_one_le_blockStartNat k)
          _ ≤ ∑' k : ℕ, q ^ (k + 1) :=
            hsum_geom.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ pow_nonneg hq_nonneg _
    refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_; convert hsum_nat using 1; ext m; rfl

/-- The upper polynomial decay rate of `blockSeq` equals `⊤`. -/
theorem blockSeq_upperDecayRate : upperDecayRate blockSeq = ⊤ := by
  rw [upperDecayRate_def, sInf_eq_top]
  rintro a ⟨r, hr, rfl, c, hc, hle⟩; exfalso
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htend_y : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop := by
    have h_eq : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x : ℝ ↦ Real.exp (Real.log 2 * x) := by
      ext x; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    rw [h_eq]; exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlog2)
  have htend_scaled : Tendsto (fun x : ℝ ↦ (Real.log 2) ^ (-(r + 1)) *
      ((Real.log ((2 : ℝ) ^ x)) ^ (r + 1) * ((2 : ℝ) ^ x) ^ (-1 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_log_rpow_mul_rpow_neg (by positivity : 0 < r + 1) zero_lt_one).comp
      htend_y).const_mul ((Real.log 2) ^ (-(r + 1)))
  have hev1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  have htend_exp : Tendsto (fun x : ℝ ↦ x ^ r * (2 : ℝ) ^ (-x)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_scaled ?_ ?_
    · filter_upwards [hev1] with x hx1
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg zero_le_two _)
    · filter_upwards [hev1] with x hx1
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have h2x_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos zero_lt_two x
      have h_eq : (Real.log 2) ^ (-(r + 1)) *
          ((Real.log ((2 : ℝ) ^ x)) ^ (r + 1) * ((2 : ℝ) ^ x) ^ (-1 : ℝ)) =
          x ^ (r + 1) * (2 : ℝ) ^ (-x) := by
        rw [Real.log_rpow zero_lt_two, mul_comm x, Real.mul_rpow hlog2.le hx_pos.le,
          Real.rpow_neg_one, ← Real.rpow_neg zero_le_two]
        have h1 : (Real.log 2) ^ (-(r + 1)) * ((Real.log 2) ^ (r + 1) * x ^ (r + 1) *
            (2 : ℝ) ^ (-x)) =
            ((Real.log 2) ^ (-(r + 1)) * (Real.log 2) ^ (r + 1)) *
              (x ^ (r + 1) * (2 : ℝ) ^ (-x)) := by ring
        rw [h1, ← Real.rpow_add hlog2, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx1 (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg zero_le_two _)
  have htend_k : Tendsto (fun k : ℕ ↦
      (blockStartNat k : ℝ) ^ r * (2 : ℝ) ^ (-(blockStartNat k : ℝ))) atTop (nhds 0) :=
    htend_exp.comp (tendsto_natCast_atTop_atTop.comp blockStartNat_strictMono.tendsto_atTop)
  have hev_k : ∀ᶠ k : ℕ in atTop,
      (blockStartNat k : ℝ) ^ r * (2 : ℝ) ^ (-(blockStartNat k : ℝ)) < c := by
    filter_upwards [Metric.tendsto_nhds.mp htend_k c hc] with k hk
    rw [Real.dist_eq, sub_zero] at hk; exact (abs_lt.mp hk).2
  rcases Filter.eventually_atTop.mp hev_k with ⟨K, hK⟩
  let n : ℕ+ := ⟨blockStartNat K, one_le_blockStartNat K⟩
  have heval : blockSeq n * (n : ℝ) ^ r =
      (blockStartNat K : ℝ) ^ r * (2 : ℝ) ^ (-(blockStartNat K : ℝ)) := by
    rw [@blockSeq_at_mem n K le_rfl (blockStartNat_lt_succ K), mul_comm]
    simp only [n, PNat.mk_coe]
    rw [← Real.rpow_natCast (2 : ℝ) (blockStartNat K), ← Real.rpow_neg zero_le_two]
  have hle_n : c ≤ blockSeq n * (n : ℝ) ^ r := hle n
  rw [heval] at hle_n; exact not_lt_of_ge hle_n (hK K le_rfl)

/-- Remark (`HGW_L2_Approx_MCQMC2022_rev1.tex:478`, Korobov space): if `lam ≍ (j ↦ j^{-2α})`,
then `lowerDecayRate lam = ENNReal.ofReal (2 * α)` and
`upperDecayRate lam = ENNReal.ofReal (2 * α)` (in particular equal). -/
theorem korobov_decay_rates {lam : ℕ+ → ℝ} {α : ℝ}
    (h : AsympEq lam (fun j : ℕ+ ↦ (j : ℝ) ^ (-2 * α))) :
    lowerDecayRate lam = ENNReal.ofReal (2 * α) ∧
      upperDecayRate lam = ENNReal.ofReal (2 * α) := by
  rcases h with ⟨⟨c₂, hc₂, hle⟩, ⟨c₁, hc₁, hge⟩⟩
  have hpos : ∀ n : ℕ+, 0 < lam n := fun n ↦
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (pnat_cast_pos n) _)) (hge n)
  refine polylog_decay_rates (α := 2 * α) (c₁ := c₁) (c₂ := c₂) (β₁ := 0) (β₂ := 0) hc₁ hpos ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
  simp only [Real.rpow_zero, mul_one]
  rw [← neg_mul]
  exact ⟨hge n, hle n⟩

/-- Remark (`HGW_L2_Approx_MCQMC2022_rev1.tex:479`, classical Sobolev space): if
`lam ≍ (j ↦ j^{-2})`, then `lowerDecayRate lam = ENNReal.ofReal 2` and
`upperDecayRate lam = ENNReal.ofReal 2`. -/
theorem sobolev_decay_rates {lam : ℕ+ → ℝ}
    (h : AsympEq lam (fun j : ℕ+ ↦ (j : ℝ) ^ (-2 : ℝ))) :
    lowerDecayRate lam = ENNReal.ofReal 2 ∧ upperDecayRate lam = ENNReal.ofReal 2 := by
  simpa using korobov_decay_rates (α := 1) (by simpa using h)

/-- For `0 < r`, the Hermite polynomial-growth (PG) eigenvalue sequence `j ↦ ((j + 1) + 1)^{-r}`
(from `α_ν = (ν + 1)^r`, `λ_j = α_{j+1}⁻¹`) is a non-increasing positive null sequence. -/
theorem hermitePG_isMonotonePosNullSeq {r : ℝ} (hr : 0 < r) :
    IsMonotonePosNullSeq (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r)) := by
  refine ⟨⟨fun j ↦ Real.rpow_pos_of_pos (by positivity) _, ?_⟩, fun i j hij ↦ ?_⟩
  · have h_eq : (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r)) =
        fun j : ℕ+ ↦ ((j : ℝ) + 2) ^ (-r) := by
      ext j; congr 1; push_cast; ring
    rw [h_eq]
    exact (tendsto_rpow_neg_atTop hr).comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_pnat_cast_atTop)
  · have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hle : (((i : ℕ) + 1 : ℕ) + 1 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) := by
      push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hr.le)

/-- Remark (`HGW_L2_Approx_MCQMC2022_rev1.tex:481`, Hermite PG case): if `0 < r` (in particular
for `r > 1/2`) and `lam ≍ (j ↦ ((j + 1) + 1)^{-r})`, then `lowerDecayRate lam = ENNReal.ofReal r`
and `upperDecayRate lam = ENNReal.ofReal r`. -/
theorem hermitePG_decay_rates {lam : ℕ+ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : AsympEq lam (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r))) :
    lowerDecayRate lam = ENNReal.ofReal r ∧ upperDecayRate lam = ENNReal.ofReal r := by
  rcases h with ⟨⟨c₂, hc₂, hle⟩, ⟨c₁, hc₁, hge⟩⟩
  have hpos : ∀ n : ℕ+, 0 < lam n := fun n ↦
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) (hge n)
  refine polylog_decay_rates (α := r) (c₁ := c₁ * (3 : ℝ) ^ (-r)) (c₂ := c₂) (β₁ := 0) (β₂ := 0)
    (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) hpos ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
  have hn_pos := pnat_cast_pos n
  have hn_ge := pnat_cast_ge_one n
  have hn2_eq : (((n : ℕ) + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hlow_pow : (3 : ℝ) ^ (-r) * (n : ℝ) ^ (-r) ≤ (((n : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r) := by
    rw [hn2_eq, ← Real.mul_rpow zero_le_three hn_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hr.le)
  have hup_pow : (((n : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r) ≤ (n : ℝ) ^ (-r) := by
    rw [hn2_eq]
    exact Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (neg_nonpos.mpr hr.le)
  simp only [Real.rpow_zero, mul_one]
  refine ⟨?_, (hle n).trans (mul_le_mul_of_nonneg_left hup_pow hc₂.le)⟩
  calc c₁ * (3 : ℝ) ^ (-r) * (n : ℝ) ^ (-r) = c₁ * ((3 : ℝ) ^ (-r) * (n : ℝ) ^ (-r)) := by ring
    _ ≤ c₁ * (((n : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r) := mul_le_mul_of_nonneg_left hlow_pow hc₁.le
    _ ≤ lam n := hge n

/-- Exact decay rate statement for the Hermite PG eigenvalue sequence
`j ↦ ((j + 1) + 1)^{-r}` (`0 < r`, covering `r > 1/2`). -/
theorem hermitePG_exact_decay_rates {r : ℝ} (hr : 0 < r) :
    IsMonotonePosNullSeq (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r)) ∧
      lowerDecayRate (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r)) = ENNReal.ofReal r ∧
      upperDecayRate (fun j : ℕ+ ↦ (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ^ (-r)) = ENNReal.ofReal r :=
  ⟨hermitePG_isMonotonePosNullSeq hr, hermitePG_decay_rates hr (asympEq_refl _)⟩

private lemma tendsto_rpow_mul_rpow_neg_base {B q : ℝ} (hB : 1 < B) (hq : 0 < q) :
    Tendsto (fun y : ℝ ↦ y ^ q * B ^ (-y)) atTop (nhds 0) := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have htend_y : Tendsto (fun y : ℝ ↦ B ^ y) atTop atTop := by
    have h_eq : (fun y : ℝ ↦ B ^ y) = fun y : ℝ ↦ Real.exp (Real.log B * y) := by
      ext y; rw [Real.rpow_def_of_pos hB_pos, mul_comm]
    rw [h_eq]; exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlogB)
  have htend_scaled : Tendsto (fun y : ℝ ↦ (Real.log B) ^ (-(q + 1)) *
      ((Real.log (B ^ y)) ^ (q + 1) * (B ^ y) ^ (-1 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_log_rpow_mul_rpow_neg (by positivity : 0 < q + 1) zero_lt_one).comp
      htend_y).const_mul ((Real.log B) ^ (-(q + 1)))
  have hev1 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_scaled ?_ ?_
  · filter_upwards [hev1] with y hy1
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hB_pos.le _)
  · filter_upwards [hev1] with y hy1
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have h_eq : (Real.log B) ^ (-(q + 1)) *
        ((Real.log (B ^ y)) ^ (q + 1) * (B ^ y) ^ (-1 : ℝ)) =
        y ^ (q + 1) * B ^ (-y) := by
      rw [Real.log_rpow hB_pos, mul_comm y, Real.mul_rpow hlogB.le hy_pos.le,
        Real.rpow_neg_one, ← Real.rpow_neg hB_pos.le]
      have h1 : (Real.log B) ^ (-(q + 1)) * ((Real.log B) ^ (q + 1) * y ^ (q + 1) *
          B ^ (-y)) =
          ((Real.log B) ^ (-(q + 1)) * (Real.log B) ^ (q + 1)) *
            (y ^ (q + 1) * B ^ (-y)) := by ring
      rw [h1, ← Real.rpow_add hlogB, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hy1 (le_add_of_nonneg_right zero_le_one))
      (Real.rpow_nonneg hB_pos.le _)

/-- Stretched-exponential decay: if `1 < a`, `0 < r`, `0 < b`, `0 ≤ x n` for all `n : ℕ+`, and
`x ≲ (n ↦ a ^ (-r * n ^ b))`, then `lowerDecayRate x = ⊤` and `upperDecayRate x = ⊤`. -/
theorem stretchedExp_decay_rates {x : ℕ+ → ℝ} {a r b : ℝ} (ha : 1 < a) (hr : 0 < r) (hb : 0 < b)
    (hx_nonneg : ∀ n : ℕ+, 0 ≤ x n)
    (hle : AsympLe x (fun n : ℕ+ ↦ a ^ (-r * (n : ℝ) ^ b))) :
    lowerDecayRate x = ⊤ ∧ upperDecayRate x = ⊤ := by
  rcases hle with ⟨C, hC, hle_C⟩
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hB : 1 < a ^ r := Real.one_lt_rpow ha hr
  have htend_b : Tendsto (fun n : ℕ+ ↦ (n : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_pnat_cast_atTop
  have htend : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n : ℕ+ ↦ x n * (n : ℝ) ^ s) atTop (nhds 0) := by
    intro s hs
    have hq : 0 < (s + 1) / b := div_pos (by linarith) hb
    have htend_rhs :
        Tendsto (fun n : ℕ+ ↦ C * (((n : ℝ) ^ b) ^ ((s + 1) / b) * (a ^ r) ^ (-((n : ℝ) ^ b))))
          atTop (nhds 0) := by
      simpa [mul_zero] using ((tendsto_rpow_mul_rpow_neg_base hB hq).comp htend_b).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun n ↦ mul_nonneg (hx_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun n ↦ ?_
    have hn_pos := pnat_cast_pos n
    have hn_ge := pnat_cast_ge_one n
    have hpow_s : (n : ℝ) ^ s ≤ (n : ℝ) ^ (s + 1) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge (le_add_of_nonneg_right zero_le_one)
    have h1 : ((n : ℝ) ^ b) ^ ((s + 1) / b) = (n : ℝ) ^ (s + 1) := by
      rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hb.ne']
    have h2 : (a ^ r) ^ (-((n : ℝ) ^ b)) = a ^ (-r * (n : ℝ) ^ b) := by
      rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
    rw [h1, h2]
    calc x n * (n : ℝ) ^ s ≤ (C * a ^ (-r * (n : ℝ) ^ b)) * (n : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (hle_C n) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (C * a ^ (-r * (n : ℝ) ^ b)) * (n : ℝ) ^ (s + 1) :=
          mul_le_mul_of_nonneg_left hpow_s (mul_nonneg hC.le (Real.rpow_nonneg ha_pos.le _))
      _ = C * ((n : ℝ) ^ (s + 1) * a ^ (-r * (n : ℝ) ^ b)) := by ring
  have h2_top : lowerDecayRateTwo x = ⊤ := by
    by_contra hne
    have h_eq : ENNReal.ofReal (lowerDecayRateTwo x).toReal = lowerDecayRateTwo x :=
      ENNReal.ofReal_toReal hne
    have hm1_nonneg : 0 ≤ (lowerDecayRateTwo x).toReal + 1 :=
      add_nonneg ENNReal.toReal_nonneg zero_le_one
    have hle_m := le_lowerDecayRateTwo_of_tendsto hm1_nonneg (htend _ hm1_nonneg)
    have hle_r : (lowerDecayRateTwo x).toReal + 1 ≤ (lowerDecayRateTwo x).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      exact hle_m.trans h_eq.symm.le
    linarith
  have h1_top : lowerDecayRate x = ⊤ :=
    top_le_iff.mp (h2_top ▸ lowerDecayRateTwo_le_one hx_nonneg)
  exact ⟨h1_top, top_le_iff.mp (h1_top ▸ lowerDecayRate_le_upperDecayRate_of_nonneg hx_nonneg)⟩

/-- For `0 < b` and `0 < r`, the Hermite stretched-exponential (EG) eigenvalue sequence
`j ↦ 2^{-r (j + 1)^b}` (from `α_ν = 2^{r ν^b}`, `λ_j = α_{j+1}⁻¹`) is a non-increasing positive
null sequence. -/
theorem hermiteEG_isMonotonePosNullSeq {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IsMonotonePosNullSeq (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b)) := by
  refine ⟨⟨fun j ↦ Real.rpow_pos_of_pos zero_lt_two _, ?_⟩, fun i j hij ↦ ?_⟩
  · have hB : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr
    have htend_b : Tendsto (fun j : ℕ+ ↦ (j : ℝ) ^ b) atTop atTop :=
      (tendsto_rpow_atTop hb).comp tendsto_pnat_cast_atTop
    have htend_rhs : Tendsto (fun j : ℕ+ ↦ (j : ℝ) ^ b * ((2 : ℝ) ^ r) ^ (-((j : ℝ) ^ b)))
        atTop (nhds 0) := by
      convert (tendsto_rpow_mul_rpow_neg_base hB zero_lt_one).comp htend_b using 1
      ext j; simp [Real.rpow_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun j ↦ Real.rpow_nonneg zero_le_two _) fun j ↦ ?_
    have hj_pos := pnat_cast_pos j
    have hj_ge := pnat_cast_ge_one j
    have hj1_ge : (j : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : (j : ℝ) ^ b ≤ (((j : ℕ) + 1 : ℕ) : ℝ) ^ b :=
      Real.rpow_le_rpow hj_pos.le hj1_ge hb.le
    have hjb_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ b := Real.one_le_rpow hj_ge hb.le
    have hexp :
        (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b) ≤ ((2 : ℝ) ^ r) ^ (-((j : ℝ) ^ b)) := by
      rw [← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    calc (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b)
        ≤ 1 * ((2 : ℝ) ^ r) ^ (-((j : ℝ) ^ b)) := by rwa [one_mul]
      _ ≤ (j : ℝ) ^ b * ((2 : ℝ) ^ r) ^ (-((j : ℝ) ^ b)) :=
          mul_le_mul_of_nonneg_right hjb_ge1 (Real.rpow_nonneg (by positivity) _)
  · have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hle1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : (((i : ℕ) + 1 : ℕ) : ℝ) ^ b ≤ (((j : ℕ) + 1 : ℕ) : ℝ) ^ b :=
      Real.rpow_le_rpow (by positivity) hle1 hb.le
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- Remark (`HGW_L2_Approx_MCQMC2022_rev1.tex:481`, Hermite EG case): if `0 < b`, `0 < r`, and
`lam ≍ (j ↦ 2^{-r (j + 1)^b})`, then `lowerDecayRate lam = ⊤` and `upperDecayRate lam = ⊤`. -/
theorem hermiteEG_decay_rates {lam : ℕ+ → ℝ} {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (h : AsympEq lam (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b))) :
    lowerDecayRate lam = ⊤ ∧ upperDecayRate lam = ⊤ := by
  rcases h with ⟨h_le, ⟨c₁, hc₁, hge⟩⟩
  have hnonneg : ∀ j : ℕ+, 0 ≤ lam j := fun j ↦
    (mul_pos hc₁ (Real.rpow_pos_of_pos zero_lt_two _)).le.trans (hge j)
  have h_le' : AsympLe (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b))
      (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (j : ℝ) ^ b)) := by
    refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
    rw [one_mul]
    have hj_pos := pnat_cast_pos j
    have hj1_ge : (j : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : (j : ℝ) ^ b ≤ (((j : ℕ) + 1 : ℕ) : ℝ) ^ b :=
      Real.rpow_le_rpow hj_pos.le hj1_ge hb.le
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  exact stretchedExp_decay_rates one_lt_two hr hb hnonneg (asympLe_trans h_le h_le')

/-- Exact decay rate statement for the Hermite EG eigenvalue sequence
`j ↦ 2^{-r (j + 1)^b}` (`0 < b`, `0 < r`). -/
theorem hermiteEG_exact_decay_rates {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IsMonotonePosNullSeq (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b)) ∧
      lowerDecayRate (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b)) = ⊤ ∧
      upperDecayRate (fun j : ℕ+ ↦ (2 : ℝ) ^ (-r * (((j : ℕ) + 1 : ℕ) : ℝ) ^ b)) = ⊤ :=
  ⟨hermiteEG_isMonotonePosNullSeq hb hr, hermiteEG_decay_rates hb hr (asympEq_refl _)⟩

end Examples

end Papers.arxiv_2301_13177
