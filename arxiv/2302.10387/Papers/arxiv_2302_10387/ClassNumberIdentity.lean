module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.Taxonomy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
import Papers.arxiv_2302_10387.JellyfishGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurwitz Class Number Identities for the Finite-Field AGM (Theorem 1.1 and Remark 1.2)

This module proves **Theorem 1.1 (`thm: classnumber`)** (parts (1), (2)-repaired for prime
powers, and (2)-prime) and **Remark 1.2** of McSpirit and Ono (`arXiv:2302.10387`) under
standard Lean axioms:

1. **Trace-indexed double counting**: partitioning `squareParams F` by Frobenius trace
   `t ∈ agmTraceFinset F` yields `q = 3 + 4 * ∑ t ∈ agmTraceFinset F, traceIsoClassCount F h2 t`.
2. **Theorem 1.1(1) (`q ≡ 3 (mod 8)`)**: every appearing trace is ordinary, so `thm_hurwitz3mod8`
   gives `q = 3 + 4 * ∑ t ∈ agmOrdinaryTraceFinset F, H((4q - t^2) / 4)`.
3. **Theorem 1.1(2) repaired (`q ≡ 7 (mod 8)`)**: splitting off `t = 0` and applying
   `lemma_3_5_repaired` and `thm_hurwitz7mod8` gives
   `q = 3 + 4 * (h(-p) + ∑ t ∈ agmOrdinaryTraceFinset F, H((4q - t^2) / 4))`, specializing to
   `h(-q)` when `q = p` is prime.
4. **Remark 1.2 (unified prime formula)**: for prime `q = p ≡ 3 (mod 4)` (`p > 3`), `p ∣ t` with
   `t^2 ≤ 4p` forces `t = 0` and `H(p) = h(-p)`, unifying both cases mod `8`.

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 242–258): Theorem 1.1 and
  Remark 1.2.
* Section 4 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 473–479): proof of Theorem 1.1.
-/

public section

namespace Papers.arxiv_2302_10387

open TauCeti TauCeti.BurnsideMass WeierstrassCurve

/-! ### Part 1: Trace Index Sets and Paper-Condition Equivalences -/

/-- Any integer `t` satisfying `t^2 ≤ 4 * q` lies in `[-2 * q, 2 * q]`. -/
theorem mem_Icc_of_sq_le_four_mul {q : ℕ} {t : ℤ} (ht : t ^ 2 ≤ 4 * (q : ℤ)) :
    t ∈ Finset.Icc (-2 * (q : ℤ)) (2 * (q : ℤ)) := by
  rw [Finset.mem_Icc]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [CharP.cast_eq_zero, mul_zero] at ht ⊢
    have ht0 : t = 0 := sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg t))
    subst ht0
    exact ⟨le_rfl, le_rfl⟩
  · have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq0
    have hsq : t ^ 2 ≤ (2 * (q : ℤ)) ^ 2 := by nlinarith
    constructor <;> nlinarith

/-- Finite set of Frobenius traces appearing among AGM square Legendre curves over `F`:
`t^2 ≤ 4 * q`, `8 ∣ q + 1 - t`, and `(p ∤ t ∨ t = 0)`. -/
noncomputable def agmTraceFinset (F : Type*) [Field F] [Finite F] : Finset ℤ :=
  let _ : Fintype F := Fintype.ofFinite F
  (Finset.Icc (-2 * (Fintype.card F : ℤ)) (2 * (Fintype.card F : ℤ))).filter
    (fun t ↦ t ^ 2 ≤ 4 * (Fintype.card F : ℤ) ∧
      (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - t ∧
      (¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ t = 0))

/-- Unapplied definition of `agmTraceFinset`. -/
theorem agmTraceFinset_def (F : Type*) [Field F] [Finite F] :
    agmTraceFinset F =
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t ↦ t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧
          (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
          (¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ t = 0)) := by
  let _ : Fintype F := Fintype.ofFinite F
  simp only [agmTraceFinset, Nat.card_eq_fintype_card]

/-- Membership characterization for `agmTraceFinset F`. -/
@[simp]
theorem mem_agmTraceFinset {F : Type*} [Field F] [Finite F] {t : ℤ} :
    t ∈ agmTraceFinset F ↔
      t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
        (¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ t = 0) := by
  rw [agmTraceFinset_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_Icc_of_sq_le_four_mul h.1, h⟩⟩

/-- Finite set of ordinary Frobenius traces appearing among AGM square Legendre curves over `F`:
`t^2 ≤ 4 * q`, `8 ∣ q + 1 - t`, and `p ∤ t`. -/
noncomputable def agmOrdinaryTraceFinset (F : Type*) [Field F] [Finite F] : Finset ℤ :=
  (agmTraceFinset F).filter (fun t ↦ ¬ ((ringChar F : ℕ) : ℤ) ∣ t)

/-- Unapplied definition of `agmOrdinaryTraceFinset`. -/
theorem agmOrdinaryTraceFinset_def (F : Type*) [Field F] [Finite F] :
    agmOrdinaryTraceFinset F =
      (agmTraceFinset F).filter (fun t ↦ ¬ ((ringChar F : ℕ) : ℤ) ∣ t) := by
  rfl

/-- Membership characterization for `agmOrdinaryTraceFinset F`. -/
@[simp]
theorem mem_agmOrdinaryTraceFinset {F : Type*} [Field F] [Finite F] {t : ℤ} :
    t ∈ agmOrdinaryTraceFinset F ↔
      t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
        ¬ ((ringChar F : ℕ) : ℤ) ∣ t := by
  rw [agmOrdinaryTraceFinset_def, Finset.mem_filter, mem_agmTraceFinset]
  exact ⟨fun ⟨⟨ht, h8, _⟩, hord⟩ ↦ ⟨ht, h8, hord⟩,
    fun ⟨ht, h8, hord⟩ ↦ ⟨⟨ht, h8, Or.inl hord⟩, hord⟩⟩

/-- Equivalence between `|t| ≤ 2√q` in `ℝ` and `t^2 ≤ 4 * q` in `ℤ`. -/
theorem abs_le_two_mul_sqrt_iff_sq_le (q : ℕ) (t : ℤ) :
    |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) ↔ t ^ 2 ≤ 4 * (q : ℤ) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hrhs : 0 ≤ 2 * Real.sqrt (q : ℝ) := by positivity
  rw [← sq_le_sq₀ (abs_nonneg (t : ℝ)) hrhs, sq_abs, mul_pow, Real.sq_sqrt hq0]
  norm_num
  exact_mod_cast Iff.rfl

private lemma coprime_natAbs_pow_iff_not_dvd {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (t : ℤ) :
    Nat.Coprime t.natAbs (p ^ r) ↔ ¬ ((p : ℕ) : ℤ) ∣ t := by
  rw [Nat.coprime_pow_right_iff hr, Nat.coprime_comm, hp.coprime_iff_not_dvd, Int.natCast_dvd]

/-- For a finite field `F` with `(ringChar F).Prime`, `Nat.Coprime t.natAbs (Nat.card F)` is
equivalent to `¬ ((ringChar F : ℕ) : ℤ) ∣ t`. -/
theorem coprime_natAbs_card_iff_not_dvd {F : Type*} [Field F] [Finite F]
    (hp : (ringChar F).Prime) (t : ℤ) :
    Nat.Coprime t.natAbs (Nat.card F) ↔ ¬ ((ringChar F : ℕ) : ℤ) ∣ t := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨r, _, hr_card⟩ := FiniteField.card F (ringChar F)
  have hcard : Nat.card F = (ringChar F) ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card, hr_card]
  rw [hcard]
  exact coprime_natAbs_pow_iff_not_dvd hp r.pos t

private lemma emod_eight_eq_iff_eight_dvd_sub (q : ℕ) (t : ℤ) :
    t % 8 = ((q : ℤ) + 1) % 8 ↔ (8 : ℤ) ∣ (q : ℤ) + 1 - t := by
  rw [Int.dvd_iff_emod_eq_zero]; omega

/-! ### Part 2: Double-Counting `squareParams F` by Frobenius Trace and Isomorphism Class -/

private lemma three_ne_zero_of_lt_ringChar {F : Type*} [Field F] (hp3 : 3 < ringChar F) :
    (3 : F) ≠ 0 := by
  have _ : CharP F (ringChar F) := ringChar.charP F
  intro h3
  have hdvd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mp (by norm_cast)
  have hle : ringChar F ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- When `|F| ≡ 3 (mod 4)`, `2 * (squareParams F).ncard = Nat.card F - 3`. -/
theorem two_mul_ncard_squareParams {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) :
    2 * (squareParams F).ncard = Nat.card F - 3 := by
  rw [Set.ncard_def]
  exact two_mul_squareParam_card hq4

/-- For `|F| ≡ 3 (mod 4)`, `3 ≠ 0`, and any `t : ℤ`, the number of square parameters whose curve
`E_λ` has Frobenius trace `t` equals `2 * traceIsoClassCount F h2 t`. -/
theorem ncard_squareParams_trace_eq {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) (t : ℤ) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    { lam : F | lam ∈ squareParams F ∧ (legendreCurve lam).frobeniusTrace = t }.ncard =
      2 * traceIsoClassCount F h2 t := by
  classical
  intro h2
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq4
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite (IsoClass F) := finite_isoClass F
  let _ : Fintype (IsoClass F) := Fintype.ofFinite (IsoClass F)
  let Sfin : Finset F :=
    Finset.univ.filter (fun lam ↦ lam ∈ squareParams F ∧ (legendreCurve lam).frobeniusTrace = t)
  let Cfin : Finset (IsoClass F) := Finset.univ.filter (fun c ↦ c ∈ agmIsoClasses F h2 t)
  let fibC : IsoClass F → Finset F := fun c ↦
    Sfin.filter (fun lam ↦ ∃ h : lam ∈ squareParams F,
      legendreIsoClass h2 (mem_squareParams.mp h).2.1 (mem_squareParams.mp h).2.2 = c)
  have hS_biUnion_C : Sfin = Cfin.biUnion fibC := by
    ext lam
    simp only [Sfin, Cfin, fibC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_agmIsoClasses]
    constructor
    · rintro ⟨hlam, htr⟩
      have hlam' := mem_squareParams.mp hlam
      refine ⟨legendreIsoClass h2 hlam'.2.1 hlam'.2.2,
        ⟨?_, lam, hlam'.1, hlam'.2.1, hlam'.2.2, rfl⟩, ⟨hlam, htr⟩, hlam, rfl⟩
      rw [legendreIsoClass_frobeniusTrace]; exact htr
    · rintro ⟨_, _, ⟨hlam, htr⟩, _⟩; exact ⟨hlam, htr⟩
  have hdisj_C : (Cfin : Set (IsoClass F)).PairwiseDisjoint fibC := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro lam h₁ h₂
    simp only [fibC, Finset.mem_filter] at h₁ h₂
    rcases h₁.2 with ⟨_, rfl⟩
    rcases h₂.2 with ⟨_, hc₂⟩
    exact hne hc₂
  have hfibC_card : ∀ c ∈ Cfin, (fibC c).card = 2 := by
    intro c hc
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_agmIsoClasses] at hc
    rcases hc with ⟨hc_tr, lam₀, hsq₀, h0₀, h1₀, rfl⟩
    have hlam₀ : lam₀ ∈ squareParams F := mem_squareParams.mpr ⟨hsq₀, h0₀, h1₀⟩
    have hset_fib : (fibC (legendreIsoClass h2 h0₀ h1₀) : Set F) =
        {lam' : F | ∃ h' : lam' ∈ squareParams F,
          legendreIsoClass h2 (mem_squareParams.mp h').2.1 (mem_squareParams.mp h').2.2 =
            legendreIsoClass h2 h0₀ h1₀} := by
      ext lam'
      simp only [Finset.mem_coe, fibC, Sfin, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, h', heq⟩ ↦ ⟨h', heq⟩, fun ⟨h', heq⟩ ↦ ⟨⟨h', ?_⟩, h', heq⟩⟩
      have htr_eq := congrArg IsoClass.frobeniusTrace heq
      rw [legendreIsoClass_frobeniusTrace, legendreIsoClass_frobeniusTrace] at htr_eq
      rw [htr_eq, ← legendreIsoClass_frobeniusTrace h2 h0₀ h1₀]
      exact hc_tr
    rw [← Set.ncard_coe_finset, hset_fib]
    exact (card_squareParams_isoClass_eq_two hnsq h3 hlam₀).2
  have hS_card : Sfin.card = 2 * traceIsoClassCount F h2 t := by
    rw [hS_biUnion_C, Finset.card_biUnion hdisj_C, Finset.sum_congr rfl hfibC_card,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [traceIsoClassCount_def, ← Set.ncard_coe_finset]
    congr 1; ext c; simp [Cfin]
  rw [← hS_card, ← Set.ncard_coe_finset]
  congr 1; ext lam; simp [Sfin]

/-- Partitioning `squareParams F` by trace yields
`(squareParams F).ncard = 2 * ∑ t ∈ agmTraceFinset F, traceIsoClassCount F h2 t`. -/
theorem card_squareParams_eq_sum_traceIsoClassCount {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (h3 : (3 : F) ≠ 0) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    (squareParams F).ncard = 2 * ∑ t ∈ agmTraceFinset F, traceIsoClassCount F h2 t := by
  classical
  intro h2
  let _ : Fintype F := Fintype.ofFinite F
  let sqFin : Finset F := Finset.univ.filter (fun lam ↦ lam ∈ squareParams F)
  let traceFiber : ℤ → Finset F := fun t ↦
    sqFin.filter (fun lam ↦ (legendreCurve lam).frobeniusTrace = t)
  have hsq_eq : sqFin = (agmTraceFinset F).biUnion traceFiber := by
    ext lam
    simp only [sqFin, traceFiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_agmTraceFinset]
    constructor
    · intro hlam
      set t := (legendreCurve lam).frobeniusTrace
      have hlam' := mem_squareParams.mp hlam
      have hne : (agmIsoClasses F h2 t).Nonempty :=
        ⟨legendreIsoClass h2 hlam'.2.1 hlam'.2.2, (mem_agmIsoClasses h2 t).mpr
          ⟨legendreIsoClass_frobeniusTrace h2 hlam'.2.1 hlam'.2.2,
            lam, hlam'.1, hlam'.2.1, hlam'.2.2, rfl⟩⟩
      exact ⟨t, (agmIsoClasses_nonempty_iff hq4 hp t).mp hne, hlam, rfl⟩
    · rintro ⟨_, _, hlam, _⟩; exact hlam
  have hdisj : (agmTraceFinset F : Set ℤ).PairwiseDisjoint traceFiber := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro lam h₁ h₂
    simp only [traceFiber, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hfib_card : ∀ t : ℤ, (traceFiber t).card = 2 * traceIsoClassCount F h2 t := by
    intro t
    rw [← ncard_squareParams_trace_eq hq4 h3 t, ← Set.ncard_coe_finset]
    congr 1; ext lam; simp [traceFiber, sqFin]
  calc (squareParams F).ncard
      = sqFin.card := by rw [← Set.ncard_coe_finset]; congr 1; ext lam; simp [sqFin]
    _ = ∑ t ∈ agmTraceFinset F, (traceFiber t).card := by rw [hsq_eq, Finset.card_biUnion hdisj]
    _ = ∑ t ∈ agmTraceFinset F, 2 * traceIsoClassCount F h2 t :=
          Finset.sum_congr rfl fun t _ ↦ hfib_card t
    _ = 2 * ∑ t ∈ agmTraceFinset F, traceIsoClassCount F h2 t := (Finset.mul_sum _ _ _).symm

/-- Trace-grouped counting identity for `q = Nat.card F` (`|F| ≡ 3 (mod 4)`, `3 < ringChar F`):
`(Nat.card F : ℚ) = 3 + 4 * ∑ t ∈ agmTraceFinset F, (traceIsoClassCount F h2 t : ℚ)`. -/
theorem card_eq_three_add_four_mul_sum_traceIsoClassCount {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    (Nat.card F : ℚ) = 3 + 4 * ∑ t ∈ agmTraceFinset F, (traceIsoClassCount F h2 t : ℚ) := by
  intro h2
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_lt_ringChar hp3
  have h2sq := two_mul_ncard_squareParams hq4
  have hsum := card_squareParams_eq_sum_traceIsoClassCount hq4 hp h3
  have hnat : Nat.card F = 3 + 4 * ∑ t ∈ agmTraceFinset F, traceIsoClassCount F h2 t := by
    omega
  exact_mod_cast hnat

/-! ### Part 3: Theorem 1.1 (`thm: classnumber`), Parts (1) and (2)-Repaired -/

/-- When `|F| ≡ 3 (mod 8)`, every appearing trace is ordinary:
`agmTraceFinset F = agmOrdinaryTraceFinset F`. -/
theorem agmTraceFinset_eq_ordinary_of_mod_three_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) :
    agmTraceFinset F = agmOrdinaryTraceFinset F := by
  ext t
  rw [mem_agmTraceFinset, mem_agmOrdinaryTraceFinset]
  constructor
  · rintro ⟨ht, h8, hord | rfl⟩
    · exact ⟨ht, h8, hord⟩
    · exfalso; omega
  · rintro ⟨ht, h8, hord⟩
    exact ⟨ht, h8, Or.inl hord⟩

/-- When `|F| ≡ 7 (mod 8)`, `agmTraceFinset F = insert 0 (agmOrdinaryTraceFinset F)` with
`0 ∉ agmOrdinaryTraceFinset F`. -/
theorem agmTraceFinset_eq_insert_zero_ordinary_of_mod_seven_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) :
    agmTraceFinset F = insert 0 (agmOrdinaryTraceFinset F) ∧
      0 ∉ agmOrdinaryTraceFinset F := by
  refine ⟨?_, by simp [mem_agmOrdinaryTraceFinset]⟩
  ext t
  rw [Finset.mem_insert, mem_agmTraceFinset, mem_agmOrdinaryTraceFinset]
  constructor
  · rintro ⟨ht, h8, hord | rfl⟩
    · exact Or.inr ⟨ht, h8, hord⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨ht, h8, hord⟩)
    · exact ⟨by norm_num, by omega, Or.inr rfl⟩
    · exact ⟨ht, h8, Or.inl hord⟩

private lemma traceIsoClassCount_eq_hurwitz_of_mem_ordinary {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) {t : ℤ}
    (ht : t ∈ agmOrdinaryTraceFinset F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    (traceIsoClassCount F h2 t : ℚ) =
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat := by
  intro h2
  rcases mem_agmOrdinaryTraceFinset.mp ht with ⟨ht_le, h8, hord⟩
  have ht0 : t ≠ 0 := fun h ↦ hord (h ▸ dvd_zero _)
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq4
  rw [← traceJCount_eq_traceIsoClassCount_of_ne_zero h2 hnsq ht0]
  exact (hurwitz_eq_traceJCount_of_ordinary hq4 hp ht_le hord h8).1.symm

/-- **Theorem 1.1(1) (`thm: classnumber`)**: when `|F| ≡ 3 (mod 8)` and `p = ringChar F > 3` is
prime, `q = 3 + 4 * ∑ t ∈ agmOrdinaryTraceFinset F, H((4q - t^2) / 4)`. -/
theorem thm_classnumber_three_mod_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ∑ t ∈ agmOrdinaryTraceFinset F,
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat := by
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hcard := card_eq_three_add_four_mul_sum_traceIsoClassCount hq4 hp hp3
  dsimp only at hcard
  rw [agmTraceFinset_eq_ordinary_of_mod_three_eight hq8] at hcard
  rw [hcard]
  congr 2
  exact Finset.sum_congr rfl fun t ht ↦ traceIsoClassCount_eq_hurwitz_of_mem_ordinary hq4 hp ht

/-- **Theorem 1.1(2) (`thm: classnumber`), repaired**: when `|F| ≡ 7 (mod 8)` and `p = ringChar F`
is prime (`3 < p`),
`q = 3 + 4 * (h(-p) + ∑ t ∈ agmOrdinaryTraceFinset F, H((4q - t^2) / 4))`. -/
theorem thm_classnumber_seven_mod_eight_repaired {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ((quadClassNumber (ringChar F) : ℚ) +
      ∑ t ∈ agmOrdinaryTraceFinset F,
        TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat) := by
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hcard := card_eq_three_add_four_mul_sum_traceIsoClassCount hq4 hp hp3
  dsimp only at hcard
  obtain ⟨hins, hnotmem⟩ := agmTraceFinset_eq_insert_zero_ordinary_of_mod_seven_eight hq8
  rw [hins, Finset.sum_insert hnotmem] at hcard
  have h35 := (lemma_3_5_repaired hq8 hp).1
  rw [hcard, h35]
  congr 3
  exact Finset.sum_congr rfl fun t ht ↦ traceIsoClassCount_eq_hurwitz_of_mem_ordinary hq4 hp ht

/-- Equivalence between `agmOrdinaryTraceFinset F` and the literal paper filter using
`|t| ≤ 2√q`, `Nat.Coprime t.natAbs q`, and `t % 8 = (q + 1) % 8`. -/
theorem agmOrdinaryTraceFinset_eq_paperFilter {F : Type*} [Field F] [Finite F]
    (hp : (ringChar F).Prime)
    [DecidablePred (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (Nat.card F : ℝ) ∧
      Nat.Coprime t.natAbs (Nat.card F) ∧ t % 8 = ((Nat.card F : ℤ) + 1) % 8)] :
    agmOrdinaryTraceFinset F =
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (Nat.card F : ℝ) ∧
          Nat.Coprime t.natAbs (Nat.card F) ∧ t % 8 = ((Nat.card F : ℤ) + 1) % 8) := by
  ext t
  rw [mem_agmOrdinaryTraceFinset, Finset.mem_filter]
  constructor
  · rintro ⟨ht_le, h8, hord⟩
    exact ⟨mem_Icc_of_sq_le_four_mul ht_le,
      (abs_le_two_mul_sqrt_iff_sq_le (Nat.card F) t).mpr ht_le,
      (coprime_natAbs_card_iff_not_dvd hp t).mpr hord,
      (emod_eight_eq_iff_eight_dvd_sub (Nat.card F) t).mpr h8⟩
  · rintro ⟨_, ht_sqrt, hcop, hmod⟩
    exact ⟨(abs_le_two_mul_sqrt_iff_sq_le (Nat.card F) t).mp ht_sqrt,
      (emod_eight_eq_iff_eight_dvd_sub (Nat.card F) t).mp hmod,
      (coprime_natAbs_card_iff_not_dvd hp t).mp hcop⟩

/-- Literal `Real.sqrt` + `Nat.Coprime` formulation of **Theorem 1.1(1)**. -/
theorem thm_classnumber_three_mod_eight_sqrt {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (Nat.card F : ℝ) ∧
          Nat.Coprime t.natAbs (Nat.card F) ∧ t % 8 = ((Nat.card F : ℤ) + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat := by
  rw [thm_classnumber_three_mod_eight hq8 hp hp3]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  let _ := Classical.propDecidable
  exact agmOrdinaryTraceFinset_eq_paperFilter hp

/-- Prime-power `[CharP F p]` wrapper for **Theorem 1.1(1)** (`q = p^r ≡ 3 (mod 8)`, `p > 3`). -/
theorem thm_classnumber_three_mod_eight_of_primePow {F : Type*} [Field F] [Finite F]
    {p r : ℕ} [CharP F p] (hp : p.Prime) (hp3 : 3 < p) (hq : Nat.card F = p ^ r)
    (hq8 : p ^ r % 8 = 3) :
    (p : ℚ) ^ r = 3 + 4 * ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * ((p : ℤ) ^ r)) (2 * ((p : ℤ) ^ r))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt ((p : ℝ) ^ r) ∧
          Nat.Coprime t.natAbs (p ^ r) ∧ t % 8 = ((p : ℤ) ^ r + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * ((p : ℤ) ^ r) - t ^ 2) / 4).toNat := by
  have hrc : ringChar F = p := ringChar.eq F p
  have h := thm_classnumber_three_mod_eight_sqrt (hq ▸ hq8) (hrc ▸ hp) (hrc ▸ hp3)
  rw [hq] at h
  push_cast at h ⊢
  rw [h]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]

/-- Literal `Real.sqrt` + `Nat.Coprime` formulation of **Theorem 1.1(2), repaired**. -/
theorem thm_classnumber_seven_mod_eight_repaired_sqrt {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ((quadClassNumber (ringChar F) : ℚ) + ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (Nat.card F : ℝ) ∧
          Nat.Coprime t.natAbs (Nat.card F) ∧ t % 8 = ((Nat.card F : ℤ) + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat) := by
  rw [thm_classnumber_seven_mod_eight_repaired hq8 hp hp3]
  congr 3
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  let _ := Classical.propDecidable
  exact agmOrdinaryTraceFinset_eq_paperFilter hp

/-- Prime-power `[CharP F p]` wrapper for **Theorem 1.1(2), repaired** (`q = p^r ≡ 7 (mod 8)`,
`p > 3`). -/
theorem thm_classnumber_seven_mod_eight_repaired_of_primePow {F : Type*} [Field F] [Finite F]
    {p r : ℕ} [CharP F p] (hp : p.Prime) (hp3 : 3 < p) (hq : Nat.card F = p ^ r)
    (hq8 : p ^ r % 8 = 7) :
    (p : ℚ) ^ r = 3 + 4 * ((quadClassNumber p : ℚ) + ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * ((p : ℤ) ^ r)) (2 * ((p : ℤ) ^ r))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt ((p : ℝ) ^ r) ∧
          Nat.Coprime t.natAbs (p ^ r) ∧ t % 8 = ((p : ℤ) ^ r + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * ((p : ℤ) ^ r) - t ^ 2) / 4).toNat) := by
  have hrc : ringChar F = p := ringChar.eq F p
  have h := thm_classnumber_seven_mod_eight_repaired_sqrt (hq ▸ hq8) (hrc ▸ hp) (hrc ▸ hp3)
  rw [hq, hrc] at h
  push_cast at h ⊢
  rw [h]
  congr 3
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]

/-! ### Part 4: Theorem 1.1(2) Prime Specialization and Remark 1.2 -/

/-- For any prime `p > 3`, `TauCeti.hurwitzClassNumber p = (quadClassNumber p : ℚ)`. -/
theorem hurwitzClassNumber_prime_eq_quadClassNumber_of_three_lt {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    TauCeti.hurwitzClassNumber p = (quadClassNumber p : ℚ) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [TauCeti.hurwitzClassNumber_eq_sum_card_primitiveReducedForms hp0]
  have hfilt : p.divisors.filter (fun g ↦ g ^ 2 ∣ p) = {1} := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    refine ⟨?_, fun hg ↦ hg ▸ ⟨⟨one_dvd p, hp0⟩, one_dvd p⟩⟩
    rintro ⟨_, hg2⟩
    have hg_dvd : g ∣ p := dvd_trans (dvd_pow_self g two_ne_zero) hg2
    rcases (Nat.dvd_prime hp).mp hg_dvd with rfl | hgp
    · rfl
    · rw [hgp] at hg2
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hg2
      nlinarith [hp.two_le]
  rw [hfilt, Finset.sum_singleton, one_pow, Nat.div_one,
    ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (fun h4 ↦ absurd (h4 ▸ hp) (by decide)), quadClassNumber_def]
  ring

/-- For any prime `p ≡ 7 (mod 8)`, `TauCeti.hurwitzClassNumber p = (quadClassNumber p : ℚ)`. -/
theorem hurwitzClassNumber_prime_eq_quadClassNumber {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7) :
    TauCeti.hurwitzClassNumber p = (quadClassNumber p : ℚ) :=
  hurwitzClassNumber_prime_eq_quadClassNumber_of_three_lt hp (by have := hp.two_le; omega)

/-- **Theorem 1.1(2) (`thm: classnumber`), prime case**: when `|F| = p ≡ 7 (mod 8)` is prime
(`3 < p`), the identity uses `h(-q)`:
`q = 3 + 4 * (h(-q) + ∑ t ∈ agmOrdinaryTraceFinset F, H((4q - t^2) / 4))`. -/
theorem thm_classnumber_seven_mod_eight_prime {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F)
    (hprime : Nat.card F = ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ((quadClassNumber (Nat.card F) : ℚ) +
      ∑ t ∈ agmOrdinaryTraceFinset F,
        TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat) := by
  have h := thm_classnumber_seven_mod_eight_repaired hq8 hp hp3
  simpa only [hprime] using h

/-- `[CharP F p]` prime specialization of **Theorem 1.1(2)** with literal `Real.sqrt` and
`Nat.Coprime`. -/
theorem thm_classnumber_seven_mod_eight_of_prime {F : Type*} [Field F] [Finite F]
    {p : ℕ} [CharP F p] (hp : p.Prime) (hp3 : 3 < p) (hq : Nat.card F = p)
    (hp8 : p % 8 = 7) :
    (p : ℚ) = 3 + 4 * ((quadClassNumber p : ℚ) + ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * (p : ℤ)) (2 * (p : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) ∧
          Nat.Coprime t.natAbs p ∧ t % 8 = ((p : ℤ) + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * (p : ℤ) - t ^ 2) / 4).toNat) := by
  have h := thm_classnumber_seven_mod_eight_repaired_of_primePow (r := 1) hp hp3
    (by simpa using hq) (by simpa using hp8)
  simp only [pow_one] at h
  rw [h]; congr 3; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, Finset.mem_Icc]

/-- **Remark 1.2**: for any finite field `F` of prime cardinality `q = p ≡ 3 (mod 4)` (`p > 3`),
both cases `q ≡ 3 (mod 8)` and `q ≡ 7 (mod 8)` share the single Hurwitz sum without `(t, q) = 1`:
`q = 3 + 4 * ∑_{|t| ≤ 2√q, t ≡ q+1 (8)} H((4q - t^2) / 4)`. -/
theorem remark_1_2_same_form_prime {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F)
    (hprime : Nat.card F = ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ∑ t ∈
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t ↦ t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t),
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat := by
  set S := (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
    (fun t ↦ t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t)
  have hp5 : (5 : ℤ) ≤ ringChar F := by
    have := hp.eq_two_or_odd; exact_mod_cast (by omega : 5 ≤ ringChar F)
  have hS_eq_trace : S = agmTraceFinset F := by
    ext t
    simp only [S, Finset.mem_filter, mem_agmTraceFinset]
    refine ⟨?_, fun ⟨ht_le, h8, _⟩ ↦ ⟨mem_Icc_of_sq_le_four_mul ht_le, ht_le, h8⟩⟩
    rintro ⟨_, ht_le, h8⟩
    refine ⟨ht_le, h8, ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inr ht0
    · left
      rintro ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun h0 ↦ ht0 (by rw [hk, h0, mul_zero])
      have hk1 : 1 ≤ k ^ 2 := by rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h | h <;> nlinarith
      have htsq : t ^ 2 = (ringChar F : ℤ) ^ 2 * k ^ 2 := by rw [hk]; ring
      have hp_le : (ringChar F : ℤ) ^ 2 ≤ 4 * (Nat.card F : ℤ) := by nlinarith
      rw [hprime] at hp_le
      nlinarith
  rcases (by omega : Nat.card F % 8 = 3 ∨ Nat.card F % 8 = 7) with hq8 | hq8
  · rw [hS_eq_trace, agmTraceFinset_eq_ordinary_of_mod_three_eight hq8]
    exact thm_classnumber_three_mod_eight hq8 hp hp3
  · obtain ⟨hins, hnotmem⟩ := agmTraceFinset_eq_insert_zero_ordinary_of_mod_seven_eight hq8
    rw [hS_eq_trace, hins, Finset.sum_insert hnotmem]
    have harg : ((4 * (Nat.card F : ℤ) - (0 : ℤ) ^ 2) / 4).toNat = Nat.card F := by omega
    rw [harg, hprime, hurwitzClassNumber_prime_eq_quadClassNumber hp (hprime ▸ hq8), ← hprime]
    exact thm_classnumber_seven_mod_eight_prime hq8 hp hp3 hprime

/-- Literal `Real.sqrt` + `t % 8 = (q + 1) % 8` formulation of **Remark 1.2**. -/
theorem remark_1_2_same_form_prime_sqrt {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (hp3 : 3 < ringChar F)
    (hprime : Nat.card F = ringChar F) :
    (Nat.card F : ℚ) = 3 + 4 * ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * (Nat.card F : ℤ)) (2 * (Nat.card F : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (Nat.card F : ℝ) ∧
          t % 8 = ((Nat.card F : ℤ) + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat := by
  rw [remark_1_2_same_form_prime hq4 hp hp3 hprime]
  congr 2; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, abs_le_two_mul_sqrt_iff_sq_le, emod_eight_eq_iff_eight_dvd_sub]

/-- `[CharP F p]` wrapper for **Remark 1.2** (`q = p ≡ 3 (mod 4)` prime, `p > 3`). -/
theorem remark_1_2_same_form_of_prime {F : Type*} [Field F] [Finite F]
    {p : ℕ} [CharP F p] (hp : p.Prime) (hp3 : 3 < p) (hq : Nat.card F = p)
    (hp4 : p % 4 = 3) :
    (p : ℚ) = 3 + 4 * ∑ t ∈
      let _ := Classical.propDecidable
      (Finset.Icc (-2 * (p : ℤ)) (2 * (p : ℤ))).filter
        (fun t : ℤ ↦ |(t : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) ∧ t % 8 = ((p : ℤ) + 1) % 8),
      TauCeti.hurwitzClassNumber ((4 * (p : ℤ) - t ^ 2) / 4).toNat := by
  have hrc : ringChar F = p := ringChar.eq F p
  have h := remark_1_2_same_form_prime_sqrt (hq ▸ hp4) (hrc ▸ hp) (hrc ▸ hp3) (hq.trans hrc.symm)
  rwa [hq] at h

end Papers.arxiv_2302_10387
