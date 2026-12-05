module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Nash, "A formalisation of
   Gallagher's ergodic theorem", arXiv:2302.00448 (v1), https://arxiv.org/abs/2302.00448v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.WellApproximable

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Basic Concepts: Well-Approximable Real Numbers and Circle Quotient

Formalizes the foundational definitions, equivalences, and examples from Sections 1 and 2 of
Oliver Nash, *"A formalisation of Gallagher's ergodic theorem"* (`arXiv:2302.00448v1`,
`paper.tex`).

## Main declarations

- `Papers.arxiv_2302_00448.ae_eq_set_iff_measure_sdiff_eq_zero`: characterization of
  $s =_{\mathrm{a.e.}} t$ as $\mu(s \setminus t) = 0 \land \mu(t \setminus s) = 0$.
- `Papers.arxiv_2302_00448.blimsup_set_eq_inf_often`,
  `Papers.arxiv_2302_00448.limsup_set_eq_inf_often`,
  `Papers.arxiv_2302_00448.limsup_set_eq_iInter_iUnion`,
  `Papers.arxiv_2302_00448.blimsup_set_eq_iInter_iUnion`,
  `Papers.arxiv_2302_00448.blimsup_or_eq_sup`,
  `Papers.arxiv_2302_00448.blimsup_or_eq_union`,
  `Papers.arxiv_2302_00448.thickening_eq_setOf`: `limsup`, bounded `limsup`, and thickening set
  characterizations (, , line 218,
  , , , line 267).
- `Papers.arxiv_2302_00448.wellApproximableSet`: the real $\delta$-well-approximable set
  $W(\delta) = \limsup_{n > 0} \mathrm{Th}(\delta_n, \{q \in \mathbb{Q} : \mathrm{denom}(q) = n\})$
  (`paper.tex`, Sections 1 and 2.3).
- `Papers.arxiv_2302_00448.mem_wellApproximableSet_iff_frequently`,
  `Papers.arxiv_2302_00448.mem_wellApproximableSet_iff_infinite`,
  `Papers.arxiv_2302_00448.mem_wellApproximableSet_iff_exists_seq_den`,
  `Papers.arxiv_2302_00448.mem_wellApproximableSet_iff_infinite_rat`: equivalences between the
  thickening `blimsup` definition, infinitely many denominators, existence of a strictly
  increasing denominator sequence of rational approximations, and infinitely many rational
  approximations.
- `Papers.arxiv_2302_00448.one_vadd_wellApproximableSet`,
  `Papers.arxiv_2302_00448.add_intCast_mem_wellApproximableSet_iff`: periodicity
  $1 + W(\delta) = W(\delta)$ and integer translation invariance (Section 2.4).
- `Papers.arxiv_2302_00448.unitAddCircle_norm_eq_abs_sub_round`,
  `Papers.arxiv_2302_00448.unitAddCircle_setOf_addOrderOf_eq_rat`,
  `Papers.arxiv_2302_00448.preimage_addWellApproximable_eq`,
  `Papers.arxiv_2302_00448.measurableSet_addWellApproximable`,
  `Papers.arxiv_2302_00448.measurableSet_wellApproximableSet`,
  `Papers.arxiv_2302_00448.addWellApproximable_ae_empty_iff_real`,
  `Papers.arxiv_2302_00448.addWellApproximable_ae_univ_iff_real`: circle norm law
  , finite-order rational characterization ,
  pullback identity, measurability, and measure-theoretic equivalence between `UnitAddCircle` and
  `ℝ` ( ↔ ).
- `Papers.arxiv_2302_00448.wellApproximableSet_inv_sq_eq_irrational`,
  `Papers.arxiv_2302_00448.wellApproximableSet_inv_sq_ae_univ`,
  `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_inv_sq_eq`,
  `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_inv_sq_ae_univ`: metric number
  theory benchmark $\mathbb{I} = \mathbb{R} \setminus \mathbb{Q} =_{\mathrm{a.e.}} \mathbb{R}$
  and its circle counterpart.

## Source correspondence

- Section 1 (, , lines 126–146):
  `wellApproximableSet`, `mem_wellApproximableSet_iff_exists_seq_den`,
  `mem_wellApproximableSet_iff_infinite_rat`.
- Section 2.1 (, , lines 193–204):
  `ae_eq_set_iff_measure_sdiff_eq_zero`.
- Sections 2.2–2.3 (, ,
  , line 218, , ,
  , lines 206–277): `blimsup_set_eq_inf_often`,
  `Papers.arxiv_2302_00448.limsup_set_eq_inf_often`, `limsup_set_eq_iInter_iUnion`,
  `blimsup_set_eq_iInter_iUnion`, `blimsup_or_eq_sup`, `blimsup_or_eq_union`,
  `thickening_eq_setOf`, `mem_wellApproximableSet_iff_frequently`,
  `mem_wellApproximableSet_iff_infinite`.
- Section 2.4 (, ,
  , lines 278–339): `one_vadd_wellApproximableSet`,
  `add_intCast_mem_wellApproximableSet_iff`, `unitAddCircle_norm_eq_abs_sub_round`,
  `unitAddCircle_setOf_addOrderOf_eq_rat`, `preimage_addWellApproximable_eq`,
  `measurableSet_addWellApproximable`, `measurableSet_wellApproximableSet`,
  `addWellApproximable_ae_empty_iff_real`,
  `addWellApproximable_ae_univ_iff_real`.
- Section 2.5 (, lines 340–368):
  `wellApproximableSet_inv_sq_eq_irrational`, `wellApproximableSet_inv_sq_ae_univ`,
  `unitAddCircle_addWellApproximable_inv_sq_eq`,
  `unitAddCircle_addWellApproximable_inv_sq_ae_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

/-- Characterization of almost-equal sets $s =_{\mathrm{a.e.}} t$ as the pair of measure-zero
conditions $\mu(s \setminus t) = 0$ and $\mu(t \setminus s) = 0$. -/
theorem ae_eq_set_iff_measure_sdiff_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} :
    s =ᵐ[μ] t ↔ μ (s \ t) = 0 ∧ μ (t \ s) = 0 :=
  MeasureTheory.ae_eq_set

/-- For sets, `Filter.blimsup s atTop p` equals the set of points belonging to `s n` for
infinitely many `n` satisfying `p n`. -/
theorem blimsup_set_eq_inf_often {α : Type*} (s : ℕ → Set α) (p : ℕ → Prop) :
    Filter.blimsup s Filter.atTop p = {x : α | {n : ℕ | p n ∧ x ∈ s n}.Infinite} := by
  rw [← Nat.cofinite_eq_atTop, Filter.cofinite.blimsup_set_eq]

/-- For a sequence of sets `s : ℕ → Set α`, `Filter.limsup s Filter.atTop` equals the set of
points belonging to `s n` for infinitely many `n`. -/
theorem limsup_set_eq_inf_often {α : Type*} (s : ℕ → Set α) :
    Filter.limsup s Filter.atTop = {x : α | {n : ℕ | x ∈ s n}.Infinite} := by
  rw [← Nat.cofinite_eq_atTop, Filter.cofinite.limsup_set_eq]

/-- Explicit countable intersection-union characterization of `limsup` on sets
(, line 222):
$\limsup s = \bigcap_{n \ge 0} \bigcup_{i \ge n} s_i$. -/
theorem limsup_set_eq_iInter_iUnion {α : Type*} (s : ℕ → Set α) :
    Filter.limsup s Filter.atTop = ⋂ n : ℕ, ⋃ (i : ℕ) (_ : n ≤ i), s i := by
  ext x
  simp only [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop,
    Set.mem_iInter, Set.mem_iUnion, exists_prop]

/-- Explicit countable intersection-union characterization of bounded `limsup` on sets
(, line 234):
$\limsup_p s = \bigcap_{n \ge 0} \bigcup_{p(i),\, i \ge n} s_i$. -/
theorem blimsup_set_eq_iInter_iUnion {α : Type*} (s : ℕ → Set α) (p : ℕ → Prop) :
    Filter.blimsup s Filter.atTop p =
      ⋂ n : ℕ, ⋃ (i : ℕ) (_ : p i ∧ n ≤ i), s i := by
  rw [Filter.blimsup_eq_iInf_biSup_of_nat]
  ext x
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    exists_prop]

/-- Bounded `limsup` over a disjunction in a complete distributive lattice
(, lines 249–250). -/
theorem blimsup_or_eq_sup {α β : Type*} [CompleteDistribLattice α] (u : Filter β) (f : β → α)
    (p q : β → Prop) :
    Filter.blimsup f u (fun x ↦ p x ∨ q x) =
      Filter.blimsup f u p ⊔ Filter.blimsup f u q :=
  Filter.blimsup_or_eq_sup

/-- Bounded `limsup` of a family of sets over a disjunction splits as the union. -/
theorem blimsup_or_eq_union {α β : Type*} (u : Filter β) (s : β → Set α) (p q : β → Prop) :
    Filter.blimsup s u (fun x ↦ p x ∨ q x) =
      Filter.blimsup s u p ∪ Filter.blimsup s u q :=
  Filter.blimsup_or_eq_sup

/-- Set-builder formula for open metric thickenings (`paper.tex`, Section 2.3, line 267):
$\mathrm{Th}(\delta, s) = \{x \in X \mid \exists y \in s,\ d(x, y) < \delta\}$. -/
theorem thickening_eq_setOf {α : Type*} [PseudoMetricSpace α] (δ : ℝ) (s : Set α) :
    Metric.thickening δ s = {x : α | ∃ y ∈ s, dist x y < δ} := by
  ext x
  exact Metric.mem_thickening_iff

/-- The set $W(\delta) \subseteq \mathbb{R}$ of real numbers $\delta$-well-approximable by
rational numbers, defined as
$\limsup_{n > 0} \mathrm{Th}(\delta_n, \{q \in \mathbb{Q} : \mathrm{denom}(q) = n\})$
(`paper.tex`, Sections 1 and 2.3). -/
def wellApproximableSet (δ : ℕ → ℝ) : Set ℝ :=
  Filter.blimsup
    (fun n : ℕ ↦ Metric.thickening (δ n) {x : ℝ | ∃ q : ℚ, q.den = n ∧ x = (q : ℝ)})
    Filter.atTop (fun n ↦ 0 < n)

/-- Definitional unfolding of `wellApproximableSet`. -/
theorem wellApproximableSet_def (δ : ℕ → ℝ) :
    wellApproximableSet δ =
      Filter.blimsup
        (fun n : ℕ ↦ Metric.thickening (δ n) {x : ℝ | ∃ q : ℚ, q.den = n ∧ x = (q : ℝ)})
        Filter.atTop (fun n ↦ 0 < n) := by
  rw [wellApproximableSet]

/-- Membership in `wellApproximableSet δ` in terms of frequent denominators `n > 0`. -/
@[simp, grind =]
theorem mem_wellApproximableSet_iff_frequently {δ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproximableSet δ ↔
      ∃ᶠ n : ℕ in Filter.atTop, 0 < n ∧ ∃ q : ℚ, q.den = n ∧ |x - (q : ℝ)| < δ n := by
  rw [wellApproximableSet_def, blimsup_set_eq_inf_often, Set.mem_ofPred_eq,
    ← Nat.frequently_atTop_iff_infinite]
  refine frequently_congr (Eventually.of_forall fun n ↦ and_congr_right fun _ ↦ ?_)
  simp only [Metric.mem_thickening_iff, Set.mem_ofPred_eq, Real.dist_eq]
  exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hx⟩ ↦ ⟨q, hq, hx⟩, fun ⟨q, hq, hx⟩ ↦ ⟨q, ⟨q, hq, rfl⟩, hx⟩⟩

/-- Membership in `wellApproximableSet δ` as infinitude of admissible denominators `n`. -/
theorem mem_wellApproximableSet_iff_infinite {δ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproximableSet δ ↔
      {n : ℕ | 0 < n ∧ ∃ q : ℚ, q.den = n ∧ |x - (q : ℝ)| < δ n}.Infinite := by
  rw [mem_wellApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]

private lemma finite_rat_den_eq_and_abs_sub_lt (x : ℝ) (n : ℕ) (hn : 0 < n) (r : ℝ) :
    {q : ℚ | q.den = n ∧ |x - (q : ℝ)| < r}.Finite := by
  let a₀ : ℤ := ⌊(n : ℝ) * (x - r)⌋
  let b₀ : ℤ := ⌈(n : ℝ) * (x + r)⌉
  refine ((Finset.finite_toSet (Finset.Icc a₀ b₀)).image
    (fun k : ℤ ↦ (k : ℚ) / (n : ℚ))).subset ?_
  rintro q ⟨hq_den, hq_lt⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqR : (q : ℝ) = (q.num : ℝ) / (n : ℝ) := by
    rw [Rat.cast_def, hq_den]
  have h1 : (n : ℝ) * (x - r) < (q.num : ℝ) := by
    have hlt : x - r < (q.num : ℝ) / (n : ℝ) := by
      have h := (abs_lt.mp hq_lt).2
      rw [hqR] at h
      linarith
    have hmul := (lt_div_iff₀ hnR).mp hlt
    linarith
  have h2 : (q.num : ℝ) < (n : ℝ) * (x + r) := by
    have hlt : (q.num : ℝ) / (n : ℝ) < x + r := by
      have h := (abs_lt.mp hq_lt).1
      rw [hqR] at h
      linarith
    have hmul := (div_lt_iff₀ hnR).mp hlt
    linarith
  have ha : a₀ ≤ q.num := by
    exact_mod_cast (Int.floor_le ((n : ℝ) * (x - r))).trans h1.le
  have hb : q.num ≤ b₀ := by
    exact_mod_cast h2.le.trans (Int.le_ceil ((n : ℝ) * (x + r)))
  refine ⟨q.num, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha, hb⟩), ?_⟩
  dsimp only
  rw [← hq_den]
  exact Rat.num_div_den q

/-- Infinitely-often rational-approximation characterization of `wellApproximableSet` from
Theorem 1 (, lines 139–142): $x \in W(\delta)$ iff there exists an
infinite sequence $q_0, q_1, \dots \in \mathbb{Q}$ with
$\mathrm{denom}(q_0) < \mathrm{denom}(q_1) < \cdots$ and
$|x - q_i| < \delta_{\mathrm{denom}(q_i)}$ for all $i$. -/
theorem mem_wellApproximableSet_iff_exists_seq_den {δ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproximableSet δ ↔
      ∃ q : ℕ → ℚ, StrictMono (fun i ↦ (q i).den) ∧ ∀ i, |x - (q i : ℝ)| < δ (q i).den := by
  rw [mem_wellApproximableSet_iff_frequently, Filter.frequently_atTop]
  constructor
  · intro h
    choose n hnge hnpos q_of hden hlt using fun m : ℕ ↦ h m
    let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ n (prev + 1))
    refine ⟨fun k ↦ q_of (idx k + 1), strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hden (idx k + 1), hden (idx (k + 1) + 1)]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hnge (idx (k + 1) + 1))
    · rw [hden (idx k + 1)]
      exact hlt (idx k + 1)
  · rintro ⟨q, hmono, hlt⟩ N
    exact ⟨(q N).den, hmono.id_le N, (q N).pos, q N, rfl, hlt N⟩

/-- Set-builder characterization of `wellApproximableSet δ` matching equation (1) of
: $x \in W(\delta)$ iff infinitely many rationals $q \in \mathbb{Q}$
satisfy $|x - q| < \delta_{\mathrm{denom}(q)}$. -/
theorem mem_wellApproximableSet_iff_infinite_rat {δ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproximableSet δ ↔ {q : ℚ | |x - (q : ℝ)| < δ q.den}.Infinite := by
  constructor
  · intro hx
    obtain ⟨q, hmono, hlt⟩ := mem_wellApproximableSet_iff_exists_seq_den.mp hx
    have hinj : Function.Injective q := fun i j hij ↦
      hmono.injective (congrArg Rat.den hij)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact hlt k
  · intro hinf
    rw [mem_wellApproximableSet_iff_frequently, Filter.frequently_atTop]
    intro N
    by_contra hnone
    push Not at hnone
    have hsub : {q : ℚ | |x - (q : ℝ)| < δ q.den} ⊆
        ⋃ n ∈ Finset.Ico 1 N, {q : ℚ | q.den = n ∧ |x - (q : ℝ)| < δ n} := by
      intro q hq
      have hltN : q.den < N := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (hnone q.den hge q.pos q rfl) hq
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨q.den, Finset.mem_Ico.mpr ⟨q.pos, hltN⟩, rfl, hq⟩
    have hfin : (⋃ n ∈ Finset.Ico 1 N, {q : ℚ | q.den = n ∧ |x - (q : ℝ)| < δ n}).Finite :=
      (Finset.finite_toSet _).biUnion fun n hn ↦
        finite_rat_den_eq_and_abs_sub_lt x n (Finset.mem_Ico.mp hn).1 (δ n)
    exact hinf (hfin.subset hsub)

private lemma rat_den_add_intCast (q : ℚ) (z : ℤ) : (q + (z : ℚ)).den = q.den := by
  have hnz_rat : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hnz_int : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.pos.ne'
  have heq : q + (z : ℚ) = Rat.divInt (q.num + (q.den : ℤ) * z) q.den := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ hnz_rat, Rat.num_div_den]
  have hgcd : (q.den : ℤ).gcd (q.num + (q.den : ℤ) * z) = 1 := by
    rw [Int.gcd_add_mul_left_right, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
    exact q.reduced
  simp only [heq, Rat.den_divInt, hnz_int, ↓reduceIte, Int.natAbs_natCast, hgcd, Nat.div_one]

/-- Integer translation invariance of `wellApproximableSet` (Section 2.4). -/
theorem add_intCast_mem_wellApproximableSet_iff {δ : ℕ → ℝ} {x : ℝ} (z : ℤ) :
    x + (z : ℝ) ∈ wellApproximableSet δ ↔ x ∈ wellApproximableSet δ := by
  simp only [mem_wellApproximableSet_iff_frequently]
  refine frequently_congr (Eventually.of_forall fun n ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨q, hden, hlt⟩
    refine ⟨q + (-z : ℤ), ?_, ?_⟩
    · rw [rat_den_add_intCast, hden]
    · push_cast
      convert hlt using 2
      ring
  · rintro ⟨q, hden, hlt⟩
    refine ⟨q + z, ?_, ?_⟩
    · rw [rat_den_add_intCast, hden]
    · push_cast
      convert hlt using 2
      ring

/-- $1$-periodicity of `wellApproximableSet`: $1 + W(\delta) = W(\delta)$
(Section 2.4, line 283). -/
theorem one_vadd_wellApproximableSet (δ : ℕ → ℝ) :
    (1 : ℝ) +ᵥ wellApproximableSet δ = wellApproximableSet δ := by
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have h := add_intCast_mem_wellApproximableSet_iff (δ := δ) (x := x) (-1)
  simpa [add_comm (x : ℝ), Int.cast_neg, Int.cast_one] using h

/-- Measurability of `wellApproximableSet δ`. -/
theorem measurableSet_wellApproximableSet (δ : ℕ → ℝ) :
    MeasurableSet (wellApproximableSet δ) :=
  MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet

/-- The norm identity on the unit circle $\mathbb{S} = \mathbb{R} / \mathbb{Z}$:
$\|\hat{x}\| = |x - \mathrm{round}(x)|$ (, line 288). -/
theorem unitAddCircle_norm_eq_abs_sub_round (x : ℝ) :
    ‖(x : UnitAddCircle)‖ = |x - round x| :=
  UnitAddCircle.norm_eq

/-- Finite-order rational characterization on $\mathbb{S} = \mathbb{R} / \mathbb{Z}$ for
`0 < n`: $\{y \in \mathbb{S} : o(y) = n\} =
\{[q] \in \mathbb{S} : q \in \mathbb{Q},\ \mathrm{denom}(q) = n\}$
(, line 325). -/
theorem unitAddCircle_setOf_addOrderOf_eq_rat {n : ℕ} (hn : 0 < n) :
    {y : UnitAddCircle | addOrderOf y = n} =
      {y : UnitAddCircle | ∃ q : ℚ, q.den = n ∧ y = ((q : ℝ) : UnitAddCircle)} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨m, hmn, hgcd, rfl⟩ := (AddCircle.addOrderOf_eq_pos_iff hn).mp hy
    let q : ℚ := (m : ℚ) / (n : ℚ)
    have hnz_int : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    have hden : q.den = n := by
      have hdiv : (m : ℚ) / (n : ℚ) = Rat.divInt m n := by
        simp [Rat.divInt_eq_div]
      have hcop : (n : ℤ).gcd (m : ℤ) = 1 := by
        rw [Int.gcd_comm]
        simpa [Int.gcd_def] using hgcd
      simp only [show q = Rat.divInt m n from hdiv, Rat.den_divInt, hnz_int, ↓reduceIte,
        Int.natAbs_natCast, hcop, Nat.div_one]
    refine ⟨q, hden, ?_⟩
    simp [q]
  · rintro ⟨q, rfl, rfl⟩
    simpa [mul_one] using (AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q))

/-- Measurability of `addWellApproximable (AddCircle T) δ` for any period `T`. -/
theorem measurableSet_addWellApproximable {T : ℝ} (δ : ℕ → ℝ) :
    MeasurableSet (addWellApproximable (AddCircle T) δ) :=
  MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet

/-- Pullback of `addWellApproximable UnitAddCircle δ` along the quotient map `ℝ → UnitAddCircle`
equals `wellApproximableSet δ` (Section 2.4, lines 337–338). -/
theorem preimage_addWellApproximable_eq (δ : ℕ → ℝ) :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle δ =
      wellApproximableSet δ := by
  ext x
  rw [Set.mem_preimage, UnitAddCircle.mem_addWellApproximable_iff,
    mem_wellApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]
  refine iff_of_eq (congrArg Set.Infinite (Set.ext fun n ↦ ?_))
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hmn, hcop, hnorm⟩
    have hn : 0 < n := Nat.zero_lt_of_lt hmn
    have hnz_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnz_int : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hnorm
    let k : ℤ := round (x - (m : ℝ) / n)
    let q : ℚ := (m : ℚ) / (n : ℚ) + (k : ℚ)
    have hgcd : (n : ℤ).gcd ((m : ℤ) + (n : ℤ) * k) = 1 := by
      rw [Int.gcd_add_mul_left_right]
      simpa [Int.gcd_def] using Nat.coprime_comm.mp hcop
    have hq_den : q.den = n := by
      have hq_eq : q = Rat.divInt ((m : ℤ) + (n : ℤ) * k) n := by
        rw [Rat.divInt_eq_div]
        push_cast
        rw [add_div, mul_div_cancel_left₀ _ hnz_rat]
      simp only [hq_eq, Rat.den_divInt, hnz_int, ↓reduceIte, Int.natAbs_natCast, hgcd, Nat.div_one]
    refine ⟨hn, q, hq_den, ?_⟩
    have hcast : (q : ℝ) = (m : ℝ) / n + (k : ℝ) := by
      simp [q]
    rw [hcast]
    simpa [k, sub_sub, add_comm ((m : ℝ) / n)] using hnorm
  · rintro ⟨hn, q, rfl, hlt⟩
    have hnz : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let m : ℕ := q.num.natMod q.den
    have hm_lt : m < q.den := Int.natMod_lt hn.ne'
    have hm_int : (m : ℤ) = q.num % (q.den : ℤ) := by
      simpa [m, Int.natMod] using
        Int.toNat_of_nonneg (Int.emod_nonneg q.num (by exact_mod_cast hn.ne'))
    have hcop : m.gcd q.den = 1 := by
      have hgcd_z : (q.den : ℤ).gcd q.num = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
        exact q.reduced
      have hdiv_eq : (m : ℤ) + (q.den : ℤ) * (q.num / (q.den : ℤ)) = q.num := by
        rw [hm_int, add_comm]
        exact Int.mul_ediv_add_emod q.num q.den
      have hgcd_mod : (q.den : ℤ).gcd (m : ℤ) = 1 := by
        have h1 : (q.den : ℤ).gcd ((m : ℤ) + (q.den : ℤ) * (q.num / (q.den : ℤ))) =
            (q.den : ℤ).gcd (m : ℤ) :=
          Int.gcd_add_mul_left_right (q.den : ℤ) (m : ℤ) (q.num / (q.den : ℤ))
        rw [← h1, hdiv_eq, hgcd_z]
      rw [Nat.gcd_comm]
      simpa [Int.gcd_def] using hgcd_mod
    refine ⟨m, hm_lt, hcop, ?_⟩
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hq_split : (q : ℝ) = (m : ℝ) / q.den + ((q.num / (q.den : ℤ) : ℤ) : ℝ) := by
      have hdiv : (q.num : ℤ) = (q.den : ℤ) * (q.num / (q.den : ℤ)) + (m : ℤ) := by
        rw [hm_int]
        exact (Int.mul_ediv_add_emod q.num q.den).symm
      rw [Rat.cast_def]
      have hdivR : (q.num : ℝ) = (q.den : ℝ) * ((q.num / (q.den : ℤ) : ℤ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hdiv
      rw [hdivR, add_div, mul_div_cancel_left₀ _ hnz, add_comm]
    let k : ℤ := q.num / (q.den : ℤ)
    have hdiff : x - (m : ℝ) / q.den = (x - (q : ℝ)) + (k : ℝ) := by
      rw [hq_split]
      ring
    have hsub_round : |(x - (m : ℝ) / q.den) - round (x - (m : ℝ) / q.den)| =
        |(x - (q : ℝ)) - round (x - (q : ℝ))| := by
      rw [hdiff, round_add_intCast, Int.cast_add]
      ring_nf
    rw [hsub_round]
    have hle : |(x - (q : ℝ)) - round (x - (q : ℝ))| ≤ |x - (q : ℝ)| := by
      set u := x - (q : ℝ)
      by_cases h0 : round u = 0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        have h2 := abs_sub_round u
        have h3 := abs_sub_abs_le_abs_sub (round u : ℝ) u
        rw [abs_sub_comm (round u : ℝ) u] at h3
        exact h2.trans (by linarith)
    exact hle.trans_lt hlt

/-- Equivalence between `addWellApproximable UnitAddCircle δ =ᵐ[volume] ∅` on the circle and
`wellApproximableSet δ =ᵐ[volume] ∅` on `ℝ` ( ↔
). -/
theorem addWellApproximable_ae_empty_iff_real (δ : ℕ → ℝ) :
    addWellApproximable UnitAddCircle δ =ᵐ[volume] (∅ : Set UnitAddCircle) ↔
      wellApproximableSet δ =ᵐ[volume] (∅ : Set ℝ) := by
  have hmeas_S : MeasurableSet (addWellApproximable UnitAddCircle δ) :=
    measurableSet_addWellApproximable δ
  rw [Filter.eventuallyEqSet_empty, Filter.eventuallyEqSet_empty,
    ← MeasureTheory.measure_eq_zero_iff_ae_notMem,
    ← MeasureTheory.measure_eq_zero_iff_ae_notMem]
  have hvol_unit : volume (addWellApproximable UnitAddCircle δ) =
      volume (wellApproximableSet δ ∩ Ioc 0 1) := by
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hmeas_S, zero_add,
      preimage_addWellApproximable_eq]
  constructor
  · intro h0
    rw [hvol_unit] at h0
    have hcov : wellApproximableSet δ ⊆
        ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (wellApproximableSet δ ∩ Ioc 0 1) := by
      intro x hx
      obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc (one_pos) x 0
      refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · simpa [zsmul_eq_mul, mul_one] using
          (add_intCast_mem_wellApproximableSet_iff (δ := δ) k).mpr hx
      · simpa [zero_add, zsmul_eq_mul, mul_one] using hk.1
    refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
    rwa [measure_preimage_add_right]
  · intro h0
    rw [hvol_unit]
    exact measure_mono_null Set.inter_subset_left h0

/-- Equivalence between `addWellApproximable UnitAddCircle δ =ᵐ[volume] Set.univ` on the circle
and `wellApproximableSet δ =ᵐ[volume] Set.univ` on `ℝ` ( ↔
). -/
theorem addWellApproximable_ae_univ_iff_real (δ : ℕ → ℝ) :
    addWellApproximable UnitAddCircle δ =ᵐ[volume] (Set.univ : Set UnitAddCircle) ↔
      wellApproximableSet δ =ᵐ[volume] (Set.univ : Set ℝ) := by
  have hmeas_S : MeasurableSet (addWellApproximable UnitAddCircle δ) :=
    measurableSet_addWellApproximable δ
  rw [Filter.eventuallyEqSet_univ, Filter.eventuallyEqSet_univ]
  change volume (addWellApproximable UnitAddCircle δ)ᶜ = 0 ↔
      volume (wellApproximableSet δ)ᶜ = 0
  have hvol_compl : volume (addWellApproximable UnitAddCircle δ)ᶜ =
      volume ((wellApproximableSet δ)ᶜ ∩ Ioc 0 1) := by
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hmeas_S.compl, zero_add,
      Set.preimage_compl, preimage_addWellApproximable_eq]
  constructor
  · intro h0
    rw [hvol_compl] at h0
    have hcov : (wellApproximableSet δ)ᶜ ⊆
        ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' ((wellApproximableSet δ)ᶜ ∩ Ioc 0 1) := by
      intro x hx
      obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc (one_pos) x 0
      refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · change x + (k : ℝ) ∉ wellApproximableSet δ
        rwa [add_intCast_mem_wellApproximableSet_iff (δ := δ) k]
      · simpa [zero_add, zsmul_eq_mul, mul_one] using hk.1
    refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
    rwa [measure_preimage_add_right]
  · intro h0
    rw [hvol_compl]
    exact measure_mono_null Set.inter_subset_left h0

/-- Metric number theory example (, line 355):
$\mathbb{I} = \limsup_{n > 0} \mathrm{Th}(1/n^2, \{q \in \mathbb{Q} : \mathrm{denom}(q) = n\})
= \mathbb{R} \setminus \mathbb{Q} = \{x \in \mathbb{R} : \mathrm{Irrational}\,x\}$. -/
theorem wellApproximableSet_inv_sq_eq_irrational :
    wellApproximableSet (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) = {x : ℝ | Irrational x} := by
  ext x
  rw [mem_wellApproximableSet_iff_infinite_rat, Set.mem_ofPred_eq,
    Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational]

/-- Metric number theory consequence (line 362): $\mathbb{I} =_{\mathrm{a.e.}} \mathbb{R}$ with
respect to Lebesgue measure. -/
theorem wellApproximableSet_inv_sq_ae_univ :
    wellApproximableSet (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =ᵐ[volume] (Set.univ : Set ℝ) := by
  rw [wellApproximableSet_inv_sq_eq_irrational, Filter.eventuallyEqSet_univ]
  change volume {x : ℝ | ¬ Irrational x} = 0
  have heq : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Irrational]
  rw [heq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume

/-- Circle analogue of : for $\delta_n = 1/n^2$, the well-approximable set
on $\mathbb{S}$ is the complement of the finite-order subgroup $\mathbb{Q}/\mathbb{Z}$. -/
theorem unitAddCircle_addWellApproximable_inv_sq_eq :
    addWellApproximable UnitAddCircle (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =
      {y : UnitAddCircle | ¬ IsOfFinAddOrder y} := by
  ext y
  induction y using QuotientAddGroup.induction_on with | H x =>
  change x ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹'
      addWellApproximable UnitAddCircle (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ↔
    ¬ IsOfFinAddOrder (x : UnitAddCircle)
  rw [preimage_addWellApproximable_eq, wellApproximableSet_inv_sq_eq_irrational,
    AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  simp only [div_one, Irrational, Set.mem_range, not_exists, Set.mem_ofPred_eq, ne_eq]

/-- Almost everywhere on $\mathbb{S}$, elements are $(1/n^2)$-well-approximable. -/
theorem unitAddCircle_addWellApproximable_inv_sq_ae_univ :
    addWellApproximable UnitAddCircle (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =ᵐ[volume]
      (Set.univ : Set UnitAddCircle) :=
  (addWellApproximable_ae_univ_iff_real _).mpr wellApproximableSet_inv_sq_ae_univ

end Papers.arxiv_2302_00448
