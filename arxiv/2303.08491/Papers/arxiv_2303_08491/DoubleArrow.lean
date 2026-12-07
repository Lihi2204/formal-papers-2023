module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Perfect
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Order.LinearContinuum
import Mathlib.Analysis.Real.Cardinality

/-!
# Split Double-Arrow Spaces over the Unit Interval

This module formalizes the parameterized family $\mathbb{A}_X$ of variations on Alexandroff's
double-arrow space over the unit interval $[0, 1]$ (`unitInterval`), together with their
lexicographic order topologies, compactness, separability, perfection, and zero-dimensionality
criteria:

1. **Rational interior points (`Papers.arxiv_2303_08491.ratIooUnitInterval`)**: the countable
   dense subset $\mathbb{Q} \cap (0, 1)$ inside `unitInterval`, meeting every nonempty open
   interval `(a, b)`.
2. **Parameterized double-arrow spaces (`Papers.arxiv_2303_08491.SplitDoubleArrow`)**: for any
   subset `X : Set unitInterval`, `SplitDoubleArrow X` is the lexicographically ordered subtype of
   `unitInterval ×ₗ Bool` obtained from `([0, 1] × {false, true}) \ {(0, false), (1, true)}` by
   collapsing `(x, true)` whenever `x ∈ X \ {0, 1}`, equipped with its intrinsic `OrderTopology`.
   Every `SplitDoubleArrow X` is nonempty, nontrivial, bounded (`⊥ = (0, true)`, `⊤ = (1, false)`),
   unconditionally order-complete (`exists_isLUB`, `exists_isGLB`), compact, completely normal
   Hausdorff (`T5Space`, `T2Space`), separable, and perfect (hence non-discrete). Whenever
   `Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1)` (in particular, whenever
   `Dense (((↑) : Set.Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' Xᶜ)`), `SplitDoubleArrow X`
   is totally separated, totally disconnected, and zero-dimensional.

## Main declarations

- `Papers.arxiv_2303_08491.ratIooUnitInterval`,
  `Papers.arxiv_2303_08491.countable_ratIooUnitInterval`,
  `Papers.arxiv_2303_08491.exists_mem_ratIooUnitInterval_Ioo`,
  `Papers.arxiv_2303_08491.dense_ratIooUnitInterval`.
- `Papers.arxiv_2303_08491.SplitDoubleArrow`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.mk`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.fst`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.snd`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.lower`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.upper`.
- `Papers.arxiv_2303_08491.SplitDoubleArrow.exists_isLUB`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.exists_isGLB`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.instCompactSpace`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.instSeparableSpace`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.instPerfectSpace`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.totallySeparatedSpace_of_dense_compl`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.totallyDisconnectedSpace_of_dense_compl`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.zeroDimensionalSpace_of_dense_compl`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.totallySeparatedSpace_of_dense_Ioo_compl`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.totallyDisconnectedSpace_of_dense_Ioo_compl`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.zeroDimensionalSpace_of_dense_Ioo_compl`.

## Source correspondence

Formalizes Section 2 ("The spaces", lines 155–178) of Klaas Pieter Hart,
*Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*, `arXiv:2303.08491v4`
(`many-subalgebras.tex`):

- Lines 157–178: `SplitDoubleArrow`, order topology, compactness, separability, perfection, and
  zero-dimensionality when the complement of `X` is dense in `(0, 1)`
  (`SplitDoubleArrow.zeroDimensionalSpace_of_dense_Ioo_compl`,
  `SplitDoubleArrow.zeroDimensionalSpace_of_dense_compl`).
-/

public section

namespace Papers.arxiv_2303_08491

open Filter Function OrderDual Set TopologicalSpace Topology

/-! ### 1. Rational points in the open unit interval -/

/-- The set $\mathbb{Q} \cap (0, 1)$ of rational points strictly inside `unitInterval`. -/
@[expose] def ratIooUnitInterval : Set unitInterval :=
  {x : unitInterval | x ≠ 0 ∧ x ≠ 1 ∧ ∃ q : ℚ, (q : ℝ) = (x : ℝ)}

/-- Definitional formula for `ratIooUnitInterval`. -/
theorem ratIooUnitInterval_def :
    ratIooUnitInterval = {x : unitInterval | x ≠ 0 ∧ x ≠ 1 ∧ ∃ q : ℚ, (q : ℝ) = (x : ℝ)} := rfl

/-- Membership characterization for `ratIooUnitInterval`. -/
@[simp, grind =] theorem mem_ratIooUnitInterval_iff {x : unitInterval} :
    x ∈ ratIooUnitInterval ↔ x ≠ 0 ∧ x ≠ 1 ∧ ∃ q : ℚ, (q : ℝ) = (x : ℝ) := Iff.rfl

/-- The left endpoint `0` does not belong to `ratIooUnitInterval`. -/
theorem zero_notMem_ratIooUnitInterval : (0 : unitInterval) ∉ ratIooUnitInterval :=
  fun h ↦ h.1 rfl

/-- The right endpoint `1` does not belong to `ratIooUnitInterval`. -/
theorem one_notMem_ratIooUnitInterval : (1 : unitInterval) ∉ ratIooUnitInterval :=
  fun h ↦ h.2.1 rfl

/-- Every point of `ratIooUnitInterval` lies in the open interval `Set.Ioo (0 : unitInterval) 1`. -/
theorem ratIooUnitInterval_subset_Ioo : ratIooUnitInterval ⊆ Set.Ioo (0 : unitInterval) 1 := by
  rintro x ⟨hx₀, hx₁, -⟩
  exact ⟨unitInterval.pos_iff_ne_zero.mpr hx₀, unitInterval.lt_one_iff_ne_one.mpr hx₁⟩

/-- If `ratIooUnitInterval ⊆ X` and `r ∈ ratIooUnitInterval`, then `r ∈ X \ {0, 1}`. -/
theorem mem_diff_endpoints_of_mem_ratIooUnitInterval {X : Set unitInterval}
    (hQX : ratIooUnitInterval ⊆ X) {r : unitInterval} (hr : r ∈ ratIooUnitInterval) :
    r ∈ X \ {0, 1} :=
  ⟨hQX hr, by simp [hr.1, hr.2.1]⟩

/-- The rational subset `ratIooUnitInterval` is countable. -/
theorem countable_ratIooUnitInterval : ratIooUnitInterval.Countable := by
  refine ((Set.countable_range (fun q : ℚ ↦ (q : ℝ))).preimage Subtype.val_injective).mono ?_
  rintro x ⟨-, -, q, hq⟩
  exact ⟨q, hq⟩

/-- Every nonempty open interval `Set.Ioo a b` in `unitInterval` (`a < b`) contains a point of
`ratIooUnitInterval`. -/
theorem exists_mem_ratIooUnitInterval_Ioo {a b : unitInterval} (hab : a < b) :
    ∃ r ∈ ratIooUnitInterval, r ∈ Set.Ioo a b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hab)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 haq
  have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqb b.2.2
  exact ⟨⟨q, hq0.le, hq1.le⟩, ⟨unitInterval.coe_ne_zero.mp hq0.ne',
    unitInterval.coe_ne_one.mp hq1.ne, q, rfl⟩,
    Subtype.coe_lt_coe.mp haq, Subtype.coe_lt_coe.mp hqb⟩

/-- Every open interval `Set.Ioo a b` in `unitInterval` with `a < b` meets `ratIooUnitInterval`. -/
theorem nonempty_Ioo_inter_ratIooUnitInterval {a b : unitInterval} (hab : a < b) :
    (Set.Ioo a b ∩ ratIooUnitInterval).Nonempty := by
  obtain ⟨r, hrQ, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hab
  exact ⟨r, hrIoo, hrQ⟩

private instance instDenselyOrderedUnitInterval : DenselyOrdered unitInterval where
  dense _ _ hab := by
    obtain ⟨r, -, hr⟩ := exists_mem_ratIooUnitInterval_Ioo hab
    exact ⟨r, hr.1, hr.2⟩

private instance instOrderTopologyUnitInterval : OrderTopology unitInterval :=
  orderTopology_of_ordConnected

/-- The rational interior set `ratIooUnitInterval` is dense in `unitInterval`. -/
theorem dense_ratIooUnitInterval : Dense ratIooUnitInterval := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hbot : (0 : unitInterval) = ⊥ := rfl
    rw [hbot] at hxU
    obtain ⟨u, hu0, huU⟩ := exists_Ico_subset_of_mem_nhds (hUo.mem_nhds hxU)
      ⟨(1 : unitInterval), zero_lt_one⟩
    obtain ⟨r, hrQ, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hu0
    exact ⟨r, huU ⟨hrIoo.1.le, hrIoo.2⟩, hrQ⟩
  · obtain ⟨l, hlx, hlU⟩ := exists_Ioc_subset_of_mem_nhds (hUo.mem_nhds hxU)
      ⟨0, unitInterval.pos_iff_ne_zero.mpr hx0⟩
    obtain ⟨r, hrQ, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hlx
    exact ⟨r, hlU ⟨hrIoo.1, hrIoo.2.le⟩, hrQ⟩

/-! ### 2. The parameterized double-arrow space $\mathbb{A}_X$ -/

/-- For `X : Set unitInterval`, `SplitDoubleArrow X` ($\mathbb{A}_X$) is the variation on
Alexandroff's double-arrow space obtained from
$([0, 1] \times \{\mathrm{false}, \mathrm{true}\}) \setminus \{(0, \mathrm{false}),
(1, \mathrm{true})\}$ by keeping only the lower copy `(x, false)` at points `x ∈ X \ {0, 1}`,
ordered lexicographically and equipped with the order topology. -/
@[expose] def SplitDoubleArrow (X : Set unitInterval) : Type :=
  {p : unitInterval ×ₗ Bool //
    p ≠ toLex (0, false) ∧ p ≠ toLex (1, true) ∧
      ((ofLex p).1 ∈ X \ {0, 1} → (ofLex p).2 = false)}

namespace SplitDoubleArrow

section Coordinates

variable {X : Set unitInterval}

/-- First coordinate projection `SplitDoubleArrow X → unitInterval`. -/
@[expose] def fst (p : SplitDoubleArrow X) : unitInterval := (ofLex p.1).1
/-- Definitional equation for `SplitDoubleArrow.fst`. -/
theorem fst_def (p : SplitDoubleArrow X) : p.fst = (ofLex p.1).1 := rfl
/-- Second coordinate projection `SplitDoubleArrow X → Bool`. -/
@[expose] def snd (p : SplitDoubleArrow X) : Bool := (ofLex p.1).2
/-- Definitional equation for `SplitDoubleArrow.snd`. -/
theorem snd_def (p : SplitDoubleArrow X) : p.snd = (ofLex p.1).2 := rfl

/-- Construct a point of `SplitDoubleArrow X` from coordinates `x : unitInterval` and `b : Bool`
satisfying the endpoint exclusions and the unsplit condition on `X \ {0, 1}`. -/
@[expose] def mk (x : unitInterval) (b : Bool) (h₀ : toLex (x, b) ≠ toLex (0, false))
    (h₁ : toLex (x, b) ≠ toLex (1, true)) (hX : x ∈ X \ {0, 1} → b = false) : SplitDoubleArrow X :=
  ⟨toLex (x, b), h₀, h₁, hX⟩
/-- Definitional equation for `SplitDoubleArrow.mk`. -/
theorem mk_def (x : unitInterval) (b : Bool) (h₀ : toLex (x, b) ≠ toLex (0, false))
    (h₁ : toLex (x, b) ≠ toLex (1, true)) (hX : x ∈ X \ {0, 1} → b = false) :
    mk x b h₀ h₁ hX = ⟨toLex (x, b), h₀, h₁, hX⟩ := rfl
/-- First coordinate of `SplitDoubleArrow.mk`. -/
@[simp, grind =] theorem fst_mk (x : unitInterval) (b : Bool) (h₀ : toLex (x, b) ≠ toLex (0, false))
    (h₁ : toLex (x, b) ≠ toLex (1, true)) (hX : x ∈ X \ {0, 1} → b = false) :
    (mk x b h₀ h₁ hX).fst = x := rfl
/-- Second coordinate of `SplitDoubleArrow.mk`. -/
@[simp, grind =] theorem snd_mk (x : unitInterval) (b : Bool) (h₀ : toLex (x, b) ≠ toLex (0, false))
    (h₁ : toLex (x, b) ≠ toLex (1, true)) (hX : x ∈ X \ {0, 1} → b = false) :
    (mk x b h₀ h₁ hX).snd = b := rfl

/-- Coordinatewise extensionality on `SplitDoubleArrow X`. -/
@[ext] theorem ext {p q : SplitDoubleArrow X} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Subtype.ext <| ofLex.injective <| Prod.ext h₁ h₂

variable (X) in
/-- The lower copy `(x, false)` in `SplitDoubleArrow X` for any `x ≠ 0`. -/
@[expose] def lower {x : unitInterval} (hx : x ≠ 0) : SplitDoubleArrow X :=
  mk x false (fun h ↦ hx (congrArg (fun q ↦ (ofLex q).1) h))
    (fun h ↦ Bool.false_ne_true (congrArg (fun q ↦ (ofLex q).2) h)) (fun _ ↦ rfl)
/-- Definitional equation for `SplitDoubleArrow.lower`. -/
theorem lower_def {x : unitInterval} (hx : x ≠ 0) : (lower X hx).1 = toLex (x, false) := rfl
/-- First coordinate of `SplitDoubleArrow.lower`. -/
@[simp, grind =] theorem fst_lower {x : unitInterval} (hx : x ≠ 0) : (lower X hx).fst = x := rfl
/-- Second coordinate of `SplitDoubleArrow.lower`. -/
@[simp, grind =] theorem snd_lower {x : unitInterval} (hx : x ≠ 0) : (lower X hx).snd = false := rfl

variable (X) in
/-- The upper copy `(x, true)` in `SplitDoubleArrow X` for `x ≠ 1` with `x ∉ X \ {0, 1}`. -/
@[expose] def upper {x : unitInterval} (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    SplitDoubleArrow X :=
  mk x true (fun h ↦ Bool.false_ne_true.symm (congrArg (fun q ↦ (ofLex q).2) h))
    (fun h ↦ hx₁ (congrArg (fun q ↦ (ofLex q).1) h)) (fun h ↦ (hxX h).elim)
/-- Definitional equation for `SplitDoubleArrow.upper`. -/
theorem upper_def {x : unitInterval} (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    (upper X hx₁ hxX).1 = toLex (x, true) := rfl
/-- First coordinate of `SplitDoubleArrow.upper`. -/
@[simp, grind =] theorem fst_upper {x : unitInterval} (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    (upper X hx₁ hxX).fst = x := rfl
/-- Second coordinate of `SplitDoubleArrow.upper`. -/
@[simp, grind =] theorem snd_upper {x : unitInterval} (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    (upper X hx₁ hxX).snd = true := rfl

/-- Any point with first coordinate `0` in `SplitDoubleArrow X` has second coordinate `true`. -/
theorem snd_eq_true_of_fst_eq_zero {p : SplitDoubleArrow X} (h : p.fst = 0) : p.snd = true := by
  cases hs : p.snd
  · exact (p.2.1 (by change toLex (p.fst, p.snd) = toLex (0, false); rw [h, hs])).elim
  · rfl
/-- Any point with second coordinate `false` in `SplitDoubleArrow X` has nonzero first
coordinate. -/
theorem fst_ne_zero_of_snd_eq_false {p : SplitDoubleArrow X} (h : p.snd = false) : p.fst ≠ 0 :=
  fun h0 ↦ Bool.false_ne_true (h.symm.trans (snd_eq_true_of_fst_eq_zero h0))

/-- Any point with first coordinate `1` in `SplitDoubleArrow X` has second coordinate `false`. -/
theorem snd_eq_false_of_fst_eq_one {p : SplitDoubleArrow X} (h : p.fst = 1) : p.snd = false := by
  cases hs : p.snd
  · rfl
  · exact (p.2.2.1 (by change toLex (p.fst, p.snd) = toLex (1, true); rw [h, hs])).elim
/-- Any point with second coordinate `true` in `SplitDoubleArrow X` has first coordinate `≠ 1`. -/
theorem fst_ne_one_of_snd_eq_true {p : SplitDoubleArrow X} (h : p.snd = true) : p.fst ≠ 1 :=
  fun h1 ↦ Bool.false_ne_true.symm (h.symm.trans (snd_eq_false_of_fst_eq_one h1))

/-- Any point of `SplitDoubleArrow X` whose first coordinate lies in `X \ {0, 1}` has second
coordinate `false`. -/
theorem snd_eq_false_of_fst_mem {p : SplitDoubleArrow X} (h : p.fst ∈ X \ {0, 1}) :
    p.snd = false := p.2.2.2 h
/-- Any point with second coordinate `true` in `SplitDoubleArrow X` has first coordinate outside
`X \ {0, 1}`. -/
theorem fst_notMem_of_snd_eq_true {p : SplitDoubleArrow X} (h : p.snd = true) :
    p.fst ∉ X \ {0, 1} :=
  fun hm ↦ Bool.false_ne_true.symm (h.symm.trans (snd_eq_false_of_fst_mem hm))

/-- A point of `SplitDoubleArrow X` with `p.snd = false` equals `lower X _`. -/
theorem eq_lower_of_snd_eq_false {p : SplitDoubleArrow X} (h : p.snd = false) :
    p = lower X (fst_ne_zero_of_snd_eq_false h) := ext rfl h
/-- A point of `SplitDoubleArrow X` with `p.snd = true` equals `upper X _ _`. -/
theorem eq_upper_of_snd_eq_true {p : SplitDoubleArrow X} (h : p.snd = true) :
    p = upper X (fst_ne_one_of_snd_eq_true h) (fst_notMem_of_snd_eq_true h) := ext rfl h
/-- A point of `SplitDoubleArrow X` with `p.fst ∈ X \ {0, 1}` equals `lower X _`. -/
theorem eq_lower_of_fst_mem {p : SplitDoubleArrow X} (h : p.fst ∈ X \ {0, 1}) :
    p = lower X (fun h0 ↦ h.2 (Or.inl h0)) := ext rfl (snd_eq_false_of_fst_mem h)

/-- Preimages of countable sets in `unitInterval` under `SplitDoubleArrow.fst` are countable. -/
theorem countable_preimage_fst {C : Set unitInterval} (hC : C.Countable) :
    (fst (X := X) ⁻¹' C).Countable := by
  let φ : SplitDoubleArrow X → unitInterval × Bool := fun p ↦ (p.fst, p.snd)
  have hφ : Function.Injective φ := fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hprod : (C ×ˢ (Set.univ : Set Bool)).Countable := hC.prod Set.countable_univ
  exact (hprod.preimage hφ).mono fun _ hp ↦ Set.mem_prod.mpr ⟨hp, Set.mem_univ _⟩

end Coordinates

section OrderAndTopology

/-- Lexicographic linear order on `SplitDoubleArrow X` inherited from `unitInterval ×ₗ Bool`. -/
noncomputable instance instLinearOrder (X : Set unitInterval) :
    LinearOrder (SplitDoubleArrow X) := Subtype.instLinearOrder _
/-- Lexicographic characterization of `≤` on `SplitDoubleArrow X`. -/
@[simp, grind =] theorem le_iff {X : Set unitInterval} {p q : SplitDoubleArrow X} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd := Prod.Lex.le_iff
/-- Lexicographic characterization of `<` on `SplitDoubleArrow X`. -/
@[simp, grind =] theorem lt_iff {X : Set unitInterval} {p q : SplitDoubleArrow X} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd := Prod.Lex.lt_iff

/-- If `p < q` in `SplitDoubleArrow X` and `q.snd = false`, then `p.fst < q.fst`. -/
theorem fst_lt_of_lt_of_snd_eq_false {X : Set unitInterval} {p q : SplitDoubleArrow X}
    (hpq : p < q) (hq : q.snd = false) : p.fst < q.fst := by
  rcases lt_iff.mp hpq with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ((Bool.lt_iff.mp hlt).2.symm.trans hq) Bool.false_ne_true.symm

/-- If `p < q` in `SplitDoubleArrow X` and `p.snd = true`, then `p.fst < q.fst`. -/
theorem fst_lt_of_lt_of_snd_eq_true {X : Set unitInterval} {p q : SplitDoubleArrow X}
    (hpq : p < q) (hp : p.snd = true) : p.fst < q.fst := by
  rcases lt_iff.mp hpq with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ((Bool.lt_iff.mp hlt).1.symm.trans hp) Bool.false_ne_true

/-- Bounded order on `SplitDoubleArrow X` with `⊥ = (0, true)` and `⊤ = (1, false)`. -/
instance instBoundedOrder (X : Set unitInterval) : BoundedOrder (SplitDoubleArrow X) where
  bot := upper X zero_ne_one (fun h ↦ h.2 (Or.inl rfl))
  bot_le p := by
    rw [le_iff, fst_upper, snd_upper]
    rcases (unitInterval.nonneg' (t := p.fst)).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by simp [snd_eq_true_of_fst_eq_zero heq.symm]⟩
  top := lower X one_ne_zero
  le_top p := by
    rw [le_iff, fst_lower, snd_lower]
    rcases (unitInterval.le_one' (t := p.fst)).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by simp [snd_eq_false_of_fst_eq_one heq]⟩

/-- Definitional formula `⊥ = upper X _ _` in `SplitDoubleArrow X`. -/
theorem bot_def (X : Set unitInterval) :
    (⊥ : SplitDoubleArrow X) = upper X zero_ne_one (fun h ↦ h.2 (Or.inl rfl)) := rfl
/-- Definitional formula `⊤ = lower X one_ne_zero` in `SplitDoubleArrow X`. -/
theorem top_def (X : Set unitInterval) : (⊤ : SplitDoubleArrow X) = lower X one_ne_zero := rfl
/-- First coordinate of `⊥ : SplitDoubleArrow X`. -/
@[simp, grind =] theorem fst_bot (X : Set unitInterval) : (⊥ : SplitDoubleArrow X).fst = 0 := rfl
/-- Second coordinate of `⊥ : SplitDoubleArrow X`. -/
@[simp, grind =] theorem snd_bot (X : Set unitInterval) : (⊥ : SplitDoubleArrow X).snd = true := rfl
/-- First coordinate of `⊤ : SplitDoubleArrow X`. -/
@[simp, grind =] theorem fst_top (X : Set unitInterval) : (⊤ : SplitDoubleArrow X).fst = 1 := rfl
/-- Second coordinate of `⊤ : SplitDoubleArrow X`. -/
@[simp, grind =] theorem snd_top (X : Set unitInterval) :
    (⊤ : SplitDoubleArrow X).snd = false := rfl
/-- Characterization of `⊥` by first coordinate `0`. -/
@[simp] theorem eq_bot_iff_fst_eq_zero {X : Set unitInterval} {p : SplitDoubleArrow X} :
    p = ⊥ ↔ p.fst = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ext h (snd_eq_true_of_fst_eq_zero h)⟩
/-- Characterization of `⊤` by first coordinate `1`. -/
@[simp] theorem eq_top_iff_fst_eq_one {X : Set unitInterval} {p : SplitDoubleArrow X} :
    p = ⊤ ↔ p.fst = 1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ext h (snd_eq_false_of_fst_eq_one h)⟩

/-- Default element `⊥ = (0, true)` on `SplitDoubleArrow X`. -/
instance instInhabited (X : Set unitInterval) : Inhabited (SplitDoubleArrow X) := ⟨⊥⟩
/-- `SplitDoubleArrow X` is nonempty (`⊥` is an inhabitant). -/
instance instNonempty (X : Set unitInterval) : Nonempty (SplitDoubleArrow X) := ⟨⊥⟩
/-- `SplitDoubleArrow X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial (X : Set unitInterval) : Nontrivial (SplitDoubleArrow X) :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one <| congrArg (fun p : SplitDoubleArrow X ↦ (p.fst : ℝ)) h⟩⟩
/-- Order topology on `SplitDoubleArrow X` generated by its lexicographic linear order. -/
noncomputable instance instTopologicalSpace (X : Set unitInterval) :
    TopologicalSpace (SplitDoubleArrow X) := Preorder.topology (SplitDoubleArrow X)
/-- `SplitDoubleArrow X` carries the order topology of its lexicographic linear order. -/
instance instOrderTopology (X : Set unitInterval) : OrderTopology (SplitDoubleArrow X) := ⟨rfl⟩

/-- At any split point `x ∈ (0, 1) \ X`, the closed initial segment `Set.Iic (lower X hx₀)`
coincides with the open initial segment `Set.Iio (upper X hx₁ hxX)`. -/
theorem Iic_lower_eq_Iio_upper {X : Set unitInterval} {x : unitInterval}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    Set.Iic (lower X hx₀) = Set.Iio (upper X hx₁ hxX) := by
  ext p
  simp only [Set.mem_Iic, Set.mem_Iio, le_iff, lt_iff, fst_lower, snd_lower, fst_upper, snd_upper]
  cases p.snd <;> simp

/-- At any split point `x ∈ (0, 1) \ X`, the closed final segment `Set.Ici (upper X hx₁ hxX)`
coincides with the open final segment `Set.Ioi (lower X hx₀)`. -/
theorem Ici_upper_eq_Ioi_lower {X : Set unitInterval} {x : unitInterval}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    Set.Ici (upper X hx₁ hxX) = Set.Ioi (lower X hx₀) := by
  ext p
  simp only [Set.mem_Ici, Set.mem_Ioi, le_iff, lt_iff, fst_lower, snd_lower, fst_upper, snd_upper]
  cases p.snd <;> simp

/-- At any split point `x ∈ (0, 1) \ X`, `Set.Iic (lower X hx₀)` is clopen in
`SplitDoubleArrow X`. -/
theorem isClopen_Iic_lower {X : Set unitInterval} {x : unitInterval}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    IsClopen (Set.Iic (lower X hx₀)) :=
  ⟨isClosed_Iic, Iic_lower_eq_Iio_upper hx₀ hx₁ hxX ▸ isOpen_Iio⟩
/-- At any split point `x ∈ (0, 1) \ X`, `Set.Ici (upper X hx₁ hxX)` is clopen in
`SplitDoubleArrow X`. -/
theorem isClopen_Ici_upper {X : Set unitInterval} {x : unitInterval}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hxX : x ∉ X \ {0, 1}) :
    IsClopen (Set.Ici (upper X hx₁ hxX)) :=
  ⟨isClosed_Ici, Ici_upper_eq_Ioi_lower hx₀ hx₁ hxX ▸ isOpen_Ioi⟩

/-- Every subset of `SplitDoubleArrow X` admits a least upper bound. -/
theorem exists_isLUB {X : Set unitInterval} (S : Set (SplitDoubleArrow X)) :
    ∃ s : SplitDoubleArrow X, IsLUB S s := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨⊥, isLUB_empty⟩
  · let A : Set unitInterval := fst '' S
    let x₀ : unitInterval := sSup A
    have hx₀_lub : IsLUB A x₀ := isLUB_sSup A
    by_cases htrue : ∃ p₁ ∈ S, p₁.fst = x₀ ∧ p₁.snd = true
    · obtain ⟨p₁, hp₁S, hp₁x, hp₁b⟩ := htrue
      refine ⟨p₁, fun p hp ↦ ?_, fun q hq ↦ hq hp₁S⟩
      rw [le_iff, hp₁x, hp₁b]
      rcases (hx₀_lub.1 ⟨p, hp, rfl⟩).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Bool.le_true _⟩
    · push Not at htrue
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        obtain ⟨p₀, hp₀S⟩ := hS
        have hp₀_fst : p₀.fst = 0 :=
          le_antisymm ((hx₀_lub.1 ⟨p₀, hp₀S, rfl⟩).trans_eq h0) unitInterval.nonneg'
        exact htrue p₀ hp₀S (hp₀_fst.trans h0.symm) (snd_eq_true_of_fst_eq_zero hp₀_fst)
      refine ⟨lower X hx₀_ne, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · rw [le_iff, fst_lower, snd_lower]
        rcases (hx₀_lub.1 ⟨p, hp, rfl⟩).lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · have hpsnd : p.snd ≠ true := htrue p hp heq
          exact Or.inr ⟨heq, by cases hs : p.snd <;> simp_all⟩
      · rw [le_iff, fst_lower, snd_lower]
        have hle_q : x₀ ≤ q.fst := hx₀_lub.2 <| by
          rintro _ ⟨p, hp, rfl⟩
          exact (le_iff.mp (hq hp)).elim le_of_lt fun h ↦ h.1.le
        exact hle_q.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, Bool.false_le _⟩

/-- Every subset of `SplitDoubleArrow X` admits a greatest lower bound. -/
theorem exists_isGLB {X : Set unitInterval} (S : Set (SplitDoubleArrow X)) :
    ∃ i : SplitDoubleArrow X, IsGLB S i := by
  obtain ⟨i, hi⟩ := exists_isLUB (X := X) (lowerBounds S)
  exact ⟨i, isLUB_lowerBounds.mp hi⟩

/-- `SplitDoubleArrow X` is compact by the Haar--König compactness theorem for linearly ordered
topological spaces. -/
instance instCompactSpace (X : Set unitInterval) : CompactSpace (SplitDoubleArrow X) :=
  OrderTopology.compactSpace_iff_forall_exists_isLUB.mpr exists_isLUB
/-- `SplitDoubleArrow X` is completely normal Hausdorff (`T5Space`). -/
instance instT5Space (X : Set unitInterval) : T5Space (SplitDoubleArrow X) := inferInstance
/-- `SplitDoubleArrow X` is Hausdorff (`T2Space`). -/
instance instT2Space (X : Set unitInterval) : T2Space (SplitDoubleArrow X) := inferInstance

/-- The countable subset of `SplitDoubleArrow X` consisting of points `(r, false)` with
`r ∈ ratIooUnitInterval`. -/
def ratLowerSet (X : Set unitInterval) : Set (SplitDoubleArrow X) :=
  {p : SplitDoubleArrow X | p.fst ∈ ratIooUnitInterval ∧ p.snd = false}
/-- Definitional formula for `SplitDoubleArrow.ratLowerSet`. -/
theorem ratLowerSet_def (X : Set unitInterval) :
    ratLowerSet X = {p : SplitDoubleArrow X | p.fst ∈ ratIooUnitInterval ∧ p.snd = false} := by rfl
/-- Membership characterization for `SplitDoubleArrow.ratLowerSet`. -/
@[simp, grind =] theorem mem_ratLowerSet_iff {X : Set unitInterval} {p : SplitDoubleArrow X} :
    p ∈ ratLowerSet X ↔ p.fst ∈ ratIooUnitInterval ∧ p.snd = false := by exact Iff.rfl
/-- `SplitDoubleArrow.ratLowerSet X` is countable. -/
theorem countable_ratLowerSet (X : Set unitInterval) : (ratLowerSet X).Countable :=
  (countable_preimage_fst countable_ratIooUnitInterval).mono fun _ hp ↦ hp.1

/-- Every neighborhood `U ∈ 𝓝 p` in `SplitDoubleArrow X` contains all lower points `(x, false)` for
`x` in some nonempty open interval `Set.Ioo a b` avoiding `p.fst`. -/
theorem exists_Ioo_lower_subset_nhds {X : Set unitInterval}
    (p : SplitDoubleArrow X) {U : Set (SplitDoubleArrow X)} (hU : U ∈ 𝓝 p) :
    ∃ a b : unitInterval, a < b ∧
      ∀ ⦃x : unitInterval⦄ (hx : x ∈ Set.Ioo a b),
        x ≠ p.fst ∧ lower X (unitInterval.pos_iff_ne_zero.mp (lt_of_le_of_lt a.2.1 hx.1)) ∈ U := by
  cases hs : p.snd
  · have hp0 : (0 : unitInterval) < p.fst :=
      unitInterval.pos_iff_ne_zero.mpr (fst_ne_zero_of_snd_eq_false hs)
    obtain ⟨l, hlp, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨⊥, lt_iff.mpr (Or.inl hp0)⟩
    exact ⟨l.fst, p.fst, fst_lt_of_lt_of_snd_eq_false hlp hs, fun _ hx ↦
      ⟨hx.2.ne, hlU ⟨lt_iff.mpr (Or.inl hx.1), le_iff.mpr (Or.inl hx.2)⟩⟩⟩
  · have hp1 : p.fst < (1 : unitInterval) :=
      unitInterval.lt_one_iff_ne_one.mpr (fst_ne_one_of_snd_eq_true hs)
    obtain ⟨u, hpu, huU⟩ := exists_Ico_subset_of_mem_nhds hU ⟨⊤, lt_iff.mpr (Or.inl hp1)⟩
    exact ⟨p.fst, u.fst, fst_lt_of_lt_of_snd_eq_true hpu hs, fun _ hx ↦
      ⟨hx.1.ne', huU ⟨le_iff.mpr (Or.inl hx.1), lt_iff.mpr (Or.inl hx.2)⟩⟩⟩

private lemma exists_mem_ratLowerSet_nhds_fst_ne {X : Set unitInterval}
    (p : SplitDoubleArrow X) {U : Set (SplitDoubleArrow X)} (hU : U ∈ 𝓝 p) :
    ∃ d ∈ ratLowerSet X, d ∈ U ∧ d.fst ≠ p.fst := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_lower_subset_nhds p hU
  obtain ⟨r, hrQ, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hab
  exact ⟨lower X hrQ.1, ⟨hrQ, rfl⟩, (hsub hrIoo).2, (hsub hrIoo).1⟩

/-- `SplitDoubleArrow.ratLowerSet X` is dense in `SplitDoubleArrow X`. -/
theorem dense_ratLowerSet (X : Set unitInterval) : Dense (ratLowerSet X) := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨p, hpU⟩
  obtain ⟨d, hdQ, hdU, -⟩ := exists_mem_ratLowerSet_nhds_fst_ne p (hUo.mem_nhds hpU)
  exact ⟨d, hdU, hdQ⟩

/-- `SplitDoubleArrow X` is separable for every subset `X : Set unitInterval`. -/
instance instSeparableSpace (X : Set unitInterval) : SeparableSpace (SplitDoubleArrow X) :=
  ⟨⟨ratLowerSet X, countable_ratLowerSet X, dense_ratLowerSet X⟩⟩

/-- Every `SplitDoubleArrow X` is a perfect space (has no isolated points). -/
instance instPerfectSpace (X : Set unitInterval) : PerfectSpace (SplitDoubleArrow X) where
  univ_preperfect := preperfect_iff_nhds.mpr fun p _ U hU ↦ by
    obtain ⟨d, -, hdU, hne⟩ := exists_mem_ratLowerSet_nhds_fst_ne p hU
    exact ⟨d, ⟨hdU, trivial⟩, fun h ↦ hne (congrArg fst h)⟩

/-- No `SplitDoubleArrow X` carries the discrete topology. -/
theorem not_discreteTopology (X : Set unitInterval) : ¬ DiscreteTopology (SplitDoubleArrow X) := by
  intro hdisc
  have hacc : AccPt (⊥ : SplitDoubleArrow X) (𝓟 Set.univ) :=
    PerfectSpace.univ_preperfect ⊥ trivial
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨hy, -⟩, hne⟩ := hacc {⊥} ((isOpen_discrete ({⊥} : Set (SplitDoubleArrow X))).mem_nhds
    rfl)
  exact hne hy

private lemma exists_isClopen_mem_notMem_of_lt {X : Set unitInterval}
    (hX : Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1))
    {p q : SplitDoubleArrow X} (hpq : p < q) :
    ∃ U : Set (SplitDoubleArrow X), IsClopen U ∧ p ∈ U ∧ q ∈ Uᶜ := by
  rcases lt_iff.mp hpq with hlt | ⟨heq, hlt⟩
  · obtain ⟨r, -, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hlt
    obtain ⟨x, hxIoo, hxcompl⟩ := hX.inter_open_nonempty (Set.Ioo p.fst q.fst) isOpen_Ioo ⟨r, hrIoo⟩
    have hx0 : x ≠ 0 := unitInterval.pos_iff_ne_zero.mp hxcompl.2.1
    have hx1 : x ≠ 1 := unitInterval.lt_one_iff_ne_one.mp hxcompl.2.2
    refine ⟨Set.Iic (lower X hx0), isClopen_Iic_lower hx0 hx1 (fun h ↦ hxcompl.1 h.1),
      le_iff.mpr (Or.inl hxIoo.1), ?_⟩
    rw [Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact lt_iff.mpr (Or.inl hxIoo.2)
  · obtain ⟨hp_false, hq_true⟩ := Bool.lt_iff.mp hlt
    have hx0 : p.fst ≠ 0 := fst_ne_zero_of_snd_eq_false hp_false
    have hx1 : p.fst ≠ 1 := heq ▸ fst_ne_one_of_snd_eq_true hq_true
    have hxX : p.fst ∉ X \ {0, 1} := heq ▸ fst_notMem_of_snd_eq_true hq_true
    have hp_eq : p = lower X hx0 := ext rfl hp_false
    refine ⟨Set.Iic (lower X hx0), isClopen_Iic_lower hx0 hx1 hxX, Set.mem_Iic.mpr hp_eq.le, ?_⟩
    rw [Set.mem_compl_iff, Set.mem_Iic, not_le, ← hp_eq]
    exact hpq

/-- Whenever `Xᶜ ∩ (0, 1)` is dense in `unitInterval`, `SplitDoubleArrow X` is totally separated. -/
theorem totallySeparatedSpace_of_dense_compl {X : Set unitInterval}
    (hX : Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1)) :
    TotallySeparatedSpace (SplitDoubleArrow X) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro p q hpq
  rcases hpq.lt_or_gt with hlt | hgt
  · exact exists_isClopen_mem_notMem_of_lt hX hlt
  · obtain ⟨V, hVc, hqV, hpVc⟩ := exists_isClopen_mem_notMem_of_lt hX hgt
    exact ⟨Vᶜ, hVc.compl, hpVc, by simpa using hqV⟩

/-- Whenever `Xᶜ ∩ (0, 1)` is dense in `unitInterval`, `SplitDoubleArrow X` is totally
disconnected. -/
theorem totallyDisconnectedSpace_of_dense_compl {X : Set unitInterval}
    (hX : Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1)) :
    TotallyDisconnectedSpace (SplitDoubleArrow X) :=
  let _ : TotallySeparatedSpace (SplitDoubleArrow X) := totallySeparatedSpace_of_dense_compl hX
  inferInstance

/-- Whenever `Xᶜ ∩ (0, 1)` is dense in `unitInterval`, `SplitDoubleArrow X` is
zero-dimensional. -/
theorem zeroDimensionalSpace_of_dense_compl {X : Set unitInterval}
    (hX : Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1)) :
    ZeroDimensionalSpace (SplitDoubleArrow X) :=
  let _ : TotallyDisconnectedSpace (SplitDoubleArrow X) :=
    totallyDisconnectedSpace_of_dense_compl hX
  inferInstance

private lemma dense_compl_inter_Ioo_of_dense_preimage {X : Set unitInterval}
    (hX : Dense (((↑) : Set.Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' Xᶜ)) :
    Dense (Xᶜ ∩ Set.Ioo (0 : unitInterval) 1) := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨y, hyU, hyIoo⟩ :=
    (dense_ratIooUnitInterval.mono ratIooUnitInterval_subset_Ioo).inter_open_nonempty U hUo hUne
  obtain ⟨z, hzV, hzX⟩ := hX.inter_open_nonempty _ (hUo.preimage continuous_subtype_val)
    ⟨⟨y, hyIoo⟩, hyU⟩
  exact ⟨z.1, hzV, hzX, z.2⟩

/-- Whenever the complement of `X` is dense in the subspace `Set.Ioo (0 : unitInterval) 1`,
`SplitDoubleArrow X` is totally separated. -/
theorem totallySeparatedSpace_of_dense_Ioo_compl {X : Set unitInterval}
    (hX : Dense (((↑) : Set.Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' Xᶜ)) :
    TotallySeparatedSpace (SplitDoubleArrow X) :=
  totallySeparatedSpace_of_dense_compl (dense_compl_inter_Ioo_of_dense_preimage hX)

/-- Whenever the complement of `X` is dense in the subspace `Set.Ioo (0 : unitInterval) 1`,
`SplitDoubleArrow X` is totally disconnected. -/
theorem totallyDisconnectedSpace_of_dense_Ioo_compl {X : Set unitInterval}
    (hX : Dense (((↑) : Set.Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' Xᶜ)) :
    TotallyDisconnectedSpace (SplitDoubleArrow X) :=
  totallyDisconnectedSpace_of_dense_compl (dense_compl_inter_Ioo_of_dense_preimage hX)

/-- Whenever the complement of `X` is dense in the subspace `Set.Ioo (0 : unitInterval) 1`,
`SplitDoubleArrow X` is zero-dimensional. -/
theorem zeroDimensionalSpace_of_dense_Ioo_compl {X : Set unitInterval}
    (hX : Dense (((↑) : Set.Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' Xᶜ)) :
    ZeroDimensionalSpace (SplitDoubleArrow X) :=
  zeroDimensionalSpace_of_dense_compl (dense_compl_inter_Ioo_of_dense_preimage hX)

end OrderAndTopology

end SplitDoubleArrow

end Papers.arxiv_2303_08491
